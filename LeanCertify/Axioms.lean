/-
# The axioms of a constant, by an independent walk

`Certify.axiomsOf n` is the set of axioms the constant `n` depends on. Every
pin of the library (R4, `#certify_axioms`) and of the audit commands
(`#axioms_within`, `#axiom_sweep`, …) reads it, in place of core's
`Lean.collectAxioms`.

**Why not `collectAxioms`.** From Lean v4.30.0 `collectAxioms` (and with it
`#print axioms`) keeps the axiom sets of a module's constants in the
module's `.olean` (lean4 pull request 13117), and the stored set of an
inductive type can be incomplete: an importer is then told that the type,
and whatever reaches an axiom only through it, depends on no axiom (lean4
issue 15226, open on 2026-11-29; reproduced on v4.31.0 and v4.36.0, pinned
in `LeanCertifyTest/AxiomWalk.lean`). The cause is a table of results that
does not tell a finished entry from one still being computed, so that a
cycle (a type and its constructors, two mutual definitions) can leave a
short entry behind.

**What this walk does.** It reads the kernel's environment and nothing
else: no stored result of core is consulted.

* A constant depends on the constants in its type and, for a definition, a
  theorem or an opaque constant, in its value. An inductive type, its
  constructors and its recursors refer to one another, so a block of
  mutually inductive types is one unit: each member carries the axioms of
  all. (Core gives a constructor only those of its own type; here it has
  those of its whole block, which is never fewer.)
* Constants that depend on one another in a cycle have the same axioms. The
  walk finds each such class (Tarjan's strongly connected components) and
  records a set only when the whole class is finished, which is what the
  stored table of core lacks.
* Finished sets of **imported** constants are kept for the rest of the
  process, so that many pins in one file walk the library below them once.
  A constant of the file being elaborated is never kept: an editor
  re-elaborates a file inside one process, and its constants may change.
  The table is dropped when the list of imported modules is another.
* A constant that is referred to and is not in the environment is an error,
  not an empty set. A file that is itself a `module` is refused: it does
  not load the proofs of the theorems it imports, so a walk there would
  miss them.

The result is sorted by `Name.lt`, as `collectAxioms` sorts it.
-/
import Lean

open Lean

namespace Certify

namespace Axioms

/-- What a constant refers to. An inductive type, its constructors and its
recursors refer to one another. -/
def deps (ci : ConstantInfo) : Array Name :=
  let t := ci.type.getUsedConstants
  match ci with
  | .defnInfo v => t ++ v.value.getUsedConstants
  | .thmInfo v => t ++ v.value.getUsedConstants
  | .opaqueInfo v => t ++ v.value.getUsedConstants
  | .ctorInfo v => t.push v.induct
  | .recInfo v => t ++ v.all.toArray
  | .inductInfo v => t ++ v.ctors.toArray ++ v.all.toArray
  | .axiomInfo _ => t
  | .quotInfo _ => t

/-- `a ∪ b`, for the short arrays that axiom sets are. -/
def union (a b : Array Name) : Array Name :=
  b.foldl (fun a x => if a.contains x then a else a.push x) a

/-- The state of one walk. `done` holds finished sets only. -/
structure State where
  /-- Finished: the complete, sorted axiom set of each constant. -/
  done : Std.HashMap Name (Array Name)
  /-- The constants finished by this walk, in order. -/
  fresh : Array Name := #[]
  /-- The order in which unfinished constants were entered. -/
  index : Std.HashMap Name Nat := {}
  /-- For an unfinished constant already left: its own axioms and those of
  the finished constants it refers to. -/
  part : Std.HashMap Name (Array Name) := {}
  /-- The unfinished constants, in the order entered. -/
  stack : Array Name := #[]
  next : Nat := 0
  /-- Constants referred to that the environment does not have. -/
  missing : Array Name := #[]

/-- Enter `c`. `none`: `c` is finished and `done` has its set. `some l`: `c`
is unfinished, part of a class that reaches back to the constant entered
`l`-th. -/
partial def visit (env : Kernel.Environment) (c : Name) : StateM State (Option Nat) := do
  let s ← get
  if s.done.contains c then return none
  if let some i := s.index.get? c then return some i
  let i := s.next
  set { s with next := i + 1, index := s.index.insert c i, stack := s.stack.push c }
  let mut low := i
  let mut mine : Array Name := #[]
  match env.find? c with
  | none => modify fun s => { s with missing := s.missing.push c }
  | some ci =>
    if ci matches .axiomInfo _ then mine := mine.push c
    for d in deps ci do
      match ← visit env d with
      | none => mine := union mine ((← get).done.getD d #[])
      | some l => low := min low l
  modify fun s => { s with part := s.part.insert c mine }
  unless low == i do return some low
  -- `c` was the first of its class to be entered: the class is everything
  -- above it on the stack, and it is finished.
  let s ← get
  let mut stack := s.stack
  let mut members : Array Name := #[]
  while !stack.isEmpty do
    let x := stack.back!
    stack := stack.pop
    members := members.push x
    if x == c then break
  let all := (members.foldl (fun a m => union a (s.part.getD m #[])) #[]).qsort Name.lt
  set { s with
    stack := stack
    done := members.foldl (fun d m => d.insert m all) s.done
    fresh := s.fresh ++ members }
  return none

/-- Finished sets of imported constants, with the hash of the list of
imported modules they were computed under. -/
initialize table : IO.Ref (UInt64 × Std.HashMap Name (Array Name)) ← IO.mkRef (0, {})

end Axioms

/-- The axioms `n` depends on, sorted by `Name.lt`, by a walk of the kernel's
environment that consults no stored result of core (see the module's
heading). In place of `Lean.collectAxioms`. -/
def axiomsOf {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m] [MonadLiftT BaseIO m]
    (n : Name) : m (Array Name) := do
  let env ← getEnv
  if env.header.isModule then
    throwError "Certify.axiomsOf: this file is a `module`, which does not load the proofs \
      of the theorems it imports; the axioms of '{n}' cannot be walked from here"
  let key := hash env.header.moduleNames
  let (key₀, kept₀) ← (Axioms.table.get : BaseIO _)
  let kept := if key₀ == key then kept₀ else {}
  let (_, s) := (Axioms.visit env.checked.get n).run { done := kept }
  unless s.missing.isEmpty do
    throwError "Certify.axiomsOf: '{n}' reaches {s.missing.toList}, which the environment \
      does not have; its axioms cannot be established"
  let kept := s.fresh.foldl (init := kept) fun k c =>
    if (env.getModuleIdxFor? c).isSome then k.insert c (s.done.getD c #[]) else k
  (Axioms.table.set (key, kept) : BaseIO _)
  return s.done.getD n #[]

end Certify
