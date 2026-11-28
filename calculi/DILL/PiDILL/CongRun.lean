/-
**Finding** (G8, brief 2-3, amended 21:27): the compiled runner of the
producer of `SCProducer.lean`.  It answers each question at once, with
its certificate (`yes`), its reason against (`no`) or `flag`, and keeps
every certificate in a file, from which `SCFacts.py` writes the Lean file
of facts that the kernel checks later (`SCFacts.lean`).  A result the
runner has found and the kernel has not yet checked is *found*, not
PROVED.

    pidillcong --corpus [--out FILE] [--budget N] [--reps N]
    pidillcong --file PAIRS [--out FILE] [--budget N] [--reps N]
    pidillcong P Q [--out FILE] [--budget N]

A process is written in prefix form, names as numbers:

    0 | (P | Q) | nu n P | out n m P | inp n m P | rep n m P
      | inl n P | inr n P | case n P Q

and a file of pairs has one question a line, `name ; P ; Q` (`#` starts
a comment).  The output file has one line a question, tab-separated:
`name`, `yes`/`no`/`flag`, `P`, `Q`, the certificate (Lean syntax), the
certificate's size in constructors, the time to find it in nanoseconds.
-/
import PiDILL.SCProducer
import PiDILL.Source

namespace PiDILL.CongRun

open PiDILL Proc SCP Source

/-! ## Reading processes -/

def tokens (s : String) : List String :=
  let step : List String × String → Char → List String × String := fun (acc, cur) ch =>
    let flush := if cur.isEmpty then acc else acc ++ [cur]
    if ch == '(' || ch == ')' || ch == '|' then (flush ++ [String.singleton ch], "")
    else if ch == ' ' || ch == '\t' || ch == '\n' then (flush, "")
    else (acc, cur.push ch)
  let (acc, cur) := s.toList.foldl step ([], "")
  if cur.isEmpty then acc else acc ++ [cur]

partial def parse : List String → Option (Proc × List String)
  | "0" :: r => some (.nil, r)
  | "(" :: r => do
    let (P, r) ← parse r
    match r with
    | "|" :: r =>
      let (Q, r) ← parse r
      match r with
      | ")" :: r => some (.par P Q, r)
      | _ => none
    | ")" :: r => some (P, r)
    | _ => none
  | "nu" :: n :: r => do let (P, r) ← parse r; some (.nu n.toNat! P, r)
  | "out" :: n :: m :: r => do let (P, r) ← parse r; some (.out n.toNat! m.toNat! P, r)
  | "inp" :: n :: m :: r => do let (P, r) ← parse r; some (.inp n.toNat! m.toNat! P, r)
  | "rep" :: n :: m :: r => do let (P, r) ← parse r; some (.rep n.toNat! m.toNat! P, r)
  | "inl" :: n :: r => do let (P, r) ← parse r; some (.inl n.toNat! P, r)
  | "inr" :: n :: r => do let (P, r) ← parse r; some (.inr n.toNat! P, r)
  | "case" :: n :: r => do
    let (P, r) ← parse r
    let (Q, r) ← parse r
    some (.case n.toNat! P Q, r)
  | _ => none

def parseProc (s : String) : Option Proc :=
  match parse (tokens s) with
  | some (P, []) => some P
  | _ => none

/-! ## The corpus: the brief's screens, and the congruences written by
hand in `Source.lean` and `SRExamples.lean` (names `x = 0`, `y = 1`,
`z = 2`, `a = 3`, `b = 4`) -/

def corpus : List (String × Proc × Proc) := [
  ("s0_par_nil", .nil ∣ .out 0 1 .nil, .out 0 1 .nil),
  ("s1_nu_nu", .nu 0 (.nu 1 (.out 0 1 .nil)), .nu 1 (.nu 0 (.out 0 1 .nil))),
  ("s2_alpha", .nu 0 (.out 0 1 .nil), .nu 2 (.out 2 1 .nil)),
  ("s3_incompleteWitness", .nu 3 (.out 0 3 .nil) ∣ .inp 0 2 (.out 3 3 .nil),
    .nu 4 (.out 0 4 .nil ∣ .inp 0 2 (.out 3 3 .nil))),
  ("s4_nu_nil_under_prefix", .inp 0 1 (.nu 2 .nil), .inp 0 1 .nil),
  ("s5_unused_restriction", .nu 2 (.out 0 1 .nil), .out 0 1 .nil),
  ("s6_two_binders", .nu 0 (.inp 0 1 .nil) ∣ .nu 0 (.inp 0 1 .nil),
    .nu 0 (.nu 2 (.inp 0 1 .nil ∣ .inp 2 1 .nil))),
  ("s7_one_binder_against_two", .nu 0 (.inp 0 1 .nil) ∣ .nu 0 (.inp 0 1 .nil),
    .nu 0 (.inp 0 1 .nil ∣ .inp 0 1 .nil)),
  ("s8_no_replication_law", .rep 0 1 .nil ∣ .rep 0 1 .nil, .rep 0 1 .nil),
  ("s9_bound_not_free", .nu 0 (.out 0 0 .nil), .out 0 0 .nil),
  ("s10_object", .inp 0 1 (.out 1 1 .nil), .inp 0 1 (.out 0 1 .nil)),
  ("s11_system_par_comm", .nu s (SrvBody ∣ BClntBody), .nu s (BClntBody ∣ SrvBody)),
  ("s12_sharedOne_par_comm", .nu c (Server ∣ BClient), .nu c (BClient ∣ Server)),
  ("src_client", BClntBodyRules, BClntBody),
  ("src_server", .nu rc (.out s rc (.nil ∣ .nil)), .nu rc (.out s rc .nil)),
  ("srx_system_red", SrvBody ∣ BClntBody,
    .nu tea (.out s tea (.nu cc (.out s cc (.inp s r .nil))) ∣ SrvBody)),
  ("srx_sharedOne_red", Server ∣ BClient, .nu s (.out c s BClntBody ∣ Server))]

/-! ## Running -/

def lean (x : String) : String := x.replace "\n" " "

def showP (P : Proc) : String := lean ((repr P).pretty 100000000)

structure Row where
  name : String
  verdict : String
  P : Proc
  Q : Proc
  cert : String
  csize : Nat
  ns : Nat

def runOne (budget reps : Nat) (name : String) (P Q : Proc) : IO Row := do
  let t₀ ← IO.monoNanosNow
  let mut v := produce P Q budget
  for _ in [1:reps] do
    v := produce P Q budget
  -- force the answer before the clock stops
  let (verdict, cert, csize) := match v with
    | .pass c => ("yes", lean ((repr c).pretty 100000000), nodes c)
    | .fail r => ("no", lean ((repr r).pretty 100000000), 1)
    | .flag => ("flag", "", 0)
  let t₁ ← IO.monoNanosNow
  return { name, verdict, P, Q, cert, csize, ns := (t₁ - t₀) / max reps 1 }

def rowLine (r : Row) : String :=
  s!"{r.name}\t{r.verdict}\t{showP r.P}\t{showP r.Q}\t{r.cert}\t{r.csize}\t{r.ns}"

def readPairs (file : String) : IO (List (String × Proc × Proc)) := do
  let lines ← IO.FS.lines file
  let mut out := []
  for l in lines do
    let l := l.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then continue
    match (l.splitOn ";").map (·.trimAscii.toString) with
    | [name, p, q] =>
      match parseProc p, parseProc q with
      | some P, some Q => out := out ++ [(name, P, Q)]
      | _, _ => IO.eprintln s!"skipped (unreadable): {name}"
    | _ => IO.eprintln s!"skipped (not `name ; P ; Q`): {l}"
  return out

def getOpt (args : List String) (key : String) : Option String :=
  match args.dropWhile (· ≠ key) with
  | _ :: v :: _ => some v
  | _ => none

end PiDILL.CongRun

open PiDILL PiDILL.CongRun in
def main (args : List String) : IO UInt32 := do
  let budget := ((getOpt args "--budget").bind String.toNat?).getD 8
  let reps := ((getOpt args "--reps").bind String.toNat?).getD 1
  let out := getOpt args "--out"
  let qs ← if args.contains "--corpus" then pure corpus
    else match getOpt args "--file" with
    | some f => readPairs f
    | none =>
      match args.filter (fun a => !a.startsWith "--") with
      | p :: q :: _ =>
        match parseProc p, parseProc q with
        | some P, some Q => pure [("pair", P, Q)]
        | _, _ => do IO.eprintln "unreadable process"; return 2
      | _ => do
        IO.eprintln "usage: pidillcong (--corpus | --file PAIRS | P Q) [--out FILE] [--budget N] [--reps N]"
        return 2
  let mut rows := #[]
  for (name, P, Q) in qs do
    let r ← runOne budget reps name P Q
    IO.println s!"{r.name}: {r.verdict}  size {r.csize}  found in {r.ns / 1000} µs"
    rows := rows.push r
  match out with
  | some f => IO.FS.writeFile f (String.intercalate "\n" (rows.toList.map rowLine) ++ "\n")
  | none => pure ()
  return 0
