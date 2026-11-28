/-
Processes with bound names made nameless (de Bruijn indices), for G8c
(brief 2-3): the syntax `T`, renaming of indices, the translation `db`
from `Proc`, and `TC`, structural congruence on nameless processes (CPT
Def. 2.2 with no side condition and no `≡α`: (Sν∣) shifts the indices of
the process that moves under the binder, (Sνν) exchanges the two
innermost indices).

G8c is proved in two parts that meet at `TC`:

    P ≡ₛ Q ↔ TC (db [] P) (db [] Q)       (CongDB.lean)
    decT D D' = true ↔ TC D D'             (CongNF*.lean)

Definitions only.  Theory file: it ends with its bound on axioms.
-/
import PiDILL.Equivariance

namespace PiDILL.CD

open Proc

/-- A name in a nameless process: free (`f n`, the name `n`) or bound
(`b i`, the binder `i` places out, counting from the innermost). -/
inductive V where
  | f (n : Name)
  | b (i : Nat)
  deriving DecidableEq, Repr

/-- **Nameless processes**: `Proc` with the bound name of `nu`, `inp`
and `rep` left out; the body of each of these is under one more binder. -/
inductive T where
  | nil
  | par (A B : T)
  | nu (A : T)
  | out (x y : V) (A : T)
  | inp (x : V) (A : T)
  | rep (x : V) (A : T)
  | inl (x : V) (A : T)
  | inr (x : V) (A : T)
  | case (x : V) (A B : T)
  deriving DecidableEq, Repr

/-- A renaming of indices, carried under one binder. -/
def lift (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

/-- A renaming of the bound names of `V`; free names stay. -/
def V.ren (ρ : Nat → Nat) : V → V
  | .f n => .f n
  | .b i => .b (ρ i)

/-- A renaming of the indices of `T` that are free in it (`ρ` applied to
the indices that point outside the term). -/
def T.ren (ρ : Nat → Nat) : T → T
  | .nil => .nil
  | .par A B => .par (A.ren ρ) (B.ren ρ)
  | .nu A => .nu (A.ren (lift ρ))
  | .out x y A => .out (x.ren ρ) (y.ren ρ) (A.ren ρ)
  | .inp x A => .inp (x.ren ρ) (A.ren (lift ρ))
  | .rep x A => .rep (x.ren ρ) (A.ren (lift ρ))
  | .inl x A => .inl (x.ren ρ) (A.ren ρ)
  | .inr x A => .inr (x.ren ρ) (A.ren ρ)
  | .case x A B => .case (x.ren ρ) (A.ren ρ) (B.ren ρ)

/-- The exchange of the indices `0` and `1`. -/
def sw (i : Nat) : Nat := if i = 0 then 1 else if i = 1 then 0 else i

/-- **Structural congruence of nameless processes**: the least congruence
with the clauses of CPT Def. 2.2, where (Sν∣) needs no side condition
and α-equivalence is equality. -/
inductive TC : T → T → Prop where
  | par_nil (A : T) : TC (.par A .nil) A
  | par_comm (A B : T) : TC (.par A B) (.par B A)
  | par_assoc (A B C : T) : TC (.par A (.par B C)) (.par (.par A B) C)
  | nu_nil : TC (.nu .nil) .nil
  | nu_par (A B : T) : TC (.par A (.nu B)) (.nu (.par (A.ren Nat.succ) B))
  | nu_nu (A : T) : TC (.nu (.nu A)) (.nu (.nu (A.ren sw)))
  | refl (A : T) : TC A A
  | symm {A B : T} : TC A B → TC B A
  | trans {A B C : T} : TC A B → TC B C → TC A C
  | par {A A' B B' : T} : TC A A' → TC B B' → TC (.par A B) (.par A' B')
  | nu {A A' : T} : TC A A' → TC (.nu A) (.nu A')
  | out (x y : V) {A A' : T} : TC A A' → TC (.out x y A) (.out x y A')
  | inp (x : V) {A A' : T} : TC A A' → TC (.inp x A) (.inp x A')
  | rep (x : V) {A A' : T} : TC A A' → TC (.rep x A) (.rep x A')
  | inl (x : V) {A A' : T} : TC A A' → TC (.inl x A) (.inl x A')
  | inr (x : V) {A A' : T} : TC A A' → TC (.inr x A) (.inr x A')
  | case (x : V) {A A' B B' : T} : TC A A' → TC B B' → TC (.case x A B) (.case x A' B')

/-- One binder further out. -/
def V.bump : V → V
  | .f n => .f n
  | .b i => .b (i + 1)

/-- A name read in an environment of binders, innermost first. -/
def look : List Name → Name → V
  | [], n => .f n
  | m :: E, n => if n = m then .b 0 else (look E n).bump

/-- **The nameless form** of a process in an environment of binders. -/
def db (E : List Name) : Proc → T
  | .nil => .nil
  | .par P Q => .par (db E P) (db E Q)
  | .nu y P => .nu (db (y :: E) P)
  | .out x y P => .out (look E x) (look E y) (db E P)
  | .inp x y P => .inp (look E x) (db (y :: E) P)
  | .rep x y P => .rep (look E x) (db (y :: E) P)
  | .inl x P => .inl (look E x) (db E P)
  | .inr x P => .inr (look E x) (db E P)
  | .case x P Q => .case (look E x) (db E P) (db E Q)

end PiDILL.CD

#axioms_within_file [propext, Quot.sound]
