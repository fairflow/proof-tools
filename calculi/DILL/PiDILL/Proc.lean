/-
Processes of the synchronous π-calculus with binary guarded choice, their
free and bound names, renaming, α-equivalence, structural congruence and
reduction.

Source: L. Caires, F. Pfenning, B. Toninho, *Linear logic propositions as
session types*, MSCS 2016, the authors' copy, cited as CPT: Definition 2.1
(p. 3), the prose on binding and substitution (p. 4), Definitions 2.2 and
2.3 (p. 4).  The choices where the source is silent are U2 to U4 of
`campaign/plan.md` and `campaign/rule-table.md`.  Theory file: it ends with
its bound on axioms.
-/
import DILL.System

namespace PiDILL

/-- Names (CPT Def. 2.1: "an infinite set Λ of names"), numbered. -/
abbrev Name := Nat

/-- **Processes** (CPT Def. 2.1).  In `nu y P`, `inp x y P` and
`rep x y P` the name `y` is bound, with scope `P` (CPT p. 4). -/
inductive Proc where
  /-- `0`, inaction. -/
  | nil
  /-- `P ∣ Q`, parallel composition. -/
  | par (P Q : Proc)
  /-- `(νy)P`, restriction. -/
  | nu (y : Name) (P : Proc)
  /-- `x⟨y⟩.P`, output of `y` on `x`. -/
  | out (x y : Name) (P : Proc)
  /-- `x(y).P`, input on `x`, binding `y`. -/
  | inp (x y : Name) (P : Proc)
  /-- `!x(y).P`, replicated input on `x`, binding `y`. -/
  | rep (x y : Name) (P : Proc)
  /-- `x.inl; P`, left choice. -/
  | inl (x : Name) (P : Proc)
  /-- `x.inr; P`, right choice. -/
  | inr (x : Name) (P : Proc)
  /-- `x.case(P, Q)`, case offer. -/
  | case (x : Name) (P Q : Proc)
  deriving DecidableEq, Repr, Lean.ToExpr

@[inherit_doc] scoped infixl:60 " ∣ " => Proc.par

namespace Proc

/-- The free names `fn(P)` (CPT p. 4), as a list (with repetitions). -/
def fn : Proc → List Name
  | nil => []
  | par P Q => P.fn ++ Q.fn
  | nu y P => P.fn.filter (· != y)
  | out x y P => x :: y :: P.fn
  | inp x y P => x :: P.fn.filter (· != y)
  | rep x y P => x :: P.fn.filter (· != y)
  | inl x P => x :: P.fn
  | inr x P => x :: P.fn
  | case x P Q => x :: (P.fn ++ Q.fn)

/-- The names that occur bound in `P`, at any depth. -/
def bn : Proc → List Name
  | nil => []
  | par P Q => P.bn ++ Q.bn
  | nu y P => y :: P.bn
  | out _ _ P => P.bn
  | inp _ y P => y :: P.bn
  | rep _ y P => y :: P.bn
  | inl _ P => P.bn
  | inr _ P => P.bn
  | case _ P Q => P.bn ++ Q.bn

/-- One name for another: `x` if it is `y`. -/
def sub (x y n : Name) : Name := if n = y then x else n

/-- `P{x/y}` (CPT p. 4): the free occurrences of `y` replaced by `x`.
Below a binder of `y` nothing is replaced.  It avoids capture where `x`
is not bound in `P` (`x ∉ P.bn`), and every use of it asks that (U2). -/
def rename (x y : Name) : Proc → Proc
  | nil => nil
  | par P Q => par (rename x y P) (rename x y Q)
  | nu w P => if w = y then nu w P else nu w (rename x y P)
  | out a b P => out (sub x y a) (sub x y b) (rename x y P)
  | inp a w P => if w = y then inp (sub x y a) w P else inp (sub x y a) w (rename x y P)
  | rep a w P => if w = y then rep (sub x y a) w P else rep (sub x y a) w (rename x y P)
  | inl a P => inl (sub x y a) (rename x y P)
  | inr a P => inr (sub x y a) (rename x y P)
  | case a P Q => case (sub x y a) (rename x y P) (rename x y Q)

/-- The transposition of two names. -/
def tr (a b n : Name) : Name := if n = a then b else if n = b then a else n

/-- `P` with the names `a` and `b` exchanged everywhere, bound or free. -/
def swap (a b : Name) : Proc → Proc
  | nil => nil
  | par P Q => par (swap a b P) (swap a b Q)
  | nu w P => nu (tr a b w) (swap a b P)
  | out x y P => out (tr a b x) (tr a b y) (swap a b P)
  | inp x w P => inp (tr a b x) (tr a b w) (swap a b P)
  | rep x w P => rep (tr a b x) (tr a b w) (swap a b P)
  | inl x P => inl (tr a b x) (swap a b P)
  | inr x P => inr (tr a b x) (swap a b P)
  | case x P Q => case (tr a b x) (swap a b P) (swap a b Q)

end Proc

open Proc

/-- **α-equivalence** `≡α` (CPT p. 4: "consistent renaming of bound
names"; the source gives no definition, U3).  A bound name `y` may be
renamed to `y'` that is not free in the process, by swapping `y` and `y'`
in the scope; closed under the constructors, symmetry and transitivity. -/
inductive Alpha : Proc → Proc → Prop where
  | refl (P : Proc) : Alpha P P
  | symm {P Q : Proc} : Alpha P Q → Alpha Q P
  | trans {P Q R : Proc} : Alpha P Q → Alpha Q R → Alpha P R
  /-- `(νy)P ≡α (νy′)(P with y, y′ swapped)`, `y′ ∉ fn((νy)P)`. -/
  | nu_rn (y y' : Name) (P : Proc) (h : y' ∉ (nu y P).fn) :
      Alpha (nu y P) (nu y' (swap y y' P))
  /-- `x(y).P ≡α x(y′).(P with y, y′ swapped)`, `y′ ∉ fn(x(y).P)`. -/
  | inp_rn (x y y' : Name) (P : Proc) (h : y' ∉ (inp x y P).fn) :
      Alpha (inp x y P) (inp x y' (swap y y' P))
  /-- `!x(y).P ≡α !x(y′).(P with y, y′ swapped)`, `y′ ∉ fn(!x(y).P)`. -/
  | rep_rn (x y y' : Name) (P : Proc) (h : y' ∉ (rep x y P).fn) :
      Alpha (rep x y P) (rep x y' (swap y y' P))
  | par {P P' Q Q' : Proc} : Alpha P P' → Alpha Q Q' → Alpha (par P Q) (par P' Q')
  | nu (y : Name) {P P' : Proc} : Alpha P P' → Alpha (nu y P) (nu y P')
  | out (x y : Name) {P P' : Proc} : Alpha P P' → Alpha (out x y P) (out x y P')
  | inp (x y : Name) {P P' : Proc} : Alpha P P' → Alpha (inp x y P) (inp x y P')
  | rep (x y : Name) {P P' : Proc} : Alpha P P' → Alpha (rep x y P) (rep x y P')
  | inl (x : Name) {P P' : Proc} : Alpha P P' → Alpha (inl x P) (inl x P')
  | inr (x : Name) {P P' : Proc} : Alpha P P' → Alpha (inr x P) (inr x P')
  | case (x : Name) {P P' Q Q' : Proc} :
      Alpha P P' → Alpha Q Q' → Alpha (case x P Q) (case x P' Q')

/-- **Structural congruence** `P ≡ Q` (CPT Def. 2.2): the least congruence
with the seven clauses. -/
inductive SCong : Proc → Proc → Prop where
  /-- (S0) `P ∣ 0 ≡ P`. -/
  | par_nil (P : Proc) : SCong (par P nil) P
  /-- (S∣C) `P ∣ Q ≡ Q ∣ P`. -/
  | par_comm (P Q : Proc) : SCong (par P Q) (par Q P)
  /-- (S∣A) `P ∣ (Q ∣ R) ≡ (P ∣ Q) ∣ R`. -/
  | par_assoc (P Q R : Proc) : SCong (par P (par Q R)) (par (par P Q) R)
  /-- (Sν0) `(νx)0 ≡ 0`. -/
  | nu_nil (x : Name) : SCong (nu x nil) nil
  /-- (Sν∣) `x ∉ fn(P) ⇒ P ∣ (νx)Q ≡ (νx)(P ∣ Q)`. -/
  | nu_par (x : Name) (P Q : Proc) (h : x ∉ P.fn) : SCong (par P (nu x Q)) (nu x (par P Q))
  /-- (Sνν) `(νx)(νy)P ≡ (νy)(νx)P`. -/
  | nu_nu (x y : Name) (P : Proc) : SCong (nu x (nu y P)) (nu y (nu x P))
  /-- (Sα) `P ≡α Q ⇒ P ≡ Q`. -/
  | alpha {P Q : Proc} : Alpha P Q → SCong P Q
  -- an equivalence
  | refl (P : Proc) : SCong P P
  | symm {P Q : Proc} : SCong P Q → SCong Q P
  | trans {P Q R : Proc} : SCong P Q → SCong Q R → SCong P R
  -- a congruence
  | par {P P' Q Q' : Proc} : SCong P P' → SCong Q Q' → SCong (par P Q) (par P' Q')
  | nu (y : Name) {P P' : Proc} : SCong P P' → SCong (nu y P) (nu y P')
  | out (x y : Name) {P P' : Proc} : SCong P P' → SCong (out x y P) (out x y P')
  | inp (x y : Name) {P P' : Proc} : SCong P P' → SCong (inp x y P) (inp x y P')
  | rep (x y : Name) {P P' : Proc} : SCong P P' → SCong (rep x y P) (rep x y P')
  | inl (x : Name) {P P' : Proc} : SCong P P' → SCong (inl x P) (inl x P')
  | inr (x : Name) {P P' : Proc} : SCong P P' → SCong (inr x P) (inr x P')
  | case (x : Name) {P P' Q Q' : Proc} :
      SCong P P' → SCong Q Q' → SCong (case x P Q) (case x P' Q')

@[inherit_doc] scoped infix:50 " ≡ₛ " => SCong

/-- **Reduction** `P → Q` (CPT Def. 2.3).  RC and R! substitute the
received name; each asks that it not be bound in the receiver (U2).  R!'s
right side `Q ∣ P{y/z} ∣ !x(z).P` is read `Q ∣ (P{y/z} ∣ !x(z).P)` (U4). -/
inductive Red : Proc → Proc → Prop where
  /-- (RC) `x⟨y⟩.Q ∣ x(z).P → Q ∣ P{y/z}`. -/
  | comm (x y z : Name) (P Q : Proc) (h : y ∉ P.bn) :
      Red (par (out x y Q) (inp x z P)) (par Q (rename y z P))
  /-- (R!) `x⟨y⟩.Q ∣ !x(z).P → Q ∣ P{y/z} ∣ !x(z).P`. -/
  | repl (x y z : Name) (P Q : Proc) (h : y ∉ P.bn) :
      Red (par (out x y Q) (rep x z P)) (par Q (par (rename y z P) (rep x z P)))
  /-- (RL) `x.inl; P ∣ x.case(Q, R) → P ∣ Q`. -/
  | left (x : Name) (P Q R : Proc) : Red (par (inl x P) (case x Q R)) (par P Q)
  /-- (RR) `x.inr; P ∣ x.case(Q, R) → P ∣ R`. -/
  | right (x : Name) (P Q R : Proc) : Red (par (inr x P) (case x Q R)) (par P R)
  /-- (R∣) `Q → Q′ ⇒ P ∣ Q → P ∣ Q′`. -/
  | par (P : Proc) {Q Q' : Proc} : Red Q Q' → Red (par P Q) (par P Q')
  /-- (Rν) `P → Q ⇒ (νy)P → (νy)Q`. -/
  | nu (y : Name) {P Q : Proc} : Red P Q → Red (nu y P) (nu y Q)
  /-- (R≡) `P ≡ P′, P′ → Q′, Q′ ≡ Q ⇒ P → Q`. -/
  | cong {P P' Q' Q : Proc} : P ≡ₛ P' → Red P' Q' → Q' ≡ₛ Q → Red P Q

@[inherit_doc] scoped infix:50 " ⟶ " => Red

end PiDILL

#axioms_within_file [propext, Quot.sound]
