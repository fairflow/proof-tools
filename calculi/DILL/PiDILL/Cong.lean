/-
Certificates of structural congruence.  `≡ₛ` (`SCong`, with `Alpha`
inside it) is not decided here: a move of the explorer that closes a
typing under `≡` carries its proof as data, a certificate, which the
kernel checks by evaluation.

A certificate has one constructor for each clause of `SCong` and for each
of the three renaming axioms of `Alpha` (`nu_rn`, `inp_rn`, `rep_rn`);
the closure of `Alpha` (reflexivity, symmetry, transitivity, the
congruences) is `SCong`'s own, so it has no constructors of its own.
`SCc.check c` is the pair `(P, Q)` that `c` proves `P ≡ₛ Q` of, or
nothing; a side condition (`x ∉ fn(P)`) is decided where it is met.

    SCc.check_sound : c.check = some (P, Q) → P ≡ₛ Q
    SCc.complete    : P ≡ₛ Q → ∃ c, c.check = some (P, Q)

Theory file: it ends with its bound on axioms.
-/
import PiDILL.Proc

namespace PiDILL

open Proc

/-- **A certificate of structural congruence.** -/
inductive SCc where
  /-- (S0) `P ∣ 0 ≡ P`. -/
  | par_nil (P : Proc)
  /-- (S∣C) `P ∣ Q ≡ Q ∣ P`. -/
  | par_comm (P Q : Proc)
  /-- (S∣A) `P ∣ (Q ∣ R) ≡ (P ∣ Q) ∣ R`. -/
  | par_assoc (P Q R : Proc)
  /-- (Sν0) `(νx)0 ≡ 0`. -/
  | nu_nil (x : Name)
  /-- (Sν∣) `P ∣ (νx)Q ≡ (νx)(P ∣ Q)`, where `x ∉ fn(P)`. -/
  | nu_par (x : Name) (P Q : Proc)
  /-- (Sνν) `(νx)(νy)P ≡ (νy)(νx)P`. -/
  | nu_nu (x y : Name) (P : Proc)
  /-- (α) `(νy)P ≡ (νy′)(P with y, y′ swapped)`, where `y′ ∉ fn((νy)P)`. -/
  | nu_rn (y y' : Name) (P : Proc)
  /-- (α) `x(y).P ≡ x(y′).(P with y, y′ swapped)`, where `y′ ∉ fn(x(y).P)`. -/
  | inp_rn (x y y' : Name) (P : Proc)
  /-- (α) `!x(y).P ≡ !x(y′).(P with y, y′ swapped)`, where `y′ ∉ fn(!x(y).P)`. -/
  | rep_rn (x y y' : Name) (P : Proc)
  /-- `P ≡ P`. -/
  | refl (P : Proc)
  /-- From `P ≡ Q`, `Q ≡ P`. -/
  | symm (c : SCc)
  /-- From `P ≡ Q` and `Q ≡ R`, `P ≡ R`. -/
  | trans (c d : SCc)
  /-- Under `∣`. -/
  | par (c d : SCc)
  /-- Under `(νy)`. -/
  | nu (y : Name) (c : SCc)
  /-- Under `x⟨y⟩.`. -/
  | out (x y : Name) (c : SCc)
  /-- Under `x(y).`. -/
  | inp (x y : Name) (c : SCc)
  /-- Under `!x(y).`. -/
  | rep (x y : Name) (c : SCc)
  /-- Under `x.inl;`. -/
  | inl (x : Name) (c : SCc)
  /-- Under `x.inr;`. -/
  | inr (x : Name) (c : SCc)
  /-- Under `x.case(·, ·)`. -/
  | case (x : Name) (c d : SCc)
  deriving DecidableEq, Repr, Lean.ToExpr

namespace SCc

/-- Under a prefix with one continuation: from `(P, P')`, `(f P, f P')`. -/
def lift (f : Proc → Proc) : Option (Proc × Proc) → Option (Proc × Proc)
  | some (P, P') => some (f P, f P')
  | none => none

/-- Under a constructor with two continuations. -/
def lift₂ (f : Proc → Proc → Proc) : Option (Proc × Proc) → Option (Proc × Proc) →
    Option (Proc × Proc)
  | some (P, P'), some (Q, Q') => some (f P Q, f P' Q')
  | _, _ => none

/-- **What a certificate proves**: `some (P, Q)` where it proves
`P ≡ₛ Q`, `none` where a side condition fails or two certificates do not
meet. -/
def check : SCc → Option (Proc × Proc)
  | .par_nil P => some (.par P .nil, P)
  | .par_comm P Q => some (.par P Q, .par Q P)
  | .par_assoc P Q R => some (.par P (.par Q R), .par (.par P Q) R)
  | .nu_nil x => some (.nu x .nil, .nil)
  | .nu_par x P Q => if x ∈ P.fn then none else some (.par P (.nu x Q), .nu x (.par P Q))
  | .nu_nu x y P => some (.nu x (.nu y P), .nu y (.nu x P))
  | .nu_rn y y' P =>
      if y' ∈ (Proc.nu y P).fn then none else some (.nu y P, .nu y' (P.swap y y'))
  | .inp_rn x y y' P =>
      if y' ∈ (Proc.inp x y P).fn then none else some (.inp x y P, .inp x y' (P.swap y y'))
  | .rep_rn x y y' P =>
      if y' ∈ (Proc.rep x y P).fn then none else some (.rep x y P, .rep x y' (P.swap y y'))
  | .refl P => some (P, P)
  | .symm c => match c.check with
    | some (P, Q) => some (Q, P)
    | none => none
  | .trans c d => match c.check, d.check with
    | some (P, Q), some (Q', R) => if Q = Q' then some (P, R) else none
    | _, _ => none
  | .par c d => lift₂ .par c.check d.check
  | .nu y c => lift (.nu y) c.check
  | .out x y c => lift (.out x y) c.check
  | .inp x y c => lift (.inp x y) c.check
  | .rep x y c => lift (.rep x y) c.check
  | .inl x c => lift (.inl x) c.check
  | .inr x c => lift (.inr x) c.check
  | .case x c d => lift₂ (.case x) c.check d.check

theorem lift_eq {f : Proc → Proc} {o : Option (Proc × Proc)} {P Q : Proc}
    (h : lift f o = some (P, Q)) : ∃ P₀ Q₀, o = some (P₀, Q₀) ∧ P = f P₀ ∧ Q = f Q₀ := by
  match o, h with
  | some (P₀, Q₀), h =>
    simp only [lift, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨P₀, Q₀, rfl, h.1.symm, h.2.symm⟩
  | none, h => simp [lift] at h

theorem lift₂_eq {f : Proc → Proc → Proc} {o o' : Option (Proc × Proc)} {P Q : Proc}
    (h : lift₂ f o o' = some (P, Q)) :
    ∃ P₀ Q₀ P₁ Q₁, o = some (P₀, Q₀) ∧ o' = some (P₁, Q₁) ∧ P = f P₀ P₁ ∧ Q = f Q₀ Q₁ := by
  match o, o', h with
  | some (P₀, Q₀), some (P₁, Q₁), h =>
    simp only [lift₂, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨P₀, Q₀, P₁, Q₁, rfl, rfl, h.1.symm, h.2.symm⟩
  | none, _, h => simp [lift₂] at h
  | some _, none, h => simp [lift₂] at h

/-- **The check is sound**: what a certificate proves holds. -/
theorem check_sound : ∀ {c : SCc} {P Q : Proc}, c.check = some (P, Q) → P ≡ₛ Q
  | .par_nil P, _, _, h => by
    simp only [check, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .par_nil P
  | .par_comm P Q, _, _, h => by
    simp only [check, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .par_comm P Q
  | .par_assoc P Q R, _, _, h => by
    simp only [check, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .par_assoc P Q R
  | .nu_nil x, _, _, h => by
    simp only [check, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .nu_nil x
  | .nu_par x P Q, _, _, h => by
    unfold check at h
    split at h
    · cases h
    · next hx =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact .nu_par x P Q hx
  | .nu_nu x y P, _, _, h => by
    simp only [check, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .nu_nu x y P
  | .nu_rn y y' P, _, _, h => by
    unfold check at h
    split at h
    · cases h
    · next hy =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact .alpha (.nu_rn y y' P hy)
  | .inp_rn x y y' P, _, _, h => by
    unfold check at h
    split at h
    · cases h
    · next hy =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact .alpha (.inp_rn x y y' P hy)
  | .rep_rn x y y' P, _, _, h => by
    unfold check at h
    split at h
    · cases h
    · next hy =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact .alpha (.rep_rn x y y' P hy)
  | .refl P, _, _, h => by
    simp only [check, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .refl P
  | .symm c, _, _, h => by
    unfold check at h
    split at h
    · next P Q hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact .symm (check_sound hc)
    · cases h
  | .trans c d, _, _, h => by
    unfold check at h
    split at h
    · next P Q Q' R hc hd =>
      split at h
      · next hq =>
        subst hq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact .trans (check_sound hc) (check_sound hd)
      · cases h
    · cases h
  | .par c d, _, _, h => by
    obtain ⟨_, _, _, _, hc, hd, rfl, rfl⟩ := lift₂_eq h
    exact .par (check_sound hc) (check_sound hd)
  | .nu y c, _, _, h => by
    obtain ⟨_, _, hc, rfl, rfl⟩ := lift_eq h
    exact .nu y (check_sound hc)
  | .out x y c, _, _, h => by
    obtain ⟨_, _, hc, rfl, rfl⟩ := lift_eq h
    exact .out x y (check_sound hc)
  | .inp x y c, _, _, h => by
    obtain ⟨_, _, hc, rfl, rfl⟩ := lift_eq h
    exact .inp x y (check_sound hc)
  | .rep x y c, _, _, h => by
    obtain ⟨_, _, hc, rfl, rfl⟩ := lift_eq h
    exact .rep x y (check_sound hc)
  | .inl x c, _, _, h => by
    obtain ⟨_, _, hc, rfl, rfl⟩ := lift_eq h
    exact .inl x (check_sound hc)
  | .inr x c, _, _, h => by
    obtain ⟨_, _, hc, rfl, rfl⟩ := lift_eq h
    exact .inr x (check_sound hc)
  | .case x c d, _, _, h => by
    obtain ⟨_, _, _, _, hc, hd, rfl, rfl⟩ := lift₂_eq h
    exact .case x (check_sound hc) (check_sound hd)

theorem check_symm {c : SCc} {P Q : Proc} (h : c.check = some (P, Q)) :
    (symm c).check = some (Q, P) := by
  simp [check, h]

theorem check_trans {c d : SCc} {P Q R : Proc} (h : c.check = some (P, Q))
    (h' : d.check = some (Q, R)) : (trans c d).check = some (P, R) := by
  simp [check, h, h']

/-- Every α-equivalence has a certificate. -/
theorem alpha_complete {P Q : Proc} (h : Alpha P Q) : ∃ c : SCc, c.check = some (P, Q) := by
  induction h with
  | refl P => exact ⟨.refl P, rfl⟩
  | symm _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨.symm c, check_symm hc⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨c, hc⟩ := ih₁; obtain ⟨d, hd⟩ := ih₂; exact ⟨.trans c d, check_trans hc hd⟩
  | nu_rn y y' P h => exact ⟨.nu_rn y y' P, by simp only [check, if_neg h]⟩
  | inp_rn x y y' P h => exact ⟨.inp_rn x y y' P, by simp only [check, if_neg h]⟩
  | rep_rn x y y' P h => exact ⟨.rep_rn x y y' P, by simp only [check, if_neg h]⟩
  | par _ _ ih₁ ih₂ =>
    obtain ⟨c, hc⟩ := ih₁; obtain ⟨d, hd⟩ := ih₂; exact ⟨.par c d, by simp [check, hc, hd, lift₂]⟩
  | nu y _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨.nu y c, by simp [check, hc, lift]⟩
  | out x y _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨.out x y c, by simp [check, hc, lift]⟩
  | inp x y _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨.inp x y c, by simp [check, hc, lift]⟩
  | rep x y _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨.rep x y c, by simp [check, hc, lift]⟩
  | inl x _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨.inl x c, by simp [check, hc, lift]⟩
  | inr x _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨.inr x c, by simp [check, hc, lift]⟩
  | case x _ _ ih₁ ih₂ =>
    obtain ⟨c, hc⟩ := ih₁; obtain ⟨d, hd⟩ := ih₂
    exact ⟨.case x c d, by simp [check, hc, hd, lift₂]⟩

/-- **Every structural congruence has a certificate.** -/
theorem complete {P Q : Proc} (h : P ≡ₛ Q) : ∃ c : SCc, c.check = some (P, Q) := by
  induction h with
  | par_nil P => exact ⟨.par_nil P, rfl⟩
  | par_comm P Q => exact ⟨.par_comm P Q, rfl⟩
  | par_assoc P Q R => exact ⟨.par_assoc P Q R, rfl⟩
  | nu_nil x => exact ⟨.nu_nil x, rfl⟩
  | nu_par x P Q h => exact ⟨.nu_par x P Q, by simp only [check, if_neg h]⟩
  | nu_nu x y P => exact ⟨.nu_nu x y P, rfl⟩
  | alpha h => exact alpha_complete h
  | refl P => exact ⟨.refl P, rfl⟩
  | symm _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨.symm c, check_symm hc⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨c, hc⟩ := ih₁; obtain ⟨d, hd⟩ := ih₂; exact ⟨.trans c d, check_trans hc hd⟩
  | par _ _ ih₁ ih₂ =>
    obtain ⟨c, hc⟩ := ih₁; obtain ⟨d, hd⟩ := ih₂; exact ⟨.par c d, by simp [check, hc, hd, lift₂]⟩
  | nu y _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨.nu y c, by simp [check, hc, lift]⟩
  | out x y _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨.out x y c, by simp [check, hc, lift]⟩
  | inp x y _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨.inp x y c, by simp [check, hc, lift]⟩
  | rep x y _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨.rep x y c, by simp [check, hc, lift]⟩
  | inl x _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨.inl x c, by simp [check, hc, lift]⟩
  | inr x _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨.inr x c, by simp [check, hc, lift]⟩
  | case x _ _ ih₁ ih₂ =>
    obtain ⟨c, hc⟩ := ih₁; obtain ⟨d, hd⟩ := ih₂
    exact ⟨.case x c d, by simp [check, hc, hd, lift₂]⟩

end SCc

end PiDILL

#axioms_within_file [propext, Quot.sound]
