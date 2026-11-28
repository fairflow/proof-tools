/-
**G8a and G8b**: certifiers for and against structural congruence, in
the shape of lean-certify (brief 2-3, amended 21:00).

* G8a, `scongCertifier : SCongCertifier`.  The certificates are the `SCc`
  terms of `PiDILL/Cong.lean`; the checker is `c.check == some s`, its
  soundness `SCc.check_sound`.  It accepts every true question
  (`cd_scongCertifier_complete`, from `SCc.complete`).
* G8b, `scongRefuter : SCongRefuter SCr`.  A refutation certificate is
  a reason, `SCr`:
  - `fn n`: the name `n` is free on one side and not on the other
    (`fn_scong`);
  - `count g d`: the two sides have different numbers of prefixes of
    kind `g` (0 output, 1 input, 2 replicated input, 3 left choice,
    4 right choice, 5 case offer) under exactly `d` prefixes
    (`cd_cnt_scong`);
  - `nf`: the decision of G8c answers `false` (`cd_scongB_iff`).
  The first two are cheap invariants, and incomplete (`SCTest.lean` pins
  pairs they leave unsettled); the third is complete.

Theory file: it ends with its bound on axioms.
-/
import PiDILL.CongDecide
import LeanCertify

namespace PiDILL

open Proc

/-! ## G8a: the certifier for `≡ₛ` -/

theorem cd_check_beq {c : SCc} {s : SCongSpec} : (c.check == some s) = true ↔ c.check = some s := by
  constructor
  · intro h; exact eq_of_beq h
  · intro h; rw [h]; exact beq_self_eq_true _

/-- **G8a**: certificates `SCc`, checked by computing what they prove. -/
def scongCertifier : SCongCertifier where
  check s c := c.check == some s
  sound s c h := SCc.check_sound (cd_check_beq.1 h)

theorem cd_scongCertifier_check_iff (s : SCongSpec) (c : SCc) :
    scongCertifier.check s c = true ↔ c.check = some s := cd_check_beq

/-- **G8a is complete**: every true question has a certificate it accepts. -/
theorem cd_scongCertifier_complete : SCongCertifierComplete scongCertifier := by
  intro s h
  obtain ⟨c, hc⟩ := SCc.complete h
  exact ⟨c, cd_check_beq.2 hc⟩

/-! ## G8b: invariants of `≡ₛ` -/

/-- One if the prefix is of kind `g` and at depth `0`; at a greater depth,
what is below it. -/
def cdPre (g g' d r : Nat) : Nat := if d = 0 then (if g = g' then 1 else 0) else r

/-- The number of prefixes of kind `g` under exactly `d` prefixes
(restrictions and parallel compositions do not count). -/
def cnt (g : Nat) : Nat → Proc → Nat
  | _, .nil => 0
  | d, .par P Q => cnt g d P + cnt g d Q
  | d, .nu _ P => cnt g d P
  | d, .out _ _ P => cdPre g 0 d (cnt g (d - 1) P)
  | d, .inp _ _ P => cdPre g 1 d (cnt g (d - 1) P)
  | d, .rep _ _ P => cdPre g 2 d (cnt g (d - 1) P)
  | d, .inl _ P => cdPre g 3 d (cnt g (d - 1) P)
  | d, .inr _ P => cdPre g 4 d (cnt g (d - 1) P)
  | d, .case _ P Q => cdPre g 5 d (cnt g (d - 1) P + cnt g (d - 1) Q)

theorem cd_cnt_swap (g a b : Nat) (P : Proc) : ∀ d, cnt g d (P.swap a b) = cnt g d P := by
  induction P with
  | nil => intro d; rfl
  | par P Q ihP ihQ => intro d; simp only [swap, cnt, ihP, ihQ]
  | nu w P ih => intro d; simp only [swap, cnt, ih]
  | out x y P ih => intro d; simp only [swap, cnt, ih]
  | inp x w P ih => intro d; simp only [swap, cnt, ih]
  | rep x w P ih => intro d; simp only [swap, cnt, ih]
  | inl x P ih => intro d; simp only [swap, cnt, ih]
  | inr x P ih => intro d; simp only [swap, cnt, ih]
  | case x P Q ihP ihQ => intro d; simp only [swap, cnt, ihP, ihQ]

theorem cd_cnt_alpha (g : Nat) {P Q : Proc} (h : Alpha P Q) : ∀ d, cnt g d P = cnt g d Q := by
  induction h with
  | refl => intro d; rfl
  | symm _ ih => intro d; exact (ih d).symm
  | trans _ _ ih₁ ih₂ => intro d; exact (ih₁ d).trans (ih₂ d)
  | nu_rn y y' P _ => intro d; simp only [cnt, cd_cnt_swap]
  | inp_rn x y y' P _ => intro d; simp only [cnt, cd_cnt_swap]
  | rep_rn x y y' P _ => intro d; simp only [cnt, cd_cnt_swap]
  | par _ _ ih₁ ih₂ => intro d; simp only [cnt, ih₁, ih₂]
  | nu y _ ih => intro d; simp only [cnt, ih]
  | out x y _ ih => intro d; simp only [cnt, ih]
  | inp x y _ ih => intro d; simp only [cnt, ih]
  | rep x y _ ih => intro d; simp only [cnt, ih]
  | inl x _ ih => intro d; simp only [cnt, ih]
  | inr x _ ih => intro d; simp only [cnt, ih]
  | case x _ _ ih₁ ih₂ => intro d; simp only [cnt, ih₁, ih₂]

/-- **The counts are invariants of `≡ₛ`.** -/
theorem cd_cnt_scong (g : Nat) {P Q : Proc} (h : P ≡ₛ Q) : ∀ d, cnt g d P = cnt g d Q := by
  induction h with
  | par_nil P => intro d; simp only [cnt, Nat.add_zero]
  | par_comm P Q => intro d; simp only [cnt]; exact Nat.add_comm _ _
  | par_assoc P Q R => intro d; simp only [cnt]; exact (Nat.add_assoc _ _ _).symm
  | nu_nil x => intro d; rfl
  | nu_par x P Q _ => intro d; rfl
  | nu_nu x y P => intro d; rfl
  | alpha h => exact cd_cnt_alpha g h
  | refl => intro d; rfl
  | symm _ ih => intro d; exact (ih d).symm
  | trans _ _ ih₁ ih₂ => intro d; exact (ih₁ d).trans (ih₂ d)
  | par _ _ ih₁ ih₂ => intro d; simp only [cnt, ih₁, ih₂]
  | nu y _ ih => intro d; simp only [cnt, ih]
  | out x y _ ih => intro d; simp only [cnt, ih]
  | inp x y _ ih => intro d; simp only [cnt, ih]
  | rep x y _ ih => intro d; simp only [cnt, ih]
  | inl x _ ih => intro d; simp only [cnt, ih]
  | inr x _ ih => intro d; simp only [cnt, ih]
  | case x _ _ ih₁ ih₂ => intro d; simp only [cnt, ih₁, ih₂]

/-! ## G8b: the certifier against `≡ₛ` -/

/-- **A reason two processes are not structurally congruent.** -/
inductive SCr where
  /-- The name is free on one side only. -/
  | fn (n : Name)
  /-- The numbers of prefixes of kind `g` at depth `d` differ. -/
  | count (g d : Nat)
  /-- The decision of G8c answers `false`. -/
  | nf
  deriving DecidableEq, Repr, Lean.ToExpr

/-- Does the reason hold of the question? -/
def SCr.check (s : SCongSpec) : SCr → Bool
  | .fn n => s.1.fn.contains n != s.2.fn.contains n
  | .count g d => cnt g d s.1 != cnt g d s.2
  | .nf => !scongB s.1 s.2

theorem cd_scr_sound (s : SCongSpec) (r : SCr) (h : r.check s = true) : ¬ SCongHolds s := by
  intro hs
  unfold SCongHolds at hs
  cases r with
  | fn n =>
    have e := fn_scong hs n
    have e' : s.1.fn.contains n = s.2.fn.contains n := by
      cases h1 : s.1.fn.contains n <;> cases h2 : s.2.fn.contains n
      · rfl
      · exact absurd (e.2 (List.contains_iff_mem.1 h2)) (by
          intro hm; rw [List.contains_iff_mem.2 hm] at h1; cases h1)
      · exact absurd (e.1 (List.contains_iff_mem.1 h1)) (by
          intro hm; rw [List.contains_iff_mem.2 hm] at h2; cases h2)
      · rfl
    simp only [SCr.check, e', bne_self_eq_false] at h
    cases h
  | count g d =>
    have e := cd_cnt_scong g hs d
    simp only [SCr.check, e, bne_self_eq_false] at h
    cases h
  | nf =>
    have e := cd_scongB_iff.2 hs
    simp only [SCr.check, e, Bool.not_true] at h
    cases h

/-- **G8b**: reasons checked against the question. -/
def scongRefuter : SCongRefuter SCr where
  check s r := r.check s
  sound s r h := cd_scr_sound s r h

/-- The refuter is complete through its third reason. -/
theorem cd_scongRefuter_complete (s : SCongSpec) (h : ¬ SCongHolds s) :
    scongRefuter.check s .nf = true := by
  show (!scongB s.1 s.2) = true
  cases e : scongB s.1 s.2
  · rfl
  · exact absurd (cd_scongB_iff.1 e) h

/-! ## Facts from a checked batch -/

/-- A row of a list all of whose rows pass a Boolean check passes it:
how the file of facts reads one fact out of a batch the kernel checked
in chunks. -/
theorem cd_all_get {α : Type} {f : α → Bool} {l : List α} (h : l.all f = true) (i : Nat)
    (hi : i < l.length) : f l[i] = true :=
  List.all_eq_true.1 h _ (List.getElem_mem hi)

end PiDILL

#axioms_within_file [propext, Quot.sound]
