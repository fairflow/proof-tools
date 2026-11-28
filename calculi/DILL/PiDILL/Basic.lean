/-
Lemmas on free and bound names: of a swap, a renaming, α-equivalence and
structural congruence; and S0, the free names of a typed process are
declared (`FnDeclared`), from a stronger invariant (`fn_typed`) that G2′
also uses.  Theory file: it ends with its bound on axioms.
-/
import PiDILL.Statements

namespace PiDILL

open DILL Proc

/-! ## The transposition -/

theorem tr_tr (a b n : Name) : tr a b (tr a b n) = n := by
  unfold tr
  by_cases h1 : n = a
  · subst h1
    by_cases h2 : b = n <;> simp [h2]
  · by_cases h2 : n = b
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem eq_tr_iff (a b n m : Name) : n = tr a b m ↔ tr a b n = m :=
  ⟨fun h => h ▸ tr_tr a b m, fun h => h ▸ (tr_tr a b n).symm⟩

/-! ## Free names of a swap, a renaming -/

theorem mem_fn_swap (a b n : Name) (P : Proc) : n ∈ (P.swap a b).fn ↔ tr a b n ∈ P.fn := by
  induction P generalizing n with
  | nil => simp [swap, fn]
  | par P Q ihP ihQ => simp [swap, fn, ihP, ihQ]
  | nu w P ih => simp [swap, fn, List.mem_filter, ih, eq_tr_iff]
  | out x y P ih => simp [swap, fn, ih, eq_tr_iff]
  | inp x w P ih => simp [swap, fn, List.mem_filter, ih, eq_tr_iff]
  | rep x w P ih => simp [swap, fn, List.mem_filter, ih, eq_tr_iff]
  | inl x P ih => simp [swap, fn, ih, eq_tr_iff]
  | inr x P ih => simp [swap, fn, ih, eq_tr_iff]
  | case x P Q ihP ihQ => simp [swap, fn, ihP, ihQ, eq_tr_iff]

theorem mem_fn_sub {x u n a : Name} (h : n = Proc.sub x u a) : n = x ∨ (n = a ∧ n ≠ u) := by
  unfold Proc.sub at h
  by_cases ha : a = u
  · simp [ha] at h; exact .inl h
  · simp [ha] at h; subst h; exact .inr ⟨rfl, ha⟩

/-- A free name of `P{x/u}` is `x`, or a free name of `P` other than `u`. -/
theorem mem_fn_rename {x u n : Name} {P : Proc} (h : n ∈ (P.rename x u).fn) :
    n = x ∨ (n ∈ P.fn ∧ n ≠ u) := by
  induction P generalizing n with
  | nil => simp [rename, fn] at h
  | par P Q ihP ihQ =>
    simp only [rename, fn, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases ihP h with h | h
      · exact .inl h
      · exact .inr ⟨.inl h.1, h.2⟩
    · rcases ihQ h with h | h
      · exact .inl h
      · exact .inr ⟨.inr h.1, h.2⟩
  | nu w P ih =>
    unfold rename at h
    by_cases hw : w = u
    · simp only [hw, if_true, fn, List.mem_filter, bne_iff_ne] at h
      subst hw; exact .inr ⟨by simp [fn, List.mem_filter, h.1, h.2], h.2⟩
    · simp only [hw, if_false, fn, List.mem_filter, bne_iff_ne] at h
      rcases ih h.1 with h' | h'
      · exact .inl h'
      · exact .inr ⟨by simp [fn, List.mem_filter, h'.1, h.2], h'.2⟩
  | out a b P ih =>
    simp only [rename, fn, List.mem_cons] at h
    rcases h with h | h | h
    · rcases mem_fn_sub h with h | h
      · exact .inl h
      · exact .inr ⟨by simp [fn, h.1], h.2⟩
    · rcases mem_fn_sub h with h | h
      · exact .inl h
      · exact .inr ⟨by simp [fn, h.1], h.2⟩
    · rcases ih h with h | h
      · exact .inl h
      · exact .inr ⟨by simp [fn, h.1], h.2⟩
  | inp a w P ih =>
    unfold rename at h
    by_cases hw : w = u
    · simp only [hw, if_true, fn, List.mem_cons, List.mem_filter, bne_iff_ne] at h
      subst hw
      rcases h with h | h
      · rcases mem_fn_sub h with h | h
        · exact .inl h
        · exact .inr ⟨by simp [fn, h.1], h.2⟩
      · exact .inr ⟨by simp [fn, List.mem_filter, h.1, h.2], h.2⟩
    · simp only [hw, if_false, fn, List.mem_cons, List.mem_filter, bne_iff_ne] at h
      rcases h with h | h
      · rcases mem_fn_sub h with h | h
        · exact .inl h
        · exact .inr ⟨by simp [fn, h.1], h.2⟩
      · rcases ih h.1 with h' | h'
        · exact .inl h'
        · exact .inr ⟨by simp [fn, List.mem_filter, h'.1, h.2], h'.2⟩
  | rep a w P ih =>
    unfold rename at h
    by_cases hw : w = u
    · simp only [hw, if_true, fn, List.mem_cons, List.mem_filter, bne_iff_ne] at h
      subst hw
      rcases h with h | h
      · rcases mem_fn_sub h with h | h
        · exact .inl h
        · exact .inr ⟨by simp [fn, h.1], h.2⟩
      · exact .inr ⟨by simp [fn, List.mem_filter, h.1, h.2], h.2⟩
    · simp only [hw, if_false, fn, List.mem_cons, List.mem_filter, bne_iff_ne] at h
      rcases h with h | h
      · rcases mem_fn_sub h with h | h
        · exact .inl h
        · exact .inr ⟨by simp [fn, h.1], h.2⟩
      · rcases ih h.1 with h' | h'
        · exact .inl h'
        · exact .inr ⟨by simp [fn, List.mem_filter, h'.1, h.2], h'.2⟩
  | inl a P ih =>
    simp only [rename, fn, List.mem_cons] at h
    rcases h with h | h
    · rcases mem_fn_sub h with h | h
      · exact .inl h
      · exact .inr ⟨by simp [fn, h.1], h.2⟩
    · rcases ih h with h | h
      · exact .inl h
      · exact .inr ⟨by simp [fn, h.1], h.2⟩
  | inr a P ih =>
    simp only [rename, fn, List.mem_cons] at h
    rcases h with h | h
    · rcases mem_fn_sub h with h | h
      · exact .inl h
      · exact .inr ⟨by simp [fn, h.1], h.2⟩
    · rcases ih h with h | h
      · exact .inl h
      · exact .inr ⟨by simp [fn, h.1], h.2⟩
  | case a P Q ihP ihQ =>
    simp only [rename, fn, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · rcases mem_fn_sub h with h | h
      · exact .inl h
      · exact .inr ⟨by simp [fn, h.1], h.2⟩
    · rcases ihP h with h | h
      · exact .inl h
      · exact .inr ⟨by simp [fn, h.1], h.2⟩
    · rcases ihQ h with h | h
      · exact .inl h
      · exact .inr ⟨by simp [fn, h.1], h.2⟩

/-- Renaming leaves the bound names as they are. -/
theorem bn_rename (x u : Name) (P : Proc) : (P.rename x u).bn = P.bn := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => simp [rename, bn, ihP, ihQ]
  | nu w P ih => unfold rename; split <;> simp [bn, ih]
  | out a b P ih => simp [rename, bn, ih]
  | inp a w P ih => unfold rename; split <;> simp [bn, ih]
  | rep a w P ih => unfold rename; split <;> simp [bn, ih]
  | inl a P ih => simp [rename, bn, ih]
  | inr a P ih => simp [rename, bn, ih]
  | case a P Q ihP ihQ => simp [rename, bn, ihP, ihQ]

/-! ## α-equivalence and structural congruence keep the free names -/

/-- Renaming a bound `y` to `y′` not free in `(νy)P` keeps the free
names of the scope outside the binder. -/
theorem mem_fn_swap_bound {y y' n : Name} {P : Proc} (h : ¬ (y' ∈ P.fn ∧ y' ≠ y)) :
    (n ∈ (P.swap y y').fn ∧ n ≠ y') ↔ (n ∈ P.fn ∧ n ≠ y) := by
  rw [mem_fn_swap]
  by_cases hyy : y' = y
  · subst hyy
    have : tr y' y' n = n := by unfold tr; by_cases h1 : n = y' <;> simp [h1]
    rw [this]
  · have hy' : y' ∉ P.fn := fun hm => h ⟨hm, hyy⟩
    constructor
    · rintro ⟨hm, hn⟩
      by_cases hny : n = y
      · subst hny; simp [tr] at hm; exact absurd hm hy'
      · have : tr y y' n = n := by simp [tr, hny, hn]
        rw [this] at hm; exact ⟨hm, hny⟩
    · rintro ⟨hm, hn⟩
      have hn' : n ≠ y' := fun e => hy' (e ▸ hm)
      have : tr y y' n = n := by simp [tr, hn, hn']
      rw [this]; exact ⟨hm, hn'⟩

theorem fn_alpha {P Q : Proc} (h : Alpha P Q) (n : Name) : n ∈ P.fn ↔ n ∈ Q.fn := by
  induction h generalizing n with
  | refl => exact Iff.rfl
  | symm _ ih => exact (ih n).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ n).trans (ih₂ n)
  | nu_rn y y' P h =>
    simp only [fn, List.mem_filter, bne_iff_ne] at h ⊢
    exact (mem_fn_swap_bound h).symm
  | inp_rn x y y' P h =>
    simp only [fn, List.mem_cons, List.mem_filter, bne_iff_ne, not_or] at h ⊢
    rw [mem_fn_swap_bound h.2]
  | rep_rn x y y' P h =>
    simp only [fn, List.mem_cons, List.mem_filter, bne_iff_ne, not_or] at h ⊢
    rw [mem_fn_swap_bound h.2]
  | par _ _ ih₁ ih₂ => simp [fn, ih₁, ih₂]
  | nu y _ ih => simp [fn, List.mem_filter, ih]
  | out x y _ ih => simp [fn, ih]
  | inp x y _ ih => simp [fn, List.mem_filter, ih]
  | rep x y _ ih => simp [fn, List.mem_filter, ih]
  | inl x _ ih => simp [fn, ih]
  | inr x _ ih => simp [fn, ih]
  | case x _ _ ih₁ ih₂ => simp [fn, ih₁, ih₂]

theorem fn_scong {P Q : Proc} (h : P ≡ₛ Q) (n : Name) : n ∈ P.fn ↔ n ∈ Q.fn := by
  induction h generalizing n with
  | par_nil P => simp [fn]
  | par_comm P Q => simp [fn, or_comm]
  | par_assoc P Q R => simp [fn]
  | nu_nil x => simp [fn]
  | nu_par x P Q h =>
    simp only [fn, List.mem_append, List.mem_filter, bne_iff_ne]
    constructor
    · rintro (hm | ⟨hm, hx⟩)
      · exact ⟨.inl hm, fun e => h (e ▸ hm)⟩
      · exact ⟨.inr hm, hx⟩
    · rintro ⟨hm | hm, hx⟩
      · exact .inl hm
      · exact .inr ⟨hm, hx⟩
  | nu_nu x y P =>
    simp only [fn, List.mem_filter, bne_iff_ne]
    constructor <;> (rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩)
  | alpha h => exact fn_alpha h n
  | refl => exact Iff.rfl
  | symm _ ih => exact (ih n).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ n).trans (ih₂ n)
  | par _ _ ih₁ ih₂ => simp [fn, ih₁, ih₂]
  | nu y _ ih => simp [fn, List.mem_filter, ih]
  | out x y _ ih => simp [fn, ih]
  | inp x y _ ih => simp [fn, List.mem_filter, ih]
  | rep x y _ ih => simp [fn, List.mem_filter, ih]
  | inl x _ ih => simp [fn, ih]
  | inr x _ ih => simp [fn, ih]
  | case x _ _ ih₁ ih₂ => simp [fn, ih₁, ih₂]

/-! ## S0 -/

/-- Where a free name of a typed process comes from: it is the channel
provided, an unrestricted name, or a linear name whose type is not `1`. -/
def FnOrigin (j : PJ) (n : Name) : Prop :=
  n = j.chan ∨ n ∈ j.unr.map (·.1) ∨ ∃ A, (n, A) ∈ j.lin ∧ A ≠ 𝟏

theorem mem_perm {Ξ L : List Hyp} {p : Hyp} (h : Ξ.Perm L) (hp : p ∈ L) : p ∈ Ξ :=
  h.symm.subset hp

/-- **The invariant behind S0 and G2′**: every free name of a typed
process is the channel provided, an unrestricted name, or a linear name
not of type `1`. -/
theorem fn_typed {j : PJ} (t : Typ j) : ∀ n ∈ j.proc.fn, FnOrigin j n := by
  induction t with
  | oneL x Δ h w d ih =>
    intro n hn
    rcases ih n hn with e | e | ⟨A, hA, hA1⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr ⟨A, mem_perm h (.tail _ hA), hA1⟩)
  | oneR w => intro n hn; simp [fn] at hn
  | tensorL x y A B Δ h w d ih =>
    intro n hn
    simp only [fn, List.mem_cons, List.mem_filter, bne_iff_ne] at hn
    rcases hn with e | ⟨hn, hny⟩
    · exact .inr (.inr ⟨A ⊗ B, by rw [e]; exact mem_perm h (.head _), by simp⟩)
    rcases ih n hn with e | e | ⟨A', hA, hA1⟩
    · exact .inl e
    · exact .inr (.inl e)
    · simp only [List.mem_cons, Prod.mk.injEq] at hA
      rcases hA with ⟨e, _⟩ | ⟨e, _⟩ | hA
      · exact absurd e hny
      · exact .inr (.inr ⟨A ⊗ B, by rw [e]; exact mem_perm h (.head _), by simp⟩)
      · exact .inr (.inr ⟨A', mem_perm h (.tail _ hA), hA1⟩)
  | tensorR Δ Δ' h w fr d₁ d₂ ih₁ ih₂ =>
    intro n hn
    simp only [fn, List.mem_cons, List.mem_filter, bne_iff_ne, List.mem_append] at hn
    rcases hn with ⟨e | e | hn | hn, hny⟩
    · exact .inl e
    · exact absurd e hny
    · rcases ih₁ n hn with e | e | ⟨A', hA, hA1⟩
      · exact absurd e hny
      · exact .inr (.inl e)
      · exact .inr (.inr ⟨A', mem_perm h (List.mem_append_left _ hA), hA1⟩)
    · rcases ih₂ n hn with e | e | ⟨A', hA, hA1⟩
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr ⟨A', mem_perm h (List.mem_append_right _ hA), hA1⟩)
  | lolliL x y A B Δ Δ' h w fr d₁ d₂ ih₁ ih₂ =>
    intro n hn
    simp only [fn, List.mem_cons, List.mem_filter, bne_iff_ne, List.mem_append] at hn
    rcases hn with ⟨e | e | hn | hn, hny⟩
    · exact .inr (.inr ⟨A ⊸ B, by rw [e]; exact mem_perm h (.head _), by simp⟩)
    · exact absurd e hny
    · rcases ih₁ n hn with e | e | ⟨A', hA, hA1⟩
      · exact absurd e hny
      · exact .inr (.inl e)
      · exact .inr (.inr ⟨A', mem_perm h (.tail _ (List.mem_append_left _ hA)), hA1⟩)
    · rcases ih₂ n hn with e | e | ⟨A', hA, hA1⟩
      · exact .inl e
      · exact .inr (.inl e)
      · simp only [List.mem_cons, Prod.mk.injEq] at hA
        rcases hA with ⟨e, _⟩ | hA
        · exact .inr (.inr ⟨A ⊸ B, by rw [e]; exact mem_perm h (.head _), by simp⟩)
        · exact .inr (.inr ⟨A', mem_perm h (.tail _ (List.mem_append_right _ hA)), hA1⟩)
  | lolliR w d ih =>
    intro n hn
    simp only [fn, List.mem_cons, List.mem_filter, bne_iff_ne] at hn
    rcases hn with e | ⟨hn, hny⟩
    · exact .inl e
    rcases ih n hn with e | e | ⟨A', hA, hA1⟩
    · exact .inl e
    · exact .inr (.inl e)
    · simp only [List.mem_cons, Prod.mk.injEq] at hA
      rcases hA with ⟨e, _⟩ | hA
      · exact absurd e hny
      · exact .inr (.inr ⟨A', hA, hA1⟩)
  | cut x A Δ Δ' h w fr d₁ d₂ ih₁ ih₂ =>
    intro n hn
    simp only [fn, List.mem_filter, bne_iff_ne, List.mem_append] at hn
    rcases hn with ⟨hn | hn, hnx⟩
    · rcases ih₁ n hn with e | e | ⟨A', hA, hA1⟩
      · exact absurd e hnx
      · exact .inr (.inl e)
      · exact .inr (.inr ⟨A', mem_perm h (List.mem_append_left _ hA), hA1⟩)
    · rcases ih₂ n hn with e | e | ⟨A', hA, hA1⟩
      · exact .inl e
      · exact .inr (.inl e)
      · simp only [List.mem_cons, Prod.mk.injEq] at hA
        rcases hA with ⟨e, _⟩ | hA
        · exact absurd e hnx
        · exact .inr (.inr ⟨A', mem_perm h (List.mem_append_right _ hA), hA1⟩)
  | cutU u y A w fr d₁ d₂ ih₁ ih₂ =>
    intro n hn
    simp only [fn, List.mem_filter, bne_iff_ne, List.mem_append, List.mem_cons] at hn
    rcases hn with ⟨(e | ⟨hn, hny⟩) | hn, hnu⟩
    · exact absurd e hnu
    · rcases ih₁ n hn with e | e | ⟨A', hA, _⟩
      · exact absurd e hny
      · exact .inr (.inl e)
      · simp at hA
    · rcases ih₂ n hn with e | e | ⟨A', hA, hA1⟩
      · exact .inl e
      · simp only [List.map_cons, List.mem_cons] at e
        rcases e with e | e
        · exact absurd e hnu
        · exact .inr (.inl e)
      · exact .inr (.inr ⟨A', hA, hA1⟩)
  | copy u y A hΓ w fr d ih =>
    intro n hn
    simp only [fn, List.mem_filter, bne_iff_ne, List.mem_cons] at hn
    rcases hn with ⟨e | e | hn, hny⟩
    · exact .inr (.inl (by rw [e]; exact List.mem_map_of_mem (f := (·.1)) hΓ))
    · exact absurd e hny
    · rcases ih n hn with e | e | ⟨A', hA, hA1⟩
      · exact .inl e
      · exact .inr (.inl e)
      · simp only [List.mem_cons, Prod.mk.injEq] at hA
        rcases hA with ⟨e, _⟩ | hA
        · exact absurd e hny
        · exact .inr (.inr ⟨A', hA, hA1⟩)
  | bangL x u A Δ h hb hr w d ih =>
    intro n hn
    subst hr
    rcases mem_fn_rename hn with e | ⟨hn, hnu⟩
    · exact .inr (.inr ⟨!A, by rw [e]; exact mem_perm h (.head _), by simp⟩)
    rcases ih n hn with e | e | ⟨A', hA, hA1⟩
    · exact .inl e
    · simp only [List.map_cons, List.mem_cons] at e
      rcases e with e | e
      · exact absurd e hnu
      · exact .inr (.inl e)
    · exact .inr (.inr ⟨A', mem_perm h (.tail _ hA), hA1⟩)
  | bangR w d ih =>
    intro n hn
    simp only [fn, List.mem_cons, List.mem_filter, bne_iff_ne] at hn
    rcases hn with e | ⟨hn, hny⟩
    · exact .inl e
    rcases ih n hn with e | e | ⟨A', hA, _⟩
    · exact absurd e hny
    · exact .inr (.inl e)
    · simp at hA
  | plusL x A B Δ h w d₁ d₂ ih₁ ih₂ =>
    intro n hn
    simp only [fn, List.mem_cons, List.mem_append] at hn
    rcases hn with e | hn | hn
    · exact .inr (.inr ⟨A ⊕ B, by rw [e]; exact mem_perm h (.head _), by simp⟩)
    · rcases ih₁ n hn with e | e | ⟨A', hA, hA1⟩
      · exact .inl e
      · exact .inr (.inl e)
      · simp only [List.mem_cons, Prod.mk.injEq] at hA
        rcases hA with ⟨e, _⟩ | hA
        · exact .inr (.inr ⟨A ⊕ B, by rw [e]; exact mem_perm h (.head _), by simp⟩)
        · exact .inr (.inr ⟨A', mem_perm h (.tail _ hA), hA1⟩)
    · rcases ih₂ n hn with e | e | ⟨A', hA, hA1⟩
      · exact .inl e
      · exact .inr (.inl e)
      · simp only [List.mem_cons, Prod.mk.injEq] at hA
        rcases hA with ⟨e, _⟩ | hA
        · exact .inr (.inr ⟨A ⊕ B, by rw [e]; exact mem_perm h (.head _), by simp⟩)
        · exact .inr (.inr ⟨A', mem_perm h (.tail _ hA), hA1⟩)
  | withL₂ x A B Δ h w d ih =>
    intro n hn
    simp only [fn, List.mem_cons] at hn
    rcases hn with e | hn
    · exact .inr (.inr ⟨A & B, by rw [e]; exact mem_perm h (.head _), by simp⟩)
    · rcases ih n hn with e | e | ⟨A', hA, hA1⟩
      · exact .inl e
      · exact .inr (.inl e)
      · simp only [List.mem_cons, Prod.mk.injEq] at hA
        rcases hA with ⟨e, _⟩ | hA
        · exact .inr (.inr ⟨A & B, by rw [e]; exact mem_perm h (.head _), by simp⟩)
        · exact .inr (.inr ⟨A', mem_perm h (.tail _ hA), hA1⟩)
  | withR w d₁ d₂ ih₁ ih₂ =>
    intro n hn
    simp only [fn, List.mem_cons, List.mem_append] at hn
    rcases hn with e | hn | hn
    · exact .inl e
    · exact ih₁ n hn
    · exact ih₂ n hn
  | withL₁ x A B Δ h w d ih =>
    intro n hn
    simp only [fn, List.mem_cons] at hn
    rcases hn with e | hn
    · exact .inr (.inr ⟨A & B, by rw [e]; exact mem_perm h (.head _), by simp⟩)
    · rcases ih n hn with e | e | ⟨A', hA, hA1⟩
      · exact .inl e
      · exact .inr (.inl e)
      · simp only [List.mem_cons, Prod.mk.injEq] at hA
        rcases hA with ⟨e, _⟩ | hA
        · exact .inr (.inr ⟨A & B, by rw [e]; exact mem_perm h (.head _), by simp⟩)
        · exact .inr (.inr ⟨A', mem_perm h (.tail _ hA), hA1⟩)
  | plusR₁ w d ih =>
    intro n hn
    simp only [fn, List.mem_cons] at hn
    rcases hn with e | hn
    · exact .inl e
    · exact ih n hn
  | plusR₂ w d ih =>
    intro n hn
    simp only [fn, List.mem_cons] at hn
    rcases hn with e | hn
    · exact .inl e
    · exact ih n hn
  | equiv e d ih =>
    intro n hn
    exact ih n ((fn_scong e n).mpr hn)

/-- **S0** (`FnDeclared`): the free names of a typed process are among
the names its judgment declares. -/
theorem fnDeclared : FnDeclared := by
  intro j t n hn
  simp only [PJ.names, List.mem_append, List.mem_singleton]
  rcases fn_typed t n hn with e | e | ⟨A, hA, _⟩
  · exact .inr e
  · exact .inl (.inl e)
  · exact .inl (.inr (List.mem_map_of_mem (f := (·.1)) hA))

end PiDILL

#axioms_within_file [propext, Quot.sound]
