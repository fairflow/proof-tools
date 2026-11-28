/-
The normal form is invariant (G8c, brief 2-3, the complete half at the
nameless level): structurally congruent nameless processes have matched
normal forms,

    TC D D' → decT D D' = true.

The normal form commutes with renaming (`cd_nf_ren`); `merge`, `bind`
and the prefixes respect matching; each clause of `TC` holds of the
normal forms up to matching.  Theory file: it ends with its bound on
axioms.
-/
import PiDILL.CongNFMatch

namespace PiDILL.CD

/-- Unfold the arithmetic of renamings, split every case, and close by
`omega`, or by `omega` on the arguments of an unknown renaming. -/
macro "cd_arith" : tactic =>
  `(tactic| ((try simp only [skip, unskip, unsh, liftN, oplus, sw, Nat.add_sub_cancel] at *) <;>
    (repeat' split) <;>
    (try simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.sub_sub, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] at *) <;>
    first
    | omega
    | (congr 1 <;> first | omega | (congr 1 <;> first | omega | (congr 1 <;> omega)))))

/-- Split every case of a goal of arithmetic without unknown functions. -/
macro "cd_nat" : tactic => `(tactic| ((try dsimp only at *) <;> (repeat' split) <;> omega))

theorem cd_renL_append (f : Nat → Nat) (l l' : List Th) : renL f (l ++ l') = renL f l ++ renL f l' := by
  simp [cd_renL_eq]

theorem cd_renL_perm (f : Nat → Nat) {l l' : List Th} (h : l.Perm l') : (renL f l).Perm (renL f l') := by
  simp only [cd_renL_eq]; exact h.map _

/-- Threads renamed two ways, matched pairwise. -/
theorem cd_f2_ren {ts : List Th} {α β ρ : Nat → Nat} (h : ∀ i, usesL i ts = true → β i = ρ (α i)) :
    F2 (fun a b => decTh ρ a b = true) (renL α ts) (renL β ts) := by
  simp only [cd_renL_eq]
  exact cd_f2_map (cd_f2_refl (R := fun a b => a = b) fun _ _ => rfl) fun x hx y _ e => by
    subst e
    exact cd_ren_match x fun i hi => h i ((cd_usesL_iff ..).2 ⟨x, hx, hi⟩)

/-- Levels of the same threads, renamed two ways, matched through a
bijection of their binders. -/
theorem cd_lv_ren' {K : Nat} {ts : List Th} {α β ρ σ : Nat → Nat} (hσ : IsBij K σ)
    (h : ∀ i, usesL i ts = true → β i = oplus ρ K σ (α i)) :
    LvRel ρ (K, renL α ts) (K, renL β ts) :=
  ⟨rfl, σ, hσ, renL β ts, .refl _, cd_f2_ren h⟩

/-- The same, the first side not renamed. -/
theorem cd_lv_ren₁ {K : Nat} {ts : List Th} {β ρ σ : Nat → Nat} (hσ : IsBij K σ)
    (h : ∀ i, usesL i ts = true → β i = oplus ρ K σ i) :
    LvRel ρ (K, ts) (K, renL β ts) := by
  have := cd_lv_ren' (α := fun i => i) hσ h
  rwa [cd_renL_id] at this

/-! ## The normal form commutes with renaming -/

theorem cd_merge_ren (N M : Lv) (α : Nat → Nat) :
    merge (N.ren α) (M.ren α) = (merge N M).ren α := by
  simp only [merge, Lv.ren, cd_renL_append, cd_renL_renL, Prod.mk.injEq, true_and]
  congr 1
  · apply cd_renL_ext; intro i; cd_arith
  · apply cd_renL_ext; intro i; cd_arith

theorem cd_liftN_lift_eq {k : Nat} {α : Nat → Nat} {i : Nat} : liftN k (liftN 1 α) i = k ↔ i = k := by
  constructor
  · intro e; revert e; cd_arith
  · intro e; subst e; cd_arith

theorem cd_bind_ren (N : Lv) (α : Nat → Nat) : bind (N.ren (lift α)) = (bind N).ren α := by
  obtain ⟨k, ts⟩ := N
  rw [cd_lift_eq]
  have hu : usesL k (renL (liftN k (liftN 1 α)) ts) = usesL k ts := by
    apply Bool.eq_iff_iff.2
    rw [cd_usesL_renL]
    constructor
    · rintro ⟨i, hi, he⟩; rw [cd_liftN_lift_eq] at he; subst he; exact hi
    · intro h; exact ⟨k, h, cd_liftN_lift_eq.2 rfl⟩
  simp only [bind, Lv.ren, hu]
  cases h : usesL k ts
  · simp only [Bool.false_eq_true, if_false, Prod.mk.injEq, true_and, cd_renL_renL]
    apply cd_renL_congr; intro i hi
    have : i ≠ k := by intro e; subst e; rw [h] at hi; cases hi
    cd_arith
  · simp only [if_true, Prod.mk.injEq, true_and]
    apply cd_renL_ext; intro i; cd_arith

theorem cd_pre_ren (g : Nat) (xs : List V) (N M : Lv) (α : Nat → Nat) :
    (pre g xs N M).ren α = pre g (xs.map (V.ren α)) (N.ren (liftN (bnd g) α)) (M.ren α) := by
  simp [pre, Lv.ren, renL, Th.ren, cd_liftN_zero]

/-- **The normal form commutes with renaming.** -/
theorem cd_nf_ren (D : T) : ∀ α : Nat → Nat, nf (D.ren α) = (nf D).ren α := by
  induction D with
  | nil => intro α; rfl
  | par A B ihA ihB => intro α; simp only [T.ren, nf, ihA, ihB, cd_merge_ren]
  | nu A ih => intro α; simp only [T.ren, nf, ih, cd_bind_ren]
  | out x y A ih =>
    intro α; simp only [T.ren, nf, ih, cd_pre_ren]
    simp [bnd, cd_liftN_zero, Lv.ren, renL]
  | inp x A ih =>
    intro α; simp only [T.ren, nf, ih, cd_pre_ren]
    simp [bnd, cd_lift_eq, Lv.ren, renL]
  | rep x A ih =>
    intro α; simp only [T.ren, nf, ih, cd_pre_ren]
    simp [bnd, cd_lift_eq, Lv.ren, renL]
  | inl x A ih =>
    intro α; simp only [T.ren, nf, ih, cd_pre_ren]
    simp [bnd, cd_liftN_zero, Lv.ren, renL]
  | inr x A ih =>
    intro α; simp only [T.ren, nf, ih, cd_pre_ren]
    simp [bnd, cd_liftN_zero, Lv.ren, renL]
  | case x A B ihA ihB =>
    intro α; simp only [T.ren, nf, ihA, ihB, cd_pre_ren]
    simp [bnd, cd_liftN_zero]

/-! ## Congruence -/

theorem cd_isBij_block {a b : Nat} {σ₁ σ₂ : Nat → Nat} (h₁ : IsBij a σ₁) (h₂ : IsBij b σ₂) :
    IsBij (a + b) (fun i => if i < b then σ₂ i else σ₁ (i - b) + b) := by
  obtain ⟨τ₁, h₁⟩ := h₁
  obtain ⟨τ₂, h₂⟩ := h₂
  refine ⟨fun j => if j < b then τ₂ j else τ₁ (j - b) + b, fun i hi => ?_⟩
  by_cases hib : i < b
  · obtain ⟨c1, c2, c3, c4⟩ := h₂ i hib
    refine ⟨?_, ?_, ?_, ?_⟩ <;> cd_arith
  · obtain ⟨c1, c2, c3, c4⟩ := h₁ (i - b) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> cd_arith

theorem cd_merge_cong {N N' M M' : Lv} (hN : LvRel (fun i => i) N N') (hM : LvRel (fun i => i) M M') :
    LvRel (fun i => i) (merge N M) (merge N' M') := by
  obtain ⟨kN, tsN⟩ := N; obtain ⟨kN', tsN'⟩ := N'
  obtain ⟨kM, tsM⟩ := M; obtain ⟨kM', tsM'⟩ := M'
  obtain ⟨hk, σ₁, hσ₁, l₁, hp₁, hf₁⟩ := hN
  obtain ⟨hk', σ₂, hσ₂, l₂, hp₂, hf₂⟩ := hM
  dsimp only at hk hk' hf₁ hf₂ hp₁ hp₂ ⊢; subst hk hk'
  refine ⟨rfl, _, cd_isBij_block hσ₁ hσ₂, renL (· + kM) l₁ ++ renL (liftN kM (· + kN)) l₂,
    (cd_renL_perm _ hp₁).append (cd_renL_perm _ hp₂), ?_⟩
  simp only [merge, cd_renL_eq]
  refine cd_f2_append (cd_f2_map hf₁ fun x _ y _ h => cd_compat x y _ _ _ _ h fun i _ => ?_)
    (cd_f2_map hf₂ fun x _ y _ h => cd_compat x y _ _ _ _ h fun i _ => ?_)
  · cd_arith
  · by_cases hi : i < kM
    · have := cd_isBij_lt hσ₂ hi
      cd_arith
    · cd_arith

theorem cd_lv_uses0 {N N' : Lv} (h : LvRel (fun i => i) N N') : usesL N'.1 N'.2 = usesL N.1 N.2 := by
  obtain ⟨k, ts⟩ := N; obtain ⟨k', ts'⟩ := N'
  have e := cd_lv_uses (fun a _ b ρ h => cd_uses_match a b ρ h) h 0
  apply Bool.eq_iff_iff.2
  rw [cd_usesL_iff, cd_usesL_iff]
  simp only [Nat.zero_add] at e
  rw [e]
  constructor
  · rintro ⟨i, hi, rfl⟩; simpa using hi
  · intro hi; exact ⟨0, by simpa using hi, rfl⟩

theorem cd_bind_cong {N N' : Lv} (h : LvRel (fun i => i) N N') :
    LvRel (fun i => i) (bind N) (bind N') := by
  have hu := cd_lv_uses0 h
  obtain ⟨k, ts⟩ := N; obtain ⟨k', ts'⟩ := N'
  obtain ⟨hk, σ, hσ, l, hp, hf⟩ := h
  dsimp only at hk hu hf hp; subst hk
  simp only [bind, hu]
  cases hc : usesL k ts
  · simp only [Bool.false_eq_true, if_false]
    refine ⟨rfl, σ, hσ, renL (unsh k) l, cd_renL_perm _ hp, ?_⟩
    simp only [cd_renL_eq]
    refine cd_f2_map hf fun x hx y _ hxy => cd_compat x y _ _ _ _ hxy fun i hi => ?_
    have : i ≠ k := by
      intro e; subst e
      rw [(cd_usesL_iff ..).2 ⟨x, hx, hi⟩] at hc; cases hc
    by_cases h1 : i < k
    · have := cd_isBij_lt hσ h1
      cd_arith
    · cd_arith
  · simp only [if_true]
    obtain ⟨τ, hτ⟩ := hσ
    refine ⟨rfl, fun i => if i < k then σ i else i,
      ⟨fun i => if i < k then τ i else i, fun i hi => ?_⟩, l, hp, ?_⟩
    · by_cases h1 : i < k
      · obtain ⟨c1, c2, c3, c4⟩ := hτ i h1
        refine ⟨?_, ?_, ?_, ?_⟩ <;> cd_arith
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> cd_arith
    · have e : oplus (fun i => i) (k + 1) (fun i => if i < k then σ i else i) =
          oplus (fun i => i) k σ := by
        funext i; cd_arith
      rw [e]; exact hf

theorem cd_pre_cong (g : Nat) (xs : List V) {N N' M M' : Lv} (hN : LvRel (fun i => i) N N')
    (hM : LvRel (fun i => i) M M') : LvRel (fun i => i) (pre g xs N M) (pre g xs N' M') := by
  refine ⟨rfl, _, cd_isBij_id 0, _, .refl _, .cons ?_ .nil⟩
  have e : oplus (fun i => i) 0 (fun i => i) = fun i => i := cd_oplus_id 0
  simp only [pre]
  rw [e, cd_decTh_iff]
  refine ⟨rfl, ?_, ?_, hM⟩
  · conv => rhs; rw [← List.map_id xs]
    apply List.map_congr_left; intro x _; exact cd_vren_id x
  · rw [cd_liftN_id]; exact hN

/-! ## The clauses -/

theorem cd_merge_nil (N : Lv) : merge N (0, []) = N := by
  obtain ⟨k, ts⟩ := N
  simp only [merge, renL, List.append_nil, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  rw [cd_renL_ext (g := fun i => i) (fun i => Nat.add_zero i), cd_renL_id]

theorem cd_merge_comm (N M : Lv) : LvRel (fun i => i) (merge N M) (merge M N) := by
  obtain ⟨kN, tsN⟩ := N; obtain ⟨kM, tsM⟩ := M
  simp only [merge]
  refine ⟨Nat.add_comm _ _, fun i => if i < kM then kN + i else i - kM,
    ⟨fun j => if j < kN then kM + j else j - kN, fun i hi => ?_⟩,
    renL (liftN kN (· + kM)) tsN ++ renL (· + kN) tsM, List.perm_append_comm, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> cd_nat
  · exact cd_f2_append (cd_f2_ren fun i _ => by cd_arith) (cd_f2_ren fun i _ => by cd_arith)

theorem cd_merge_assoc (A B C : Lv) : merge A (merge B C) = merge (merge A B) C := by
  obtain ⟨kA, tsA⟩ := A; obtain ⟨kB, tsB⟩ := B; obtain ⟨kC, tsC⟩ := C
  apply Prod.ext
  · simp only [merge]; omega
  · simp only [merge, cd_renL_append, cd_renL_renL, List.append_assoc]
    congr 1
    · apply cd_renL_ext; intro i; cd_arith
    congr 1 <;> (apply cd_renL_ext; intro i; cd_arith)

theorem cd_bind_nil : bind (0, []) = (0, []) := rfl

theorem cd_nu_par (NA NB : Lv) :
    LvRel (fun i => i) (merge NA (bind NB)) (bind (merge (NA.ren Nat.succ) NB)) := by
  obtain ⟨kA, tsA⟩ := NA; obtain ⟨kB, tsB⟩ := NB
  have hu : usesL (kA + kB) (renL (· + kB) (renL (liftN kA Nat.succ) tsA) ++
      renL (liftN kB (· + kA)) tsB) = usesL kB tsB := by
    apply Bool.eq_iff_iff.2
    rw [cd_usesL_append, cd_renL_renL, cd_usesL_renL, cd_usesL_renL]
    constructor
    · rintro (⟨i, _, he⟩ | ⟨i, hi, he⟩)
      · exfalso; revert he; cd_arith
      · have : i = kB := by revert he; cd_arith
        subst this; exact hi
    · intro h; exact .inr ⟨kB, h, by cd_arith⟩
  simp only [bind, merge, Lv.ren, hu]
  cases hc : usesL kB tsB
  · simp only [Bool.false_eq_true, if_false, cd_renL_append, cd_renL_renL]
    refine ⟨rfl, _, cd_isBij_id _, _, .refl _, cd_f2_append ?_ ?_⟩
    · exact cd_f2_ren fun i _ => by cd_arith
    · refine cd_f2_ren fun i hi => ?_
      have : i ≠ kB := by intro e; subst e; rw [hc] at hi; cases hi
      cd_arith
  · simp only [if_true, cd_renL_renL]
    refine ⟨by omega, fun i => if i < kB then i else if i = kB then kB + kA else i - 1,
      ⟨fun j => if j < kB then j else if j < kB + kA then j + 1 else kB, fun i hi => ?_⟩,
      _, .refl _, cd_f2_append ?_ ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> cd_nat
    · exact cd_f2_ren fun i _ => by cd_arith
    · exact cd_f2_ren fun i _ => by cd_arith

theorem cd_liftN_sw (k i : Nat) :
    liftN k sw i = if i = k then k + 1 else if i = k + 1 then k else i := by
  unfold liftN sw
  (repeat' split) <;> omega

theorem cd_uses_sw (ts : List Th) (k j : Nat) (hj : j = k ∨ j = k + 1) :
    usesL j (renL (liftN k sw) ts) = usesL (if j = k then k + 1 else k) ts := by
  apply Bool.eq_iff_iff.2
  rw [cd_usesL_renL]
  constructor
  · rintro ⟨i, hi, he⟩
    have : i = (if j = k then k + 1 else k) := by
      rw [cd_liftN_sw] at he; revert he; (repeat' split) <;> omega
    rw [← this]; exact hi
  · intro h
    refine ⟨if j = k then k + 1 else k, h, ?_⟩
    rw [cd_liftN_sw]; (repeat' split) <;> omega

theorem cd_uses_unsh (ts : List Th) (k : Nat) (h : usesL k ts = false) :
    usesL k (renL (unsh k) ts) = usesL (k + 1) ts := by
  apply Bool.eq_iff_iff.2
  rw [cd_usesL_renL]
  constructor
  · rintro ⟨i, hi, he⟩
    have : i ≠ k := by intro e; subst e; rw [h] at hi; cases hi
    have : i = k + 1 := by revert he; cd_arith
    rw [← this]; exact hi
  · intro h; exact ⟨k + 1, h, by cd_arith⟩

theorem cd_nu_nu (N : Lv) : LvRel (fun i => i) (bind (bind N)) (bind (bind (N.ren sw))) := by
  obtain ⟨k, ts⟩ := N
  have s0 := cd_uses_sw ts k k (.inl rfl)
  have s1 := cd_uses_sw ts k (k + 1) (.inr rfl)
  simp only [if_true, show ¬ (k + 1 = k) by omega, if_false] at s0 s1
  simp only [Lv.ren]
  cases h0 : usesL k ts <;> cases h1 : usesL (k + 1) ts
  · -- neither used
    have u := cd_uses_unsh ts k h0
    have u' := cd_uses_unsh (renL (liftN k sw) ts) k (by rw [s0, h1])
    simp only [bind, h0, h1, s0, s1, u, u', Bool.false_eq_true, if_false]
    simp only [cd_renL_renL]
    refine cd_lv_ren' (cd_isBij_id _) fun i hi => ?_
    have a : i ≠ k := by intro e; subst e; rw [h0] at hi; cases hi
    have b : i ≠ k + 1 := by intro e; subst e; rw [h1] at hi; cases hi
    rw [cd_liftN_sw]; cd_arith
  · -- only k + 1 used
    have u := cd_uses_unsh ts k h0
    simp only [bind, h0, h1, s0, s1, u, Bool.false_eq_true, if_false, if_true]
    simp only [cd_renL_renL]
    refine cd_lv_ren' (cd_isBij_id _) fun i hi => ?_
    have a : i ≠ k := by intro e; subst e; rw [h0] at hi; cases hi
    rw [cd_liftN_sw]; cd_arith
  · -- only k used
    have u' := cd_uses_unsh (renL (liftN k sw) ts) k (by rw [s0, h1])
    simp only [bind, h0, h1, s0, s1, u', Bool.false_eq_true, if_false, if_true]
    simp only [cd_renL_renL]
    refine cd_lv_ren' (cd_isBij_id _) fun i hi => ?_
    have b : i ≠ k + 1 := by intro e; subst e; rw [h1] at hi; cases hi
    rw [cd_liftN_sw]; cd_arith
  · -- both used
    simp only [bind, h0, h1, s0, s1, if_true]
    refine cd_lv_ren₁ (σ := fun i => if i = k then k + 1 else if i = k + 1 then k else i)
      ⟨fun i => if i = k then k + 1 else if i = k + 1 then k else i, fun i hi => ?_⟩ fun i _ => ?_
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> cd_nat
    · rw [cd_liftN_sw]; cd_arith

/-! ## The normal form is invariant -/

/-- **Structurally congruent nameless processes have matched normal
forms.** -/
theorem cd_tc_nf {D D' : T} (h : TC D D') : LvRel (fun i => i) (nf D) (nf D') := by
  induction h with
  | par_nil A => simp only [nf]; rw [cd_merge_nil]; exact cd_lv_refl _
  | par_comm A B => exact cd_merge_comm _ _
  | par_assoc A B C => simp only [nf]; rw [cd_merge_assoc]; exact cd_lv_refl _
  | nu_nil => exact cd_lv_refl _
  | nu_par A B => simp only [nf]; rw [cd_nf_ren]; exact cd_nu_par _ _
  | nu_nu A => simp only [nf]; rw [cd_nf_ren]; exact cd_nu_nu _
  | refl A => exact cd_lv_refl _
  | symm _ ih => exact cd_lv_symm' ih
  | trans _ _ ih₁ ih₂ => exact cd_lv_trans' ih₁ ih₂
  | par _ _ ih₁ ih₂ => exact cd_merge_cong ih₁ ih₂
  | nu _ ih => exact cd_bind_cong ih
  | out x y _ ih => exact cd_pre_cong _ _ ih (cd_lv_refl _)
  | inp x _ ih => exact cd_pre_cong _ _ ih (cd_lv_refl _)
  | rep x _ ih => exact cd_pre_cong _ _ ih (cd_lv_refl _)
  | inl x _ ih => exact cd_pre_cong _ _ ih (cd_lv_refl _)
  | inr x _ ih => exact cd_pre_cong _ _ ih (cd_lv_refl _)
  | case x _ _ ih₁ ih₂ => exact cd_pre_cong _ _ ih₁ ih₂

/-- **The decision is complete.** -/
theorem cd_decT_complete {D D' : T} (h : TC D D') : decT D D' = true :=
  (cd_decLv_iff _ _ _).2 (cd_tc_nf h)

end PiDILL.CD

#axioms_within_file [propext, Quot.sound]
