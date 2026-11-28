/-
The matching of normal forms (`decTh`, `decLv` of `CongNFDefs.lean`):
characterised by a bijection of each level's binders and a one-to-one
pairing of its threads (`LvRel`); reflexive up to a renaming, symmetric,
transitive, compatible with renamings, and it carries the indices used.
G8c, brief 2-3.  Theory file: it ends with its bound on axioms.
-/
import PiDILL.CongNFBasic

namespace PiDILL.CD

/-! ## What the search finds -/

theorem cd_decL_iff (ρ : Nat → Nat) : ∀ (ts ts' : List Th), decL ρ ts ts' = true ↔
    ∃ l, l.Perm ts' ∧ F2 (fun a b => decTh ρ a b = true) ts l
  | [], ts' => by
    simp only [decL, List.isEmpty_iff]
    constructor
    · rintro rfl; exact ⟨[], .refl _, .nil⟩
    · rintro ⟨l, hp, h⟩
      cases h
      exact List.nil_perm.1 hp
  | t :: r, ts' => by
    simp only [decL, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨b, r'⟩, hp, h1, h2⟩
      obtain ⟨l, hl, hf⟩ := (cd_decL_iff ρ r r').1 h2
      exact ⟨b :: l, (hl.cons b).trans (picks_perm hp).symm, .cons h1 hf⟩
    · rintro ⟨_, hp, hf⟩
      cases hf with
      | @cons _ b _ l h1 hf =>
        have hb : b ∈ ts' := hp.subset (List.mem_cons_self ..)
        obtain ⟨r', hr, hp'⟩ := cd_picks_complete hb
        exact ⟨(b, r'), hr, h1, (cd_decL_iff ρ r r').2 ⟨l, List.Perm.cons_inv (hp.trans hp'), hf⟩⟩

/-- **Two levels matched**: the same number of binders, a bijection of
them, and the threads paired one to one, each pair matched. -/
def LvRel (ρ : Nat → Nat) (N N' : Lv) : Prop :=
  N.1 = N'.1 ∧ ∃ σ, IsBij N.1 σ ∧
    ∃ l, l.Perm N'.2 ∧ F2 (fun a b => decTh (oplus ρ N.1 σ) a b = true) N.2 l

theorem cd_decLv_iff (ρ : Nat → Nat) (N N' : Lv) : decLv ρ N N' = true ↔ LvRel ρ N N' := by
  simp only [decLv, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, cd_decL_iff, LvRel]
  constructor
  · rintro ⟨hk, π, hπ, h⟩; exact ⟨hk, π, cd_permsK_bij hπ, h⟩
  · rintro ⟨hk, σ, hσ, h⟩
    obtain ⟨π, hπ, he⟩ := cd_permsK_complete hσ
    exact ⟨hk, π, hπ, by rw [cd_oplus_congr he]; exact h⟩

theorem cd_decTh_iff (ρ : Nat → Nat) (g : Nat) (xs : List V) (k : Nat) (ts : List Th) (k₂ : Nat)
    (ts₂ : List Th) (g' : Nat) (xs' : List V) (k' : Nat) (ts' : List Th) (k₂' : Nat)
    (ts₂' : List Th) :
    decTh ρ (.mk g xs k ts k₂ ts₂) (.mk g' xs' k' ts' k₂' ts₂') = true ↔
      g = g' ∧ xs.map (V.ren ρ) = xs' ∧ LvRel (liftN (bnd g) ρ) (k, ts) (k', ts') ∧
        LvRel ρ (k₂, ts₂) (k₂', ts₂') := by
  rw [← cd_decLv_iff, ← cd_decLv_iff]
  simp only [decTh, decLv, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-! ## Reflexive -/

theorem cd_oplus_id (k : Nat) : oplus (fun i => i) k (fun i => i) = fun i => i := by
  funext i; simp only [oplus]; split <;> omega

theorem cd_refl (t : Th) : decTh (fun i => i) t t = true := by
  induction t using Th.cd_ind with
  | h g xs k ts k₂ ts₂ ih ih₂ =>
    rw [cd_decTh_iff]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · conv => rhs; rw [← List.map_id xs]
      apply List.map_congr_left; intro x _; exact cd_vren_id x
    · refine ⟨rfl, _, cd_isBij_id k, ts, .refl _, cd_f2_refl fun a ha => ?_⟩
      rw [cd_liftN_id, cd_oplus_id]; exact ih a ha
    · refine ⟨rfl, _, cd_isBij_id k₂, ts₂, .refl _, cd_f2_refl fun a ha => ?_⟩
      rw [cd_oplus_id]; exact ih₂ a ha

theorem cd_lv_refl (N : Lv) : LvRel (fun i => i) N N :=
  ⟨rfl, _, cd_isBij_id _, N.2, .refl _, cd_f2_refl fun a _ => by rw [cd_oplus_id]; exact cd_refl a⟩

/-! ## Compatible with renamings -/

theorem cd_lv_compat {k k' : Nat} {ts ts' : List Th} {γ α β ρ : Nat → Nat}
    (ih : ∀ a ∈ ts, ∀ (b : Th) (γ α β ρ : Nat → Nat), decTh γ a b = true →
      (∀ i, a.uses i = true → β (γ i) = ρ (α i)) → decTh ρ (a.ren α) (b.ren β) = true)
    (h : LvRel γ (k, ts) (k', ts'))
    (hu : ∀ i, usesL (i + k) ts = true → β (γ i) = ρ (α i)) :
    LvRel ρ (k, ts.map (Th.ren (liftN k α))) (k', ts'.map (Th.ren (liftN k' β))) := by
  obtain ⟨hk, σ, hσ, l, hp, hf⟩ := h
  dsimp only at hk; subst hk
  refine ⟨rfl, σ, hσ, l.map (Th.ren (liftN k β)), hp.map _, cd_f2_map hf ?_⟩
  intro x hx y _ hxy
  refine ih x hx y _ _ _ _ hxy fun j hj => ?_
  unfold oplus liftN
  by_cases h1 : j < k
  · have := cd_isBij_lt hσ h1
    simp [h1, this]
  · have e := hu (j - k) ((cd_usesL_iff ..).2 ⟨x, hx, by
      have : j - k + k = j := by omega
      rw [this]; exact hj⟩)
    have h2 : ¬ (γ (j - k) + k < k) := by omega
    have h3 : ¬ (α (j - k) + k < k) := by omega
    simp only [h1, h2, h3, if_false, Nat.add_sub_cancel, e]

/-- **Compatible with renamings**: matched threads, renamed, match where
the renamings agree on the indices used. -/
theorem cd_compat (t : Th) : ∀ (t' : Th) (γ α β ρ : Nat → Nat), decTh γ t t' = true →
    (∀ i, t.uses i = true → β (γ i) = ρ (α i)) → decTh ρ (t.ren α) (t'.ren β) = true := by
  induction t using Th.cd_ind with
  | h g xs k ts k₂ ts₂ ih ih₂ =>
    intro t' γ α β ρ h hu
    cases t' with
    | mk g' xs' k' ts' k₂' ts₂' =>
      rw [cd_decTh_iff] at h
      obtain ⟨rfl, rfl, h1, h2⟩ := h
      rw [cd_ren_mk, cd_ren_mk, cd_decTh_iff]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simp only [List.map_map]
        apply List.map_congr_left; intro x hx
        cases x with
        | f n => rfl
        | b i =>
          simp only [Function.comp, V.ren]
          rw [hu i ((cd_uses_mk ..).2 (.inl hx))]
      · refine cd_lv_compat ih h1 fun u hu' => ?_
        unfold liftN
        by_cases hb : u < bnd g
        · simp [hb]
        · obtain ⟨a, ha, hau⟩ := (cd_usesL_iff ..).1 hu'
          have e := hu (u - bnd g) ((cd_uses_mk ..).2 (.inr (.inl ⟨a, ha, by
            have : u - bnd g + bnd g + k = u + k := by omega
            rw [this]; exact hau⟩)))
          have h2 : ¬ (γ (u - bnd g) + bnd g < bnd g) := by omega
          have h3 : ¬ (α (u - bnd g) + bnd g < bnd g) := by omega
          simp only [hb, h2, h3, if_false, Nat.add_sub_cancel, e]
      · refine cd_lv_compat ih₂ h2 fun u hu' => ?_
        obtain ⟨a, ha, hau⟩ := (cd_usesL_iff ..).1 hu'
        exact hu u ((cd_uses_mk ..).2 (.inr (.inr ⟨a, ha, hau⟩)))

/-- A thread renamed two ways matches itself where the renamings agree,
through `ρ`, on the indices used. -/
theorem cd_ren_match (t : Th) {α β ρ : Nat → Nat} (h : ∀ i, t.uses i = true → β i = ρ (α i)) :
    decTh ρ (t.ren α) (t.ren β) = true :=
  cd_compat t t (fun i => i) α β ρ (cd_refl t) h

/-! ## Symmetric -/

theorem cd_lv_symm {k k' : Nat} {ts ts' : List Th} {ρ ρ' : Nat → Nat}
    (ih : ∀ a ∈ ts, ∀ (b : Th) (ρ ρ' : Nat → Nat), (∀ i, ρ' (ρ i) = i) →
      decTh ρ a b = true → decTh ρ' b a = true)
    (hρ : ∀ i, ρ' (ρ i) = i) (h : LvRel ρ (k, ts) (k', ts')) : LvRel ρ' (k', ts') (k, ts) := by
  obtain ⟨hk, σ, hσ, l, hp, hf⟩ := h
  dsimp only at hk; subst hk
  obtain ⟨τ, hτ, hinv⟩ := cd_isBij_inv hσ
  have hc : ∀ i, oplus ρ' k τ (oplus ρ k σ i) = i := by
    intro i; unfold oplus
    by_cases h1 : i < k
    · simp [h1, (hinv i h1).1, (hinv i h1).2]
    · have h2 : ¬ (ρ (i - k) + k < k) := by omega
      simp only [h1, h2, if_false, Nat.add_sub_cancel, hρ]; omega
  obtain ⟨m, hm, hf'⟩ := cd_f2_perm hp (cd_f2_flip hf)
  exact ⟨rfl, τ, hτ, m, hm.symm,
    cd_f2_imp hf' fun x _ y hy hxy => ih y (hm.symm.subset hy) x _ _ hc hxy⟩

theorem cd_liftN_inv {b : Nat} {ρ ρ' : Nat → Nat} (hρ : ∀ i, ρ' (ρ i) = i) (i : Nat) :
    liftN b ρ' (liftN b ρ i) = i := by
  rw [cd_liftN_comp]; unfold liftN; split
  · rfl
  · simp only [hρ]; omega

/-- **Symmetric**, through a left inverse. -/
theorem cd_symm (t : Th) : ∀ (t' : Th) (ρ ρ' : Nat → Nat), (∀ i, ρ' (ρ i) = i) →
    decTh ρ t t' = true → decTh ρ' t' t = true := by
  induction t using Th.cd_ind with
  | h g xs k ts k₂ ts₂ ih ih₂ =>
    intro t' ρ ρ' hρ h
    cases t' with
    | mk g' xs' k' ts' k₂' ts₂' =>
      rw [cd_decTh_iff] at h
      obtain ⟨rfl, rfl, h1, h2⟩ := h
      rw [cd_decTh_iff]
      refine ⟨rfl, ?_, cd_lv_symm ih (cd_liftN_inv hρ) h1, cd_lv_symm ih₂ hρ h2⟩
      conv => rhs; rw [← List.map_id xs]
      rw [List.map_map]
      apply List.map_congr_left; intro x _
      simp only [Function.comp, cd_vren_vren, hρ, cd_vren_id, id]

/-! ## Transitive -/

theorem cd_lv_trans {k k' k'' : Nat} {ts ts' ts'' : List Th} {ρ ρ' : Nat → Nat}
    (ih : ∀ a ∈ ts, ∀ (b c : Th) (ρ ρ' : Nat → Nat), decTh ρ a b = true → decTh ρ' b c = true →
      decTh (fun i => ρ' (ρ i)) a c = true)
    (h : LvRel ρ (k, ts) (k', ts')) (h' : LvRel ρ' (k', ts') (k'', ts'')) :
    LvRel (fun i => ρ' (ρ i)) (k, ts) (k'', ts'') := by
  obtain ⟨hk, σ, hσ, l, hp, hf⟩ := h
  obtain ⟨hk', σ', hσ', l', hp', hf'⟩ := h'
  dsimp only at hk hk'; subst hk hk'
  have hc : (fun i => oplus ρ' k σ' (oplus ρ k σ i)) =
      oplus (fun i => ρ' (ρ i)) k (fun i => σ' (σ i)) := by
    funext i; unfold oplus
    by_cases h1 : i < k
    · simp [h1, cd_isBij_lt hσ h1]
    · have h2 : ¬ (ρ (i - k) + k < k) := by omega
      simp only [h1, h2, if_false, Nat.add_sub_cancel]
  obtain ⟨l₂, hl, hf₂⟩ := cd_f2_perm hp.symm hf'
  refine ⟨rfl, _, cd_isBij_comp hσ hσ', l₂, hl.symm.trans hp', cd_f2_comp hf hf₂ ?_⟩
  intro x hx y z hxy hyz
  have := ih x hx y z _ _ hxy hyz
  rwa [hc] at this

/-- **Transitive**, the renamings composed. -/
theorem cd_trans (t : Th) : ∀ (t' t'' : Th) (ρ ρ' : Nat → Nat), decTh ρ t t' = true →
    decTh ρ' t' t'' = true → decTh (fun i => ρ' (ρ i)) t t'' = true := by
  induction t using Th.cd_ind with
  | h g xs k ts k₂ ts₂ ih ih₂ =>
    intro t' t'' ρ ρ' h h'
    cases t' with
    | mk g' xs' k' ts' k₂' ts₂' =>
    cases t'' with
    | mk g'' xs'' k'' ts'' k₂'' ts₂'' =>
      rw [cd_decTh_iff] at h h'
      obtain ⟨rfl, rfl, h1, h2⟩ := h
      obtain ⟨rfl, rfl, h1', h2'⟩ := h'
      rw [cd_decTh_iff]
      refine ⟨rfl, ?_, ?_, cd_lv_trans ih₂ h2 h2'⟩
      · simp only [List.map_map]
        apply List.map_congr_left; intro x _
        simp only [Function.comp, cd_vren_vren]
      · have := cd_lv_trans ih h1 h1'
        have e : (fun i => liftN (bnd g) ρ' (liftN (bnd g) ρ i)) =
            liftN (bnd g) (fun i => ρ' (ρ i)) := funext fun i => cd_liftN_comp _ _ _ i
        rwa [e] at this

/-! ## The indices used -/

theorem cd_lv_uses {k k' : Nat} {ts ts' : List Th} {ρ : Nat → Nat}
    (ih : ∀ a ∈ ts, ∀ (b : Th) (ρ : Nat → Nat), decTh ρ a b = true →
      ∀ j, b.uses j = true ↔ ∃ i, a.uses i = true ∧ ρ i = j)
    (h : LvRel ρ (k, ts) (k', ts')) (j : Nat) :
    (∃ c ∈ ts', c.uses (j + k') = true) ↔ ∃ i, (∃ a ∈ ts, a.uses (i + k) = true) ∧ ρ i = j := by
  obtain ⟨hk, σ, hσ, l, hp, hf⟩ := h
  dsimp only at hk; subst hk
  constructor
  · rintro ⟨c, hc, hu⟩
    obtain ⟨a, ha, hac⟩ := cd_f2_mem_right hf c (hp.symm.subset hc)
    obtain ⟨I, hI, he⟩ := (ih a ha c _ hac (j + k)).1 hu
    unfold oplus at he
    by_cases h1 : I < k
    · have := cd_isBij_lt hσ h1
      simp only [h1, if_true] at he
      exfalso; omega
    · simp only [h1, if_false] at he
      refine ⟨I - k, ⟨a, ha, ?_⟩, by omega⟩
      have : I - k + k = I := by omega
      rw [this]; exact hI
  · rintro ⟨i, ⟨a, ha, hu⟩, rfl⟩
    obtain ⟨c, hc, hac⟩ := cd_f2_mem_left hf a ha
    refine ⟨c, hp.subset hc, (ih a ha c _ hac _).2 ⟨i + k, hu, ?_⟩⟩
    unfold oplus
    have : ¬ (i + k < k) := by omega
    simp only [this, if_false, Nat.add_sub_cancel]

/-- **Matching carries the indices used**: those of the second thread are
the images of those of the first. -/
theorem cd_uses_match (t : Th) : ∀ (t' : Th) (ρ : Nat → Nat), decTh ρ t t' = true →
    ∀ j, t'.uses j = true ↔ ∃ i, t.uses i = true ∧ ρ i = j := by
  induction t using Th.cd_ind with
  | h g xs k ts k₂ ts₂ ih ih₂ =>
    intro t' ρ h j
    cases t' with
    | mk g' xs' k' ts' k₂' ts₂' =>
      rw [cd_decTh_iff] at h
      obtain ⟨rfl, rfl, h1, h2⟩ := h
      have e1 := cd_lv_uses ih h1 (j + bnd g)
      have e2 := cd_lv_uses ih₂ h2 j
      rw [cd_uses_mk, cd_mem_map_vren, e2]
      have e1' : (∃ c ∈ ts', c.uses (j + bnd g + k') = true) ↔
          ∃ i, (∃ a ∈ ts, a.uses (i + bnd g + k) = true) ∧ ρ i = j := by
        rw [e1]
        constructor
        · rintro ⟨u, hu, he⟩
          unfold liftN at he
          by_cases hb : u < bnd g
          · simp only [hb, if_true] at he; exfalso; omega
          · simp only [hb, if_false] at he
            refine ⟨u - bnd g, ?_, by omega⟩
            have : u - bnd g + bnd g = u := by omega
            rw [this]; exact hu
        · rintro ⟨i, hu, rfl⟩
          refine ⟨i + bnd g, hu, ?_⟩
          unfold liftN
          have : ¬ (i + bnd g < bnd g) := by omega
          simp only [this, if_false, Nat.add_sub_cancel]
      rw [e1']
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact ⟨i, (cd_uses_mk ..).2 (.inl hi), rfl⟩
        · exact ⟨i, (cd_uses_mk ..).2 (.inr (.inl hi)), rfl⟩
        · exact ⟨i, (cd_uses_mk ..).2 (.inr (.inr hi)), rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases (cd_uses_mk ..).1 hi with hi | hi | hi
        · exact .inl ⟨i, hi, rfl⟩
        · exact .inr (.inl ⟨i, hi, rfl⟩)
        · exact .inr (.inr ⟨i, hi, rfl⟩)

/-! ## Levels -/

theorem cd_lv_symm' {N N' : Lv} (h : LvRel (fun i => i) N N') : LvRel (fun i => i) N' N :=
  cd_lv_symm (fun a _ b ρ ρ' hρ h => cd_symm a b ρ ρ' hρ h) (fun _ => rfl) h

theorem cd_lv_trans' {N N' N'' : Lv} (h : LvRel (fun i => i) N N') (h' : LvRel (fun i => i) N' N'') :
    LvRel (fun i => i) N N'' :=
  cd_lv_trans (fun a _ b c ρ ρ' h h' => cd_trans a b c ρ ρ' h h') h h'

/-- Levels renamed two ways match where the renamings agree on the
indices used. -/
theorem cd_lv_ren {N : Lv} {α β ρ : Nat → Nat} (h : ∀ i, usesL (i + N.1) N.2 = true → β i = ρ (α i)) :
    LvRel ρ (N.ren α) (N.ren β) := by
  have := cd_lv_compat (k := N.1) (k' := N.1) (ts := N.2) (ts' := N.2) (γ := fun i => i)
    (α := α) (β := β) (ρ := ρ) (fun a _ b γ α β ρ h h' => cd_compat a b γ α β ρ h h')
    (cd_lv_refl N) h
  simpa [Lv.ren, cd_renL_eq] using this

end PiDILL.CD

#axioms_within_file [propext, Quot.sound]
