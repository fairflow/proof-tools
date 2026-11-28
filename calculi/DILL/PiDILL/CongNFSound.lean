/-
The sound half at the nameless level (G8c, brief 2-3): a process is
congruent to its normal form, and matched normal forms are congruent,

    decT D D' = true → TC D D'.

The binders of a level may be permuted (`cd_tc_perm`: a bijection is a
binder moved to its place, by (Sνν), after a bijection of the others),
its threads reordered (S∣C, S∣A), and an unused binder dropped
((νx)P ≡ P, from S0, Sν0 and Sν∣).  Theory file: it ends with its bound
on axioms.
-/
import PiDILL.CongNFNorm

namespace PiDILL.CD

/-! ## Renaming nameless processes -/

theorem cd_T_ren_ext {f g : Nat → Nat} (h : ∀ i, f i = g i) (D : T) : D.ren f = D.ren g := by
  have : f = g := funext h
  rw [this]

theorem cd_lift_comp (f g : Nat → Nat) (i : Nat) : lift g (lift f i) = lift (fun i => g (f i)) i := by
  cases i <;> rfl

theorem cd_lift_id : lift (fun i => i) = fun i => i := by
  funext i; cases i <;> rfl

theorem cd_T_ren_ren (D : T) : ∀ f g : Nat → Nat, (D.ren f).ren g = D.ren (fun i => g (f i)) := by
  induction D with
  | nil => intro f g; rfl
  | par A B ihA ihB => intro f g; simp only [T.ren, ihA, ihB]
  | nu A ih => intro f g; simp only [T.ren, ih]; congr 1; exact cd_T_ren_ext (cd_lift_comp f g) A
  | out x y A ih => intro f g; simp only [T.ren, ih, cd_vren_vren]
  | inp x A ih =>
    intro f g; simp only [T.ren, ih, cd_vren_vren]; congr 1; exact cd_T_ren_ext (cd_lift_comp f g) A
  | rep x A ih =>
    intro f g; simp only [T.ren, ih, cd_vren_vren]; congr 1; exact cd_T_ren_ext (cd_lift_comp f g) A
  | inl x A ih => intro f g; simp only [T.ren, ih, cd_vren_vren]
  | inr x A ih => intro f g; simp only [T.ren, ih, cd_vren_vren]
  | case x A B ihA ihB => intro f g; simp only [T.ren, ihA, ihB, cd_vren_vren]

theorem cd_T_ren_id (D : T) : D.ren (fun i => i) = D := by
  induction D with
  | nil => rfl
  | par A B ihA ihB => simp only [T.ren, ihA, ihB]
  | nu A ih => simp only [T.ren, cd_lift_id, ih]
  | out x y A ih => simp only [T.ren, ih, cd_vren_id]
  | inp x A ih => simp only [T.ren, cd_lift_id, ih, cd_vren_id]
  | rep x A ih => simp only [T.ren, cd_lift_id, ih, cd_vren_id]
  | inl x A ih => simp only [T.ren, ih, cd_vren_id]
  | inr x A ih => simp only [T.ren, ih, cd_vren_id]
  | case x A B ihA ihB => simp only [T.ren, ihA, ihB, cd_vren_id]

theorem cd_nus_ren (k : Nat) : ∀ (A : T) (ρ : Nat → Nat), (nus k A).ren ρ = nus k (A.ren (liftN k ρ)) := by
  induction k with
  | zero => intro A ρ; simp [nus, cd_liftN_zero]
  | succ k ih =>
    intro A ρ
    simp only [nus, T.ren, ih, cd_lift_eq, cd_liftN_liftN]
    rw [Nat.add_comm 1 k]

theorem cd_parT_ren (l : List T) (ρ : Nat → Nat) : (parT l).ren ρ = parT (l.map (T.ren ρ)) := by
  induction l with
  | nil => rfl
  | cons A l ih => simp [parT, T.ren, ih]

theorem cd_nus_add (a : Nat) : ∀ (b : Nat) (A : T), nus (a + b) A = nus b (nus a A) := by
  intro b; induction b with
  | zero => intro A; rfl
  | succ b ih => intro A; rw [← Nat.add_assoc]; simp only [nus, ih]

theorem cd_nus_comm (a b : Nat) (A : T) : nus a (nus b A) = nus b (nus a A) := by
  rw [← cd_nus_add, ← cd_nus_add, Nat.add_comm]

theorem cd_mkT_ren (g : Nat) (xs : List V) (A B : T) (ρ : Nat → Nat) :
    (mkT g xs A B).ren ρ = mkT g (xs.map (V.ren ρ)) (A.ren (liftN (bnd g) ρ)) (B.ren ρ) := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩ <;>
    (rcases g with _ | _ | _ | _ | _ | _ | g) <;> simp [mkT, T.ren, bnd, cd_liftN_zero, cd_lift_eq]

theorem cd_emb_mk (g : Nat) (xs : List V) (k : Nat) (ts : List Th) (k₂ : Nat) (ts₂ : List Th) :
    (Th.mk g xs k ts k₂ ts₂).emb =
      mkT g xs (nus k (parT (ts.map Th.emb))) (nus k₂ (parT (ts₂.map Th.emb))) := by
  simp [Th.emb, cd_embL_eq]

theorem cd_emb_ren (t : Th) : ∀ ρ : Nat → Nat, (t.ren ρ).emb = t.emb.ren ρ := by
  induction t using Th.cd_ind with
  | h g xs k ts k₂ ts₂ ih ih₂ =>
    intro ρ
    rw [cd_ren_mk, cd_emb_mk, cd_emb_mk, cd_mkT_ren, cd_nus_ren, cd_nus_ren, cd_parT_ren,
      cd_parT_ren, List.map_map, List.map_map, List.map_map, List.map_map]
    congr 3
    · apply List.map_congr_left; intro a ha; exact ih a ha _
    · apply List.map_congr_left; intro a ha; exact ih₂ a ha _

theorem cd_parT_renL (l : List Th) (ρ : Nat → Nat) :
    (parT (l.map Th.emb)).ren ρ = parT ((renL ρ l).map Th.emb) := by
  rw [cd_parT_ren, cd_renL_eq, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left; intro a _; exact (cd_emb_ren a ρ).symm

/-! ## Congruences of `TC` -/

theorem cd_tc_nus (k : Nat) {A B : T} (h : TC A B) : TC (nus k A) (nus k B) := by
  induction k with
  | zero => exact h
  | succ k ih => exact .nu ih

theorem cd_tc_parT_append (l l' : List T) : TC (.par (parT l) (parT l')) (parT (l ++ l')) := by
  induction l with
  | nil => exact .trans (.par_comm _ _) (.par_nil _)
  | cons A l ih => exact .trans (.symm (.par_assoc _ _ _)) (.par (.refl _) ih)

theorem cd_tc_parT_perm {l l' : List T} (h : l.Perm l') : TC (parT l) (parT l') := by
  induction h with
  | nil => exact .refl _
  | cons A _ ih => exact .par (.refl _) ih
  | swap A B l =>
    exact .trans (.par_assoc _ _ _) (.trans (.par (.par_comm _ _) (.refl _)) (.symm (.par_assoc _ _ _)))
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem cd_tc_parT_f2 {l l' : List T} (h : F2 TC l l') : TC (parT l) (parT l') := by
  induction h with
  | nil => exact .refl _
  | cons h _ ih => exact .par h ih

theorem cd_tc_mkT (g : Nat) (xs : List V) {A A' B B' : T} (hA : TC A A') (hB : TC B B') :
    TC (mkT g xs A B) (mkT g xs A' B') := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩ <;>
    (rcases g with _ | _ | _ | _ | _ | _ | g) <;> simp only [mkT]
  all_goals first
    | exact .refl _
    | exact .out _ _ hA
    | exact .inp _ hA
    | exact .rep _ hA
    | exact .inl _ hA
    | exact .inr _ hA
    | exact .case _ hA hB

/-! ## Restrictions in and out of a parallel composition -/

theorem cd_pull_left (k : Nat) : ∀ (X Z : T), TC (.par (nus k X) Z) (nus k (.par X (Z.ren (· + k)))) := by
  induction k with
  | zero => intro X Z; simp only [nus]; rw [cd_T_ren_ext (f := (· + 0)) (g := fun i => i) (fun i => rfl), cd_T_ren_id]
            exact .refl _
  | succ k ih =>
    intro X Z
    refine .trans (.par_comm _ _) (.trans (.nu_par _ _) (.nu (.trans (.par_comm _ _) ?_)))
    have := ih X (Z.ren Nat.succ)
    rwa [cd_T_ren_ren, cd_T_ren_ext (f := fun i => i.succ + k) (g := (· + (k + 1))) (fun i => by omega)] at this

theorem cd_pull_right (k : Nat) : ∀ (Z Y : T), TC (.par Z (nus k Y)) (nus k (.par (Z.ren (· + k)) Y)) := by
  induction k with
  | zero => intro Z Y; simp only [nus]; rw [cd_T_ren_ext (f := (· + 0)) (g := fun i => i) (fun i => rfl), cd_T_ren_id]
            exact .refl _
  | succ k ih =>
    intro Z Y
    refine .trans (.nu_par _ _) (.nu ?_)
    have := ih (Z.ren Nat.succ) Y
    rwa [cd_T_ren_ren, cd_T_ren_ext (f := fun i => i.succ + k) (g := (· + (k + 1))) (fun i => by omega)] at this

/-- `(νx)P ≡ P` where `x` is not used: `P ≡ P ∣ 0 ≡ P ∣ (νx)0 ≡ (νx)(P ∣ 0) ≡ (νx)P`. -/
theorem cd_tc_garbage (W : T) : TC (.nu (W.ren Nat.succ)) W :=
  .symm (.trans (.symm (.par_nil W)) (.trans (.par (.refl _) (.symm .nu_nil))
    (.trans (.nu_par _ _) (.nu (.par_nil _)))))

/-! ## Permuting the binders of a level -/

/-- The outermost of `k + 1` binders moved to place `m`. -/
def cyc (k m i : Nat) : Nat := if i < k then skip m i else if i = k then m else i

theorem cd_tc_cyc (k : Nat) : ∀ m, m ≤ k → ∀ Y : T, TC (nus (k + 1) Y) (nus (k + 1) (Y.ren (cyc k m))) := by
  induction k with
  | zero =>
    intro m hm Y
    rw [cd_T_ren_ext (g := fun i => i) (fun i => by simp only [cyc, skip]; (repeat' split) <;> omega),
      cd_T_ren_id]
    exact .refl _
  | succ k ih =>
    intro m hm Y
    by_cases hmk : m = k + 1
    · subst hmk
      rw [cd_T_ren_ext (g := fun i => i) (fun i => by simp only [cyc, skip]; (repeat' split) <;> omega),
        cd_T_ren_id]
      exact .refl _
    · have hm' : m ≤ k := by omega
      show TC (.nu (.nu (nus k Y))) (.nu (.nu (nus k (Y.ren (cyc (k + 1) m)))))
      refine .trans (.nu_nu _) ?_
      rw [cd_nus_ren]
      have := ih m hm' (Y.ren (liftN k sw))
      refine .nu (this.trans ?_)
      rw [cd_T_ren_ren]
      show TC (nus (k + 1) _) (nus (k + 1) _)
      rw [cd_T_ren_ext (g := cyc (k + 1) m) (fun i => by
        simp only [cd_liftN_sw, cyc, skip]; (repeat' split) <;> omega)]
      exact .refl _

theorem cd_isBij_dec {k : Nat} {σ : Nat → Nat} (h : IsBij (k + 1) σ) :
    σ k < k + 1 ∧ IsBij k (fun i => unskip (σ k) (σ i)) ∧ ∀ i < k, σ i ≠ σ k := by
  obtain ⟨τ, h⟩ := h
  have hm : σ k < k + 1 := (h k (Nat.lt_succ_self k)).1
  have hne : ∀ i < k, σ i ≠ σ k := by
    intro i hi e
    have h1 := (h i (Nat.lt_succ_of_lt hi)).2.2.1
    rw [e, (h k (Nat.lt_succ_self k)).2.2.1] at h1
    omega
  refine ⟨hm, ⟨fun j => τ (skip (σ k) j), fun i hi => ?_⟩, hne⟩
  have a := h i (Nat.lt_succ_of_lt hi)
  have hn := hne i hi
  have hsk : skip (σ k) i < k + 1 := by simp only [skip]; split <;> omega
  have hsm : skip (σ k) i ≠ σ k := by simp only [skip]; split <;> omega
  have b := h (skip (σ k) i) hsk
  have hτk : τ (skip (σ k) i) ≠ k := by
    intro e; rw [e] at b; exact hsm b.2.2.2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · show unskip (σ k) (σ i) < k
    simp only [unskip]; split <;> omega
  · show τ (skip (σ k) i) < k
    omega
  · show τ (skip (σ k) (unskip (σ k) (σ i))) = i
    have : skip (σ k) (unskip (σ k) (σ i)) = σ i := by simp only [skip, unskip]; (repeat' split) <;> omega
    rw [this, a.2.2.1]
  · show unskip (σ k) (σ (τ (skip (σ k) i))) = i
    rw [b.2.2.2]; simp only [skip, unskip]; (repeat' split) <;> omega

/-- **The binders of a level permuted**: `ν^k Y ≡ ν^k (Y with σ on its
binders)`, for a bijection `σ` of `0, …, k-1`. -/
theorem cd_tc_perm (k : Nat) : ∀ σ : Nat → Nat, IsBij k σ → ∀ Y : T,
    TC (nus k Y) (nus k (Y.ren (oplus (fun i => i) k σ))) := by
  induction k with
  | zero =>
    intro σ _ Y
    rw [cd_T_ren_ext (g := fun i => i) (fun i => by simp [oplus]), cd_T_ren_id]
    exact .refl _
  | succ k ih =>
    intro σ hσ Y
    obtain ⟨hm, hb, hne⟩ := cd_isBij_dec hσ
    have h1 : TC (nus (k + 1) Y) (nus (k + 1) (Y.ren (oplus (fun i => i) k fun i => unskip (σ k) (σ i)))) :=
      .nu (ih _ hb Y)
    refine h1.trans ((cd_tc_cyc k (σ k) (by omega) _).trans ?_)
    rw [cd_T_ren_ren]
    rw [cd_T_ren_ext (g := oplus (fun i => i) (k + 1) σ) (fun i => by
      by_cases hik : i < k
      · have := cd_isBij_lt hb hik
        have hn := hne i hik
        simp only [oplus, cyc, hik, if_true, this]
        simp only [skip, unskip]; (repeat' split) <;> omega
      · by_cases hik' : i = k
        · subst hik'; simp [oplus, cyc]
        · have a : ¬ i < k + 1 := by omega
          simp only [oplus, cyc, hik, if_false, a]
          (repeat' split) <;> omega)]
    exact .refl _

/-! ## A process is congruent to its normal form -/

theorem cd_tc_merge (N M : Lv) : TC (.par N.emb M.emb) (merge N M).emb := by
  obtain ⟨kN, tsN⟩ := N; obtain ⟨kM, tsM⟩ := M
  simp only [Lv.emb, merge, cd_embL_eq]
  refine (cd_pull_left kN _ _).trans ?_
  rw [cd_nus_ren]
  refine (cd_tc_nus kN (cd_pull_right kM _ _)).trans ?_
  rw [cd_nus_comm, ← cd_nus_add]
  refine cd_tc_nus _ ?_
  rw [cd_parT_renL, cd_parT_renL, List.map_append]
  exact cd_tc_parT_append _ _

theorem cd_tc_bind (N : Lv) : TC (.nu N.emb) (bind N).emb := by
  obtain ⟨k, ts⟩ := N
  simp only [bind, Lv.emb, cd_embL_eq]
  cases hu : usesL k ts
  · simp only [Bool.false_eq_true, if_false]
    show TC (nus (k + 1) _) _
    refine (cd_tc_cyc k 0 (Nat.zero_le _) _).trans ?_
    rw [cd_parT_renL, Nat.add_comm, cd_nus_add]
    refine cd_tc_nus k ?_
    show TC (.nu _) _
    rw [cd_renL_congr (g := fun i => (unsh k i).succ) (fun i hi => by
      have : i ≠ k := by intro e; subst e; rw [hu] at hi; cases hi
      simp only [cyc, skip, unsh]; (repeat' split) <;> omega)]
    rw [← cd_renL_renL, ← cd_parT_renL]
    exact cd_tc_garbage _
  · simp only [if_true]
    exact .refl _

theorem cd_tc_pre (g : Nat) (xs : List V) (N M : Lv) :
    TC (mkT g xs N.emb M.emb) (pre g xs N M).emb := by
  simp only [pre, Lv.emb, nus, cd_embL_eq, List.map_cons, List.map_nil, parT, cd_emb_mk]
  exact .symm (.par_nil _)

/-- **A nameless process is congruent to its normal form.** -/
theorem cd_tc_emb_nf (D : T) : TC D (nf D).emb := by
  induction D with
  | nil => exact .refl _
  | par A B ihA ihB => exact (TC.par ihA ihB).trans (cd_tc_merge _ _)
  | nu A ih => exact (TC.nu ih).trans (cd_tc_bind _)
  | out x y A ih => exact (TC.out x y ih).trans (cd_tc_pre 0 [x, y] (nf A) (0, []))
  | inp x A ih => exact (TC.inp x ih).trans (cd_tc_pre 1 [x] (nf A) (0, []))
  | rep x A ih => exact (TC.rep x ih).trans (cd_tc_pre 2 [x] (nf A) (0, []))
  | inl x A ih => exact (TC.inl x ih).trans (cd_tc_pre 3 [x] (nf A) (0, []))
  | inr x A ih => exact (TC.inr x ih).trans (cd_tc_pre 4 [x] (nf A) (0, []))
  | case x A B ihA ihB => exact (TC.case x ihA ihB).trans (cd_tc_pre 5 [x] (nf A) (nf B))

/-! ## Matched normal forms are congruent -/

theorem cd_sound_lv {k k' : Nat} {ts ts' : List Th} {ρ : Nat → Nat}
    (ih : ∀ a ∈ ts, ∀ (b : Th) (ρ : Nat → Nat), decTh ρ a b = true → TC (a.emb.ren ρ) b.emb)
    (h : LvRel ρ (k, ts) (k', ts')) :
    TC ((nus k (parT (ts.map Th.emb))).ren ρ) (nus k' (parT (ts'.map Th.emb))) := by
  obtain ⟨hk, σ, hσ, l, hp, hf⟩ := h
  dsimp only at hk hf hp; subst hk
  rw [cd_nus_ren]
  refine (cd_tc_perm k σ hσ _).trans (cd_tc_nus k ?_)
  rw [cd_T_ren_ren, cd_T_ren_ext (g := oplus ρ k σ) (fun i => by
    by_cases hi : i < k
    · have := cd_isBij_lt hσ hi
      simp only [liftN, oplus, hi, if_true]
    · have : ¬ (ρ (i - k) + k < k) := by omega
      simp only [liftN, oplus, hi, if_false, this, Nat.add_sub_cancel])]
  rw [cd_parT_ren, List.map_map]
  refine (cd_tc_parT_f2 (l' := l.map Th.emb) ?_).trans (cd_tc_parT_perm (hp.map _))
  have := cd_f2_map (f := fun a => (Th.emb a).ren (oplus ρ k σ)) (g := Th.emb) (S := TC) hf
    fun x hx y _ hxy => ih x hx y _ hxy
  simp only [Function.comp_def]; exact this

theorem cd_sound_th (t : Th) : ∀ (t' : Th) (ρ : Nat → Nat), decTh ρ t t' = true →
    TC (t.emb.ren ρ) t'.emb := by
  induction t using Th.cd_ind with
  | h g xs k ts k₂ ts₂ ih ih₂ =>
    intro t' ρ h
    cases t' with
    | mk g' xs' k' ts' k₂' ts₂' =>
      rw [cd_decTh_iff] at h
      obtain ⟨rfl, rfl, h1, h2⟩ := h
      rw [cd_emb_mk, cd_emb_mk, cd_mkT_ren]
      exact cd_tc_mkT _ _ (cd_sound_lv ih h1) (cd_sound_lv ih₂ h2)

/-- **The decision is sound.** -/
theorem cd_decT_sound {D D' : T} (h : decT D D' = true) : TC D D' := by
  have hl := (cd_decLv_iff _ _ _).1 h
  have e := cd_sound_lv (k := (nf D).1) (ts := (nf D).2) (k' := (nf D').1) (ts' := (nf D').2)
    (fun a _ b ρ h => cd_sound_th a b ρ h) hl
  rw [cd_T_ren_id] at e
  have a := cd_tc_emb_nf D
  have b := cd_tc_emb_nf D'
  simp only [Lv.emb, cd_embL_eq] at a b
  exact a.trans (e.trans b.symm)

/-- **Part T of G8c**: the decision on nameless processes is correct. -/
theorem cd_decT_iff (D D' : T) : decT D D' = true ↔ TC D D' :=
  ⟨cd_decT_sound, cd_decT_complete⟩

end PiDILL.CD

#axioms_within_file [propext, Quot.sound]
