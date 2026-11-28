/-
G3, subject reduction (CPT Thm 4.4; its proof Thm A.1): a typed process
that reduces reduces to a process of the same typing.  By Prop. 2.5 a
reduction is a `τ`-transition followed by `≡` (`red_trans`), and a
`τ`-transition of a typed process keeps its typing (`sr_trans_of`), by
induction on the typing: the cases of a cut are those of Thm A.1, the
principal ones through the lemmas of `PiDILL/Principal.lean`.  Brief 2-2.
Theory file: it ends with its bound on axioms.
-/
import PiDILL.Principal

namespace PiDILL

open DILL Proc

theorem nd_re {Γ Ξ : List Hyp} {P P' : Proc} {z : Name} {C C' : Form}
    (w : (PJ.mk Γ Ξ P z C).names.Nodup) : (PJ.mk Γ Ξ P' z C').names.Nodup := w

theorem nm_re {Γ Ξ : List Hyp} {P P' : Proc} {z y : Name} {C C' : Form}
    (w : y ∉ (PJ.mk Γ Ξ P z C).names) : y ∉ (PJ.mk Γ Ξ P' z C').names := w

/-- In a cut, a name both sides act on, and not unrestricted, is the cut
name. -/
theorem cut_subject {Γ Ξ Δ₁ Δ₂ : List Hyp} {P P₁ P₂ : Proc} {x₀ z a : Name} {A₀ C : Form}
    (h : Ξ.Perm (Δ₁ ++ Δ₂)) (w : (PJ.mk Γ Ξ P z C).names.Nodup)
    (h1 : a ∈ (PJ.mk Γ Δ₁ P₁ x₀ A₀).names) (h2 : a ∈ (PJ.mk Γ ((x₀, A₀) :: Δ₂) P₂ z C).names)
    (hΓ : ∀ A, (a, A) ∉ Γ) : a = x₀ := by
  simp only [PJ.names, List.mem_append, List.mem_map, List.map_cons,
    List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with (⟨p, hp, e⟩ | ⟨p, hp, e⟩) | e
  · exact absurd (e ▸ hp) (hΓ p.2)
  · subst e
    have hpΞ : p ∈ Ξ := h.symm.subset (List.mem_append_left _ hp)
    rcases h2 with (⟨q, hq, e'⟩ | (e' | ⟨q, hq, e'⟩)) | e'
    · exact absurd (e' ▸ hq) (hΓ q.2)
    · exact e'
    · exfalso
      have hn := w
      simp only [PJ.names, List.nodup_append] at hn
      have hl := (h.map (·.1)).nodup_iff.1 hn.1.2.1
      rw [List.map_append, List.nodup_append] at hl
      exact hl.2.2 _ (List.mem_map.2 ⟨p, hp, rfl⟩) _ (List.mem_map.2 ⟨q, hq, e'⟩) rfl
    · exact absurd e' (lin_ne_chan (a := p.1) (A := p.2) w hpΞ)
  · exact e

theorem not_unr_of_label {j : PJ} (t : Typ j) {α : Label} {R : Proc} {a : Name}
    (tr : Trans j.proc α R) (hs : α.subj = some a) (hb : ∀ b, α ≠ .bout a b) :
    ∀ A, (a, A) ∉ j.unr := fun A hA => by
  obtain ⟨b, e⟩ := (t.label tr).2 a A hs hA
  exact hb b e

/-- **A `τ`-transition of a typed process keeps the typing**, given the three
continuation lemmas. -/
theorem sr_trans_of (hPB : ProvBoutStmt) (hPIB : ProvBangStmt) (hCB : CliBoutStmt) :
    ∀ {j : PJ} (t : Typ j) {R : Proc}, Trans j.proc .tau R →
      Nonempty (Typ ⟨j.unr, j.lin, R, j.chan, j.goal⟩) := by
  intro j t
  induction t with
  | oneL x Δ h w d ih => intro R t'; obtain ⟨d'⟩ := ih t'; exact ⟨.oneL x Δ h w d'⟩
  | oneR w => intro R t'; exact t'.nil_inv.elim
  | tensorL x y A B Δ h w d _ => intro R t'; obtain ⟨v, e, -⟩ := t'.inp_inv; cases e
  | tensorR Δ Δ' h w fr d₁ d₂ _ _ =>
    intro R t'; obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
  | lolliL x y A B Δ Δ' h w fr d₁ d₂ _ _ =>
    intro R t'; obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
  | lolliR w d _ => intro R t'; obtain ⟨v, e, -⟩ := t'.inp_inv; cases e
  | @cut Γ Ξ P₁ P₂ z C x₀ A₀ Δ₁ Δ₂ h w fr d₁ d₂ ih₁ ih₂ =>
    intro R t'
    rcases t'.nu_inv2 (by simp [Label.names]) with ⟨R₀, t₂, hR⟩ | ⟨_, _, _, e, -⟩
    · obtain ⟨y', hy'⟩ := fresh_spec (x₀ :: P₁.fn ++ P₂.fn ++
        (PJ.mk Γ Ξ (.nu x₀ (P₁ ∣ P₂)) z C).names)
      have hy'n : y' ∉ (PJ.mk Γ Ξ (.nu x₀ (P₁ ∣ P₂)) z C).names := fun h => hy' _ (by simp [h]) rfl
      have hy'x : y' ≠ x₀ := hy' x₀ (by simp)
      have hy'1 : y' ∉ P₁.fn := fun h => hy' _ (by simp [h]) rfl
      have hy'2 : y' ∉ P₂.fn := fun h => hy' _ (by simp [h]) rfl
      have hΔ₁ : ∀ p ∈ Δ₁, p ∈ Ξ := fun p hm => h.symm.subset (List.mem_append_left _ hm)
      have hΔ₂ : ∀ p ∈ Δ₂, p ∈ Ξ := fun p hm => h.symm.subset (List.mem_append_right _ hm)
      have hn₁ : y' ∉ (PJ.mk Γ Δ₁ P₁ x₀ A₀).names := not_mem_sub hy'n hΔ₁ (Ne.symm hy'x)
      have hn₂ : y' ∉ (PJ.mk Γ ((x₀, A₀) :: Δ₂) P₂ z C).names :=
        not_mem_sub1 hy'n hΔ₂ (ne_names hy'n).2.2 (Ne.symm hy'x)
      rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, hQ, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
        ⟨β, γ, P₁', P₂', -, t₃, t₄, s, rfl⟩ | ⟨a, y, P₁', P₂', -, t₃, t₄, hy, rfl⟩ |
        ⟨a, y, P₁', P₂', -, t₃, t₄, hy, rfl⟩
      · obtain ⟨d₁'⟩ := ih₁ t₃
        exact ⟨.equiv (.symm (.trans (.alpha hR) (.nu x₀ (.par (.refl _) (.alpha hQ.symm)))))
          (.cut x₀ A₀ Δ₁ Δ₂ h (nd_re w) (nm_re fr) d₁' d₂)⟩
      · obtain ⟨d₂'⟩ := ih₂ t₃
        exact ⟨.equiv (.symm (.trans (.alpha hR) (.nu x₀ (.par (.alpha hP.symm) (.refl _)))))
          (.cut x₀ A₀ Δ₁ Δ₂ h (nd_re w) (nm_re fr) d₁ d₂')⟩
      · cases s with
        | out_inp a b => exact absurd rfl ((d₁.label t₃).1 a b)
        | inp_out a b => exact absurd rfl ((d₂.label t₄).1 a b)
        | sel_bra a l =>
          have ha := cut_subject h w (d₁.fn_names (t₃.subj_fn rfl)) (d₂.fn_names (t₄.subj_fn rfl))
            (not_unr_of_label d₁ t₃ rfl (fun b e => by cases e))
          subst ha
          obtain ⟨A, B, rfl, ⟨d₂'⟩⟩ := cli_bra d₂ (List.Perm.refl _) t₄
          obtain ⟨d₁'⟩ := prov_sel d₁ rfl t₃
          exact ⟨.equiv (SCong.alpha hR).symm (.cut a (cond l A B) Δ₁ Δ₂ h (nd_re w) (nm_re fr) d₁' d₂')⟩
        | bra_sel a l =>
          have ha := cut_subject h w (d₁.fn_names (t₃.subj_fn rfl)) (d₂.fn_names (t₄.subj_fn rfl))
            (not_unr_of_label d₁ t₃ rfl (fun b e => by cases e))
          subst ha
          obtain ⟨A, B, rfl, ⟨d₂'⟩⟩ := cli_sel d₂ (List.Perm.refl _) t₄
          obtain ⟨d₁'⟩ := prov_bra d₁ rfl t₃
          exact ⟨.equiv (SCong.alpha hR).symm (.cut a (cond l A B) Δ₁ Δ₂ h (nd_re w) (nm_re fr) d₁' d₂')⟩
      · obtain ⟨t₃', t₄', hA⟩ := close_freshL t₃ t₄ hy hy'1 hy'2
        have ha := cut_subject h w (d₁.fn_names (t₃.subj_fn rfl)) (d₂.fn_names (t₄.subj_fn rfl))
          (not_unr_of_label d₂ t₄ rfl (fun b e => by cases e))
        subst ha
        obtain ⟨A, B, rfl, ⟨d₂'⟩⟩ := cli_inp d₂ (List.Perm.refl _) t₄' hn₂
        obtain ⟨d⟩ := hPB d₁ rfl t₃' hn₁ Δ₂ _ z C Ξ h (nd_re w) (nm_re fr) (nm_re hy'n) ⟨d₂'⟩
        exact ⟨.equiv (.symm (.trans (.alpha hR) (.alpha (.nu a hA)))) d⟩
      · obtain ⟨t₃', t₄', hA⟩ := close_freshR t₃ t₄ hy hy'1 hy'2
        have ha := cut_subject h w (d₁.fn_names (t₃.subj_fn rfl)) (d₂.fn_names (t₄.subj_fn rfl))
          (not_unr_of_label d₁ t₃ rfl (fun b e => by cases e))
        subst ha
        rcases hCB d₂ (List.Perm.refl _) t₄' hn₂ with ⟨A, B, rfl, k⟩ | ⟨A, rfl, ⟨d₂'⟩⟩
        · obtain ⟨d₁'⟩ := prov_inp_lolli d₁ rfl t₃' hn₁
          obtain ⟨d⟩ := k Δ₁ _ Ξ h (nd_re w) (nm_re fr) (nm_re hy'n) ⟨d₁'⟩
          exact ⟨.equiv (.symm (.trans (.alpha hR) (.alpha (.nu a hA)))) d⟩
        · obtain ⟨d⟩ := hPIB d₁ rfl t₃' hn₁ Δ₂ _ z C Ξ h (nd_re w) (nm_re fr) (nm_re hy'n) ⟨d₂'⟩
          exact ⟨.equiv (.symm (.trans (.alpha hR) (.alpha (.nu a hA)))) d⟩
    · cases e
  | @cutU Γ Ξ P₁ P₂ z C u₀ y₀ A₀ w fr d₁ d₂ _ ih₂ =>
    intro R t'
    rcases t'.nu_inv2 (by simp [Label.names]) with ⟨R₀, t₂, hR⟩ | ⟨_, _, _, e, -⟩
    · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, -, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
        ⟨β, γ, P₁', P₂', -, t₃, t₄, s, rfl⟩ | ⟨a, y, P₁', P₂', -, t₃, t₄, hy, rfl⟩ |
        ⟨a, y, P₁', P₂', -, t₃, t₄, hy, rfl⟩
      · obtain ⟨_, e, -⟩ := t₃.rep_inv; cases e
      · obtain ⟨d₂'⟩ := ih₂ t₃
        exact ⟨.equiv (.symm (.trans (.alpha hR) (.nu u₀ (.par (.alpha hP.symm) (.refl _)))))
          (.cutU u₀ y₀ A₀ (nd_re w) (nm_re fr) d₁ d₂')⟩
      · obtain ⟨_, e, -⟩ := t₃.rep_inv
        subst e
        cases s
        exact absurd rfl ((d₂.label t₄).1 _ _)
      · obtain ⟨_, e, -⟩ := t₃.rep_inv; cases e
      · obtain ⟨y'', e, -⟩ := t₃.rep_inv
        cases e
        obtain ⟨y', hy'⟩ := fresh_spec (u₀ :: y₀ :: P₁.fn ++ P₂.fn ++
          (PJ.mk Γ Ξ (.nu u₀ (.rep u₀ y₀ P₁ ∣ P₂)) z C).names)
        have hy'n : y' ∉ (PJ.mk Γ Ξ (.nu u₀ (.rep u₀ y₀ P₁ ∣ P₂)) z C).names :=
          fun h => hy' _ (by simp [h]) rfl
        have hy'a : y' ≠ u₀ := hy' u₀ (by simp)
        have hy'2 : y' ∉ P₂.fn := fun h => hy' _ (by simp [h]) rfl
        have hy'1 : y' ∉ (Proc.rep u₀ y₀ P₁).fn := by
          rw [mem_fn_rep]; rintro (e | hm)
          · exact hy'a e
          · exact hy' _ (by simp [(mem_fn_nu.1 hm).1]) rfl
        have hy'ν : y' ∉ (Proc.nu y₀ P₁).fn := fun hm => hy'1 (mem_fn_rep.2 (.inr hm))
        obtain ⟨t₃', t₄', hA⟩ := close_freshR t₃ t₄ hy hy'1 hy'2
        obtain ⟨y''', e', hR'⟩ := t₃'.rep_inv
        cases e'
        have hn₂ : y' ∉ (PJ.mk ((u₀, A₀) :: Γ) Ξ P₂ z C).names := not_mem_unr1 hy'n (Ne.symm hy'a)
        obtain ⟨d₂'⟩ := copy_lemma d₂ (List.mem_cons_self ..) t₄' hn₂
        obtain ⟨hy'Γ, -, -⟩ := ne_names hy'n
        obtain ⟨d₁y⟩ := d₁.swap_chan (y := y') hy'Γ (by simp)
        have hau : u₀ ∉ (PJ.mk Γ [] (P₁.swap y₀ y') y' A₀).names :=
          not_mem_names_of (ne_names fr).1 (by simp) hy'a
        obtain ⟨d₁w⟩ := d₁y.weaken hau A₀
        have dc : Typ ⟨(u₀, A₀) :: Γ, Ξ, .nu y' (P₁.swap y₀ y' ∣ P₂'.swap y y'), z, C⟩ :=
          .cut y' A₀ [] Ξ (List.Perm.refl _) (nd_re d₂.nodup) (nm_re hn₂) d₁w d₂'
        refine ⟨.equiv ?_ (.cutU u₀ y₀ A₀ (nd_re w) (nm_re fr) d₁ dc)⟩
        refine .symm (.trans (.alpha hR) (.nu u₀ (.trans (.alpha hA) ?_)))
        refine .trans (.nu y' (.par (hR' hy'ν) (.refl _))) ?_
        refine .trans (.nu y' (.trans (.par (.par_comm _ _) (.refl _)) (.symm (.par_assoc _ _ _)))) ?_
        exact .symm (.nu_par y' _ _ hy'1)
    · cases e
  | @copy Γ Ξ P z C u y A hΓ w fr d _ =>
    intro R t'; obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
  | @bangL Γ Ξ P P' z C x u A Δ h hb hr w d ih =>
    intro R t'
    subst hr
    have t₁ := t'.rename_pull (bangL_hf h w d) hb
    obtain ⟨d'⟩ := ih t₁
    obtain ⟨d''⟩ := d'.bangL_swap (P' := P) h (nd_re w)
    rw [swap_swap] at d''
    exact ⟨d''⟩
  | bangR w d _ => intro R t'; obtain ⟨_, e, -⟩ := t'.rep_inv; cases e
  | plusL x A B Δ h w d₁ d₂ _ _ =>
    intro R t'; rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
  | withL₂ x A B Δ h w d _ => intro R t'; obtain ⟨e, -⟩ := t'.inr_inv; cases e
  | withR w d₁ d₂ _ _ => intro R t'; rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
  | withL₁ x A B Δ h w d _ => intro R t'; obtain ⟨e, -⟩ := t'.inl_inv; cases e
  | plusR₁ w d _ => intro R t'; obtain ⟨e, -⟩ := t'.inl_inv; cases e
  | plusR₂ w d _ => intro R t'; obtain ⟨e, -⟩ := t'.inr_inv; cases e
  | equiv e d ih =>
    intro R t'
    obtain ⟨R', t₁, eR⟩ := Trans.of_scong e t'
    obtain ⟨d'⟩ := ih t₁
    exact ⟨.equiv eR.symm d'⟩

/-- **G3 from the three continuation lemmas.** -/
theorem subjectReduction_of (hPB : ProvBoutStmt) (hPIB : ProvBangStmt) (hCB : CliBoutStmt) :
    SubjectReduction := by
  intro Γ Δ P Q z C ⟨t⟩ hr
  obtain ⟨Q', t', e⟩ := red_trans hr
  obtain ⟨d⟩ := sr_trans_of hPB hPIB hCB t t'
  exact ⟨.equiv e d⟩

end PiDILL

#axioms_within_file [propext, Quot.sound]
