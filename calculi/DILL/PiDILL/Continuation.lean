/-
The three continuation lemmas that `subjectReduction_of`
(`PiDILL/SubjectReduction.lean`) takes as hypotheses, and with them G3.
A provider of `z : A ⊗ B` that sent `y`, or of `z : !A` that received `y`,
continues as a process that, composed under `ν` with any client holding
`y : A` and `z : B` (or `z : !A`), is typed (CPT Lemmas A.2 and A.8, the
provider halves); a client that sent `y` on a linear `x` continues as a
client of `x : A ⊸ B`, or of `x : !A` (Lemmas A.4 and A.8, the client
halves).  Proved by strong induction on the size of a typing, as in
`PiDILL/Principal.lean`.  Brief 2-2.  Theory file: it ends with its bound
on axioms.
-/
import PiDILL.SubjectReduction

namespace PiDILL

open DILL Proc

/-! ## The provider halves of the `⊗` and `!` cases, together -/

/-- The continuation of a provider: composed with a client that has `y : A`
and `x : K`. -/
def ProvCont (Γ Δ : List Hyp) (x y : Name) (A K : Form) (R : Proc) : Prop :=
  ∀ (Δ' : List Hyp) (Q : Proc) (z : Name) (C : Form) (Ξ : List Hyp),
    Ξ.Perm (Δ ++ Δ') → (PJ.mk Γ Ξ Q z C).names.Nodup →
    x ∉ (PJ.mk Γ Ξ Q z C).names → y ∉ (PJ.mk Γ Ξ Q z C).names →
    Nonempty (Typ ⟨Γ, (y, A) :: (x, K) :: Δ', Q, z, C⟩) →
    Nonempty (Typ ⟨Γ, Ξ, .nu x (.nu y (.par R Q)), z, C⟩)

theorem ProvCont.congr {Γ Δ : List Hyp} {x y : Name} {A K : Form} {R R' : Proc}
    (k : ProvCont Γ Δ x y A K R') (e : R' ≡ₛ R) : ProvCont Γ Δ x y A K R := by
  intro Δ' Q z C Ξ h1 h2 h3 h4 h5
  obtain ⟨d⟩ := k Δ' Q z C Ξ h1 h2 h3 h4 h5
  exact ⟨.equiv (.nu x (.nu y (.par e (.refl _)))) d⟩

/-- The label of the provider's action: a bound output, or an input. -/
def plab : Bool → Name → Name → Label
  | true, z, y => .bout z y
  | false, z, y => .inp z y

/-- The provider's type: `A ⊗ K`, or `!A`. -/
def pgoal : Bool → Form → Form → Form
  | true, A, K => A ⊗ K
  | false, A, _ => !A

theorem plab_names {k : Bool} {z y v : Name} (h1 : v ≠ z) (h2 : v ≠ y) :
    v ∉ (plab k z y).names := by
  cases k
  · exact not_mem_names_inp h1 h2
  · exact not_mem_names_bout h1 h2

theorem plab_swap (k : Bool) (z y a b : Name) :
    (plab k z y).swap a b = plab k (tr a b z) (tr a b y) := by cases k <;> rfl

/-- `ν`-extrusions used when a cut is moved out of a continuation. -/
theorem sc_extrude3 {v z y : Name} {Q₁ X Q : Proc} (hz : z ∉ Q₁.fn) (hy : y ∉ Q₁.fn)
    (hv : v ∉ Q.fn) :
    Proc.nu v (.par Q₁ (.nu z (.nu y (.par X Q)))) ≡ₛ .nu z (.nu y (.par (.nu v (.par Q₁ X)) Q)) :=
  .trans (.nu v (.nu_par z Q₁ _ hz)) <|
  .trans (.nu v (.nu z (.nu_par y Q₁ _ hy))) <|
  .trans (.nu_nu v z _) <|
  .trans (.nu z (.nu_nu v y _)) <|
  .trans (.nu z (.nu y (.nu v (.par_assoc _ _ _)))) <|
  .nu z (.nu y (nu_par_r hv))

/-- A name not in a judgment is not free in a process typed in a smaller one. -/
theorem not_fn_sub {Γ Ξ Δ : List Hyp} {P P' : Proc} {z z' v : Name} {C C' : Form}
    (hv : v ∉ (PJ.mk Γ Ξ P z C).names) (hΔ : ∀ p ∈ Δ, p ∈ Ξ) (hz : z' ≠ v)
    (d : Typ ⟨Γ, Δ, P', z', C'⟩) : v ∉ P'.fn := fun hm =>
  not_mem_sub hv hΔ hz (d.fn_names hm)

/-- The free names of the replicated process of a Tcut!: its subject and
unrestricted names. -/
theorem fn_rep_cutU {Γ : List Hyp} {P : Proc} {v y : Name} {A : Form}
    (d : Typ ⟨Γ, [], P, y, A⟩) :
    ∀ n, n ∈ (Proc.rep v y P).fn → n = v ∨ ∃ B, (n, B) ∈ Γ := by
  intro n hm
  rw [mem_fn_rep] at hm
  rcases hm with e | hm
  · exact .inl e
  · obtain ⟨hm1, hm2⟩ := mem_fn_nu.1 hm
    have := d.fn_names hm1
    simp only [PJ.names, List.mem_append, List.mem_map, List.mem_singleton, List.map_nil,
      List.not_mem_nil, or_false] at this
    rcases this with ⟨p, hp, e⟩ | e
    · exact .inr ⟨p.2, by rw [← e]; exact hp⟩
    · exact absurd e hm2

theorem prov_cont_aux : ∀ (n : Nat) {j : PJ} (t : Typ j), t.size ≤ n →
    ∀ {k : Bool} {y : Name} {R : Proc} {A K : Form}, j.goal = pgoal k A K →
    (k = false → K = !A) → Trans j.proc (plab k j.chan y) R → y ∉ j.names →
    ProvCont j.unr j.lin j.chan y A K R := by
  intro n
  induction n with
  | zero => intro j t hs; exact absurd t.size_pos (by omega)
  | succ n ih =>
    intro j t hs k y R A K hg hK t' hy
    cases t with
    | @oneL Γ Ξ P z C x' Δ h w d =>
      simp only [Typ.size] at hs
      have hy' : y ∉ (PJ.mk Γ Δ P z C).names :=
        not_mem_sub hy (fun p hm => h.symm.subset (List.mem_cons_of_mem _ hm)) (ne_names hy).2.2
      have k₀ := ih d (by omega) hg hK t' hy'
      intro Δ' Q z' C' Ξ₂ hΞ₂ hnd hz hy₂ hQ
      have hsub : ∀ p ∈ Δ ++ Δ', p ∈ Ξ₂ := by
        intro p hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hΞ₂.symm.subset (List.mem_append_left _ (h.symm.subset (List.mem_cons_of_mem _ hm)))
        · exact hΞ₂.symm.subset (List.mem_append_right _ hm)
      obtain ⟨d'⟩ := k₀ Δ' Q z' C' (Δ ++ Δ') (List.Perm.refl _) (by nd [hnd] [hΞ₂, h] [] [z'])
        (not_mem_sub hz hsub (ne_names hz).2.2) (not_mem_sub hy₂ hsub (ne_names hy₂).2.2) hQ
      exact ⟨.oneL x' (Δ ++ Δ') (by pc [hΞ₂, h]) (nd_re hnd) d'⟩
    | oneR w => exact t'.nil_inv.elim
    | @tensorL Γ Ξ P z C x' y' A' B' Δ h w d =>
      obtain ⟨v, e, -⟩ := t'.inp_inv
      cases k
      · injection e with e1
        exact absurd e1.symm (lin_ne_chan w (h.symm.subset (List.mem_cons_self ..)))
      · cases e
    | @tensorR Γ Ξ P₁ P₂ x y₀ A' B' Δ₁ Δ₂ h w fr d₁ d₂ =>
      cases k
      · simp [pgoal] at hg
      obtain ⟨e1, e2⟩ : A' = A ∧ B' = K := by simpa [pgoal] using hg
      subst A' B'
      obtain ⟨v, R₁, e, hα, rfl⟩ := t'.bout_prefix_inv
      obtain rfl : y = v := by cases e; rfl
      intro Δ' Q z' C' Ξ₂ hΞ₂ hnd hz hy₂ ⟨tQ⟩
      obtain ⟨hyΓ, hyΞ, hyx⟩ := ne_names hy
      have hsub₁ : ∀ p ∈ Δ₁, p ∈ Ξ := fun p hm => h.symm.subset (List.mem_append_left _ hm)
      have hsub₂ : ∀ p ∈ Δ₂, p ∈ Ξ := fun p hm => h.symm.subset (List.mem_append_right _ hm)
      have hsub : ∀ p ∈ Δ₂ ++ Δ', p ∈ Ξ₂ := by
        intro p hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hΞ₂.symm.subset (List.mem_append_left _ (hsub₂ p hm))
        · exact hΞ₂.symm.subset (List.mem_append_right _ hm)
      obtain ⟨d₁y⟩ := d₁.swap_chan (y := y) hyΓ (fun p hm => hyΞ p (hsub₁ p hm))
      obtain ⟨tQ'⟩ := tQ.perm_lin' (Ξ' := (x, K) :: (y, A) :: Δ') (by pc [])
      have hnd1 : (PJ.mk Γ ((y, A) :: (Δ₂ ++ Δ')) Q z' C').names.Nodup := by
        nd [hnd] [hΞ₂, h] [hy₂] [y, z']
      have T1 : Typ ⟨Γ, (y, A) :: (Δ₂ ++ Δ'), .nu x (P₂ ∣ Q), z', C'⟩ :=
        .cut x K Δ₂ ((y, A) :: Δ') (by pc []) (nd_re hnd1)
          (not_mem_add1 (not_mem_sub (P' := .nil) (C' := C') hz hsub (ne_names hz).2.2) hyx)
          d₂ tQ'
      have T2 : Typ ⟨Γ, Ξ₂, .nu y (P₁.swap y₀ y ∣ .nu x (P₂ ∣ Q)), z', C'⟩ :=
        .cut y A Δ₁ (Δ₂ ++ Δ') (by pc [hΞ₂, h]) (nd_re hnd) (nm_re hy₂) d₁y T1
      have hy₀2 : y₀ ∉ P₂.fn := not_fn_sub fr hsub₂ (ne_names fr).2.2 d₂
      have hy2 : y ∉ P₂.fn := not_fn_sub hy hsub₂ hyx d₂
      have hx1 : x ∉ (P₁.swap y₀ y).fn := fun hm =>
        chan_not_mem_cut hsub₁ w hy (d₁y.fn_names hm)
      refine ⟨.equiv ?_ T2⟩
      refine .trans (.nu y (.nu_par x _ _ hx1)) (.trans (.nu_nu y x _) (.nu x (.nu y ?_)))
      refine .trans (.par_assoc _ _ _) (.par ?_ (.refl _))
      exact .symm (.trans (.alpha (hα.swap y₀ y).symm)
        (.par (.refl _) (.alpha (swap_fresh hy₀2 hy2))))
    | @lolliL Γ Ξ P Q z C x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv
      cases k
      · cases e
      · injection e with e1
        exact absurd e1.symm (lin_ne_chan w (h.symm.subset (List.mem_cons_self ..)))
    | @lolliR Γ Ξ P x' y' A' B' w d =>
      cases k <;> simp [pgoal] at hg
    | @cut Γ Ξ P₁ P₂ z C x₀ A₀ Δ₁ Δ₂ h w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      intro Δ' Q z' C' Ξ₂ hΞ₂ hnd hz hy₂ ⟨tQ⟩
      obtain ⟨v, hv, hvn, hvfn⟩ := fresh_cut (y :: (PJ.mk Γ Ξ₂ Q z' C').names)
        (Γ := Γ) (Ξ := Ξ) (P₁ := P₁) (P₂ := P₂) (x₀ := x₀) (z := z) (C := C)
      have hvy : v ≠ y := hv y (by simp)
      have hvQ : v ∉ (PJ.mk Γ Ξ₂ Q z' C').names := fun hm => hv v (by simp [hm]) rfl
      have hvz : v ≠ z := fun e => hvn (e ▸ mem_names_chan)
      have hsub₁ : ∀ p ∈ Δ₁, p ∈ Ξ := fun p hm => h.symm.subset (List.mem_append_left _ hm)
      obtain ⟨d₁', d₂', s₁, s₂⟩ := cut_rename d₁ d₂ h fr hvn
      have t₁ : Trans (.nu v (P₁.swap x₀ v ∣ P₂.swap x₀ v)) (plab k z y) R :=
        Trans.of_alpha (.symm (.nu_rn x₀ v _ hvfn)) t'
      rcases t₁.nu_inv2 (plab_names hvz hvy) with ⟨R₀, t₂, hR⟩ | ⟨a, w', R₁, -, t₂, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, hQ, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · exact absurd (d₁'.fn_names (t₃.subj_fn (by cases k <;> rfl)))
            (chan_not_mem_cut hsub₁ w hvn)
        · have hyz := (ne_names hy).2.2
          have hy₂' : y ∉ (PJ.mk Γ ((v, A₀) :: Δ₂) (P₂.swap x₀ v) z C).names :=
            not_mem_sub1 hy (fun p hm => h.symm.subset (List.mem_append_right _ hm)) hyz hvy
          have k₂ := ih d₂' (by omega) hg hK t₃ hy₂'
          have hsub : ∀ p ∈ Δ₂ ++ Δ', p ∈ Ξ₂ := by
            intro p hm
            rcases List.mem_append.1 hm with hm | hm
            · exact hΞ₂.symm.subset (List.mem_append_left _
                (h.symm.subset (List.mem_append_right _ hm)))
            · exact hΞ₂.symm.subset (List.mem_append_right _ hm)
          obtain ⟨T⟩ := k₂ Δ' Q z' C' ((v, A₀) :: (Δ₂ ++ Δ')) (by pc [])
            (by nd [hnd] [hΞ₂, h] [hvQ] [v, z'])
            (not_mem_sub1 hz hsub (ne_names hz).2.2 hvz)
            (not_mem_sub1 hy₂ hsub (ne_names hy₂).2.2 hvy) ⟨tQ⟩
          have T2 : Typ ⟨Γ, Ξ₂, .nu v (P₁.swap x₀ v ∣ .nu z (.nu y (P₂' ∣ Q))), z', C'⟩ :=
            .cut v A₀ Δ₁ (Δ₂ ++ Δ') (by pc [hΞ₂, h]) (nd_re hnd) (nm_re hvQ) d₁' T
          have hz1 : z ∉ (P₁.swap x₀ v).fn := fun hm =>
            chan_not_mem_cut hsub₁ w hvn (d₁'.fn_names hm)
          have hy1 : y ∉ (P₁.swap x₀ v).fn := not_fn_sub hy hsub₁ hvy d₁'
          have hvQ' : v ∉ (PJ.mk Γ ((y, A) :: (z, K) :: Δ') Q z' C').names := by
            refine not_mem_names_of (ne_names hvQ).1 (fun p hp => ?_) (ne_names hvQ).2.2
            simp only [List.mem_cons] at hp
            rcases hp with e | e | hp
            · subst e; exact Ne.symm hvy
            · subst e; exact Ne.symm hvz
            · exact (ne_names hvQ).2.1 p (hΞ₂.symm.subset (List.mem_append_right _ hp))
          have hvQf : v ∉ Q.fn := fun hm => hvQ' (tQ.fn_names hm)
          refine ⟨.equiv ?_ T2⟩
          refine .trans (sc_extrude3 hz1 hy1 hvQf) (.nu z (.nu y (.par ?_ (.refl _))))
          exact .symm (.trans (.alpha hR) (.nu v (.par (.alpha hP.symm) (.refl _))))
        all_goals (cases k <;> cases e)
      · rcases t₂.par_inv with ⟨_, _, t₃, -⟩ | ⟨_, _, t₃, -⟩ | ⟨_, _, _, _, e, -⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · exact absurd rfl ((d₁'.label t₃).1 a v)
        · exact absurd rfl ((d₂'.label t₃).1 a v)
        all_goals cases e
    | @cutU Γ Ξ P₁ P₂ z C u₀ y₀ A₀ w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      intro Δ' Q z' C' Ξ₂ hΞ₂ hnd hz hy₂ ⟨tQ⟩
      obtain ⟨v, hv, hvn, hvfn⟩ := fresh_cutU (y :: (PJ.mk Γ Ξ₂ Q z' C').names)
        (Γ := Γ) (Ξ := Ξ) (P₁ := P₁) (P₂ := P₂) (u₀ := u₀) (y₀ := y₀) (z := z) (C := C)
      have hvy : v ≠ y := hv y (by simp)
      have hvQ : v ∉ (PJ.mk Γ Ξ₂ Q z' C').names := fun hm => hv v (by simp [hm]) rfl
      have hvz : v ≠ z := fun e => hvn (e ▸ mem_names_chan)
      obtain ⟨d₁', d₂', s₁, s₂⟩ := cutU_rename d₁ d₂ fr hvn
      have t₁ := Trans.of_alpha (alpha_cutU_rename hvfn).symm t'
      rcases t₁.nu_inv2 (plab_names hvz hvy) with ⟨R₀, t₂, hR⟩ | ⟨a, w', R₁, -, t₂, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, -, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · obtain ⟨_, e, -⟩ := t₃.rep_inv
          cases k
          · injection e with e1; exact absurd e1 (Ne.symm hvz)
          · cases e
        · have k₂ := ih d₂' (by omega) hg hK t₃ (not_mem_unr1 hy hvy)
          have hvQ' : v ∉ (PJ.mk Γ ((y, A) :: (z, K) :: Δ') Q z' C').names := by
            refine not_mem_names_of (ne_names hvQ).1 (fun p hp => ?_) (ne_names hvQ).2.2
            simp only [List.mem_cons] at hp
            rcases hp with e | e | hp
            · subst e; exact Ne.symm hvy
            · subst e; exact Ne.symm hvz
            · exact (ne_names hvQ).2.1 p (hΞ₂.symm.subset (List.mem_append_right _ hp))
          obtain ⟨tQw⟩ := tQ.weaken hvQ' A₀
          obtain ⟨T⟩ := k₂ Δ' Q z' C' Ξ₂ hΞ₂ (by nd [hnd] [] [hvQ] [v, z'])
            (not_mem_unr1 hz hvz) (not_mem_unr1 hy₂ hvy) ⟨tQw⟩
          have T2 : Typ ⟨Γ, Ξ₂, .nu v (.rep v (tr u₀ v y₀) (P₁.swap u₀ v) ∣
              .nu z (.nu y (P₂' ∣ Q))), z', C'⟩ :=
            .cutU v (tr u₀ v y₀) A₀ (nd_re hnd) (nm_re hvQ) d₁' T
          have hrep := fn_rep_cutU (v := v) d₁'
          have hz1 : z ∉ (Proc.rep v (tr u₀ v y₀) (P₁.swap u₀ v)).fn := by
            intro hm
            rcases hrep z hm with e | ⟨B, hB⟩
            · exact hvz e.symm
            · exact unr_ne_chan w hB rfl
          have hy1 : y ∉ (Proc.rep v (tr u₀ v y₀) (P₁.swap u₀ v)).fn := by
            intro hm
            rcases hrep y hm with e | ⟨B, hB⟩
            · exact hvy e.symm
            · exact hy (mem_names_unr hB)
          have hvQf : v ∉ Q.fn := fun hm => hvQ' (tQ.fn_names hm)
          refine ⟨.equiv ?_ T2⟩
          refine .trans (sc_extrude3 hz1 hy1 hvQf) (.nu z (.nu y (.par ?_ (.refl _))))
          exact .symm (.trans (.alpha hR) (.nu v (.par (.alpha hP.symm) (.refl _))))
        all_goals (cases k <;> cases e)
      · rcases t₂.par_inv with ⟨_, _, t₃, -⟩ | ⟨_, _, t₃, -⟩ | ⟨_, _, _, _, e, -⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · obtain ⟨_, e, -⟩ := t₃.rep_inv; cases e
        · exact absurd rfl ((d₂'.label t₃).1 a v)
        all_goals cases e
    | @copy Γ Ξ P z C u y' A' hΓ w fr d =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv
      cases k
      · cases e
      · injection e with e1
        exact absurd e1.symm (unr_ne_chan w hΓ)
    | @bangL Γ Ξ P P' z C x' u A' Δ h hb hr w d =>
      simp only [Typ.size] at hs
      subst hr
      intro Δ' Q z' C' Ξ₂ hΞ₂ hnd hz hy₂ ⟨tQ⟩
      have hx'Ξ : (x', !A') ∈ Ξ := h.symm.subset (List.mem_cons_self ..)
      have hx2 : (x', !A') ∈ Ξ₂ := hΞ₂.symm.subset (List.mem_append_left _ hx'Ξ)
      have hyx' : y ≠ x' := fun e => hy (by rw [e]; exact mem_names_lin hx'Ξ)
      have hzx' : z ≠ x' := fun e => lin_ne_chan w hx'Ξ e.symm
      have hx'Q : x' ∉ (PJ.mk Γ ((y, A) :: (z, K) :: Δ') Q z' C').names := by
        have hx'Ξ₂ : x' ∉ (PJ.mk Γ Δ' Q z' C').names := by nm (x') [hnd] [hΞ₂, h] [] [z']
        refine not_mem_names_of (ne_names hx'Ξ₂).1 (fun p hp => ?_) (ne_names hx'Ξ₂).2.2
        simp only [List.mem_cons] at hp
        rcases hp with e | e | hp
        · subst e; exact hyx'
        · subst e; exact hzx'
        · exact (ne_names hx'Ξ₂).2.1 p hp
      have hsub : ∀ p ∈ Δ ++ Δ', p ∈ Ξ₂ := by
        intro p hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hΞ₂.symm.subset (List.mem_append_left _ (h.symm.subset (List.mem_cons_of_mem _ hm)))
        · exact hΞ₂.symm.subset (List.mem_append_right _ hm)
      -- the renamed premise, at `u' = u` when `x' = u`
      obtain ⟨u', d', s', t₁, hu'Q, hu'y, hu'z, hu'Ξ₂⟩ : ∃ u' : Name,
          ∃ d' : Typ ⟨(u', A') :: Γ, Δ, P.swap u u', z, C⟩, d'.size = d.size ∧
          Trans (P.swap u u') (plab k z y) (R.swap u' x') ∧
          u' ∉ (PJ.mk Γ ((y, A) :: (z, K) :: Δ') Q z' C').names ∧ u' ≠ y ∧ u' ≠ z ∧
          (u' ∉ (PJ.mk Γ Ξ₂ Q z' C').names ∨ u' = x') := by
        by_cases hxu : x' = u
        · subst hxu
          rw [rename_same] at t'
          refine ⟨x', Typ.cast' (by rw [swap_self]) d, by rw [Typ.size_cast'], ?_, hx'Q,
            Ne.symm hyx', Ne.symm hzx', .inr rfl⟩
          rw [swap_self, swap_self]; exact t'
        · obtain ⟨u', hu', hu'n, hu'P, hu'u⟩ := fresh_bangL
            (y :: z :: (PJ.mk Γ Ξ₂ Q z' C').names) (Γ := Γ) (Ξ := Ξ) (P := P)
            (P' := P.rename x' u) (u := u) (z := z) (C := C)
          have hu'y : u' ≠ y := hu' y (by simp)
          have hu'z : u' ≠ z := hu' z (by simp)
          have hu'Q2 : u' ∉ (PJ.mk Γ Ξ₂ Q z' C').names := fun hm => hu' u' (by simp [hm]) rfl
          obtain ⟨d', s', hα, hb', hf'⟩ := bangL_rename h w hb d hxu hu'n hu'P hu'u
          have t₁ := (Trans.of_alpha hα.symm t').rename_pull (.inl hf') hb'
          have hu'x' : u' ≠ x' := fun e => hu'n (by rw [e]; exact mem_names_lin hx'Ξ)
          rw [plab_swap, tr_of_ne (Ne.symm hu'z) hzx', tr_of_ne (Ne.symm hu'y) hyx'] at t₁
          refine ⟨u', d', s', t₁, ?_, hu'y, hu'z, .inl hu'Q2⟩
          refine not_mem_names_of (ne_names hu'Q2).1 (fun p hp => ?_) (ne_names hu'Q2).2.2
          simp only [List.mem_cons] at hp
          rcases hp with e | e | hp
          · subst e; exact Ne.symm hu'y
          · subst e; exact Ne.symm hu'z
          · exact (ne_names hu'Q2).2.1 p (hΞ₂.symm.subset (List.mem_append_right _ hp))
      have hy' : y ∉ (PJ.mk ((u', A') :: Γ) Δ (P.swap u u') z C).names :=
        not_mem_unr1 (not_mem_sub (P' := .nil) (C' := C) hy
          (fun p hm => h.symm.subset (List.mem_cons_of_mem _ hm)) (ne_names hy).2.2) hu'y
      have k₀ := ih d' (by omega) hg hK t₁ hy'
      obtain ⟨tQw⟩ := tQ.weaken hu'Q A'
      have hnd' : (PJ.mk ((u', A') :: Γ) (Δ ++ Δ') Q z' C').names.Nodup := by
        rcases hu'Ξ₂ with hu'Ξ₂ | e
        · nd [hnd] [hΞ₂, h] [hu'Ξ₂] [u', z']
        · subst e
          nd [hnd] [hΞ₂, h] [] [u', z']
      obtain ⟨T⟩ := k₀ Δ' Q z' C' (Δ ++ Δ') (List.Perm.refl _) hnd'
        (not_mem_unr1 (not_mem_sub (P' := .nil) (C' := C') hz hsub (ne_names hz).2.2) hu'z)
        (not_mem_unr1 (not_mem_sub (P' := .nil) (C' := C') hy₂ hsub (ne_names hy₂).2.2) hu'y)
        ⟨tQw⟩
      obtain ⟨T'⟩ := T.bangL_swap (Ξ := Ξ₂) (P' := Q) (x := x') (by pc [hΞ₂, h]) (nd_re hnd)
      refine ⟨.equiv ?_ T'⟩
      simp only [Proc.swap]
      rw [tr_of_ne (Ne.symm hu'z) hzx', tr_of_ne (Ne.symm hu'y) hyx', swap_swap]
      refine .nu z (.nu y (.par (.refl _) (.alpha ?_)))
      rcases hu'Ξ₂ with hu'Ξ₂ | e
      · exact swap_fresh (fun hm => hu'Q (tQ.fn_names hm)) (fun hm => hx'Q (tQ.fn_names hm))
      · subst e; rw [swap_self]; exact .refl _
    | @bangR Γ Q₀ x y₀ A' w d =>
      cases k
      · obtain rfl : A' = A := by simpa [pgoal] using hg
        obtain rfl := hK rfl
        obtain ⟨v, e, hR⟩ := t'.rep_inv
        obtain rfl : y = v := by cases e; rfl
        intro Δ' Q z' C' Ξ₂ hΞ₂ hnd hz hy₂ ⟨tQ⟩
        obtain ⟨hyΓ, -, hyx⟩ := ne_names hy
        obtain ⟨d₁y⟩ := d.swap_chan (y := y) hyΓ (by simp)
        have hrep : y ∉ (Proc.nu y₀ Q₀).fn := fun hm =>
          hy ((Typ.bangR w d).fn_names (mem_fn_rep.2 (.inr hm)))
        have hsub : ∀ p ∈ Δ', p ∈ Ξ₂ := fun p hm => hΞ₂.symm.subset hm
        have T1 : Typ ⟨Γ, (x, !A') :: Δ', .nu y (Q₀.swap y₀ y ∣ Q), z', C'⟩ :=
          .cut y A' [] ((x, !A') :: Δ') (List.Perm.refl _) (by nd [hnd] [hΞ₂] [hz] [x, z'])
            (not_mem_sub1 hy₂ hsub (ne_names hy₂).2.2 hyx) d₁y tQ
        have T2 : Typ ⟨Γ, Ξ₂, .nu x (.rep x y₀ Q₀ ∣ .nu y (Q₀.swap y₀ y ∣ Q)), z', C'⟩ :=
          .cut x (!A') [] Δ' hΞ₂ (nd_re hnd) (nm_re hz) (.bangR w d) T1
        refine ⟨.equiv ?_ T2⟩
        refine .nu x ?_
        refine .trans (.nu_par y _ _ (fun hm => hrep ((mem_fn_rep.1 hm).resolve_left (fun e =>
          hyx e.symm)))) (.nu y ?_)
        refine .trans (.par_assoc _ _ _) (.par ?_ (.refl _))
        exact .trans (.par_comm _ _) (hR hrep).symm
      · simp [pgoal] at hg
    | @plusL Γ Ξ P Q z C x' A' B' Δ h w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> (cases k <;> cases e)
    | @withL₂ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, -⟩ := t'.inr_inv; cases k <;> cases e
    | @withR Γ Ξ P Q x' A' B' w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> (cases k <;> cases e)
    | @withL₁ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, -⟩ := t'.inl_inv; cases k <;> cases e
    | @plusR₁ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, -⟩ := t'.inl_inv; cases k <;> cases e
    | @plusR₂ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, -⟩ := t'.inr_inv; cases k <;> cases e
    | @equiv Γ Δ P Q z C e d =>
      simp only [Typ.size] at hs
      obtain ⟨R', t₁, eR⟩ := Trans.of_scong e t'
      exact (ih d (by omega) hg hK t₁ hy).congr eR.symm

/-- **The provider half of the `⊗` case** (CPT Lemma A.2). -/
theorem prov_bout : ProvBoutStmt := by
  intro j t y R A B hg t' hy
  exact prov_cont_aux _ t (Nat.le_refl _) (k := true) hg (fun h => nomatch h) t' hy

/-- **The provider half of the `!` case** (CPT Lemma A.8). -/
theorem prov_bang : ProvBangStmt := by
  intro j t y R A hg t' hy
  exact prov_cont_aux _ t (Nat.le_refl _) (k := false) (K := !A) hg (fun _ => rfl) t' hy

/-! ## The client halves of the `⊸` and `!` cases -/

/-- What a client that sent `y` on its linear `x : D` continues as, for a
given provider `Pc` with linear zone `(y, A) :: Δc`: `D = A ⊸ B` and the
composite is typed whenever `Pc` provides `x : B`, or `D = !A` and the
continuation is typed with `y : A` and `x : !A`. -/
def CliOut (Γ Δ₀ : List Hyp) (x : Name) (D : Form) (y z : Name) (C : Form) (R : Proc)
    (Δc : List Hyp) (Pc : Proc) (Ξc : List Hyp) : Prop :=
  (∃ A B : Form, D = A ⊸ B ∧ (Nonempty (Typ ⟨Γ, (y, A) :: Δc, Pc, x, B⟩) →
      Nonempty (Typ ⟨Γ, Ξc, .nu x (.nu y (.par Pc R)), z, C⟩))) ∨
  (∃ A : Form, D = !A ∧ Nonempty (Typ ⟨Γ, (y, A) :: (x, !A) :: Δ₀, R, z, C⟩))

theorem sc_extrude_l {v x y : Name} {X Pc Y : Proc} (hx : x ∉ X.fn) (hy : y ∉ X.fn)
    (hv : v ∉ Pc.fn) :
    Proc.nu v (.par X (.nu x (.nu y (.par Pc Y)))) ≡ₛ .nu x (.nu y (.par Pc (.nu v (.par X Y)))) :=
  .trans (.nu v (.nu_par x X _ hx)) <|
  .trans (.nu v (.nu x (.nu_par y X _ hy))) <|
  .trans (.nu_nu v x _) <|
  .trans (.nu x (.nu_nu v y _)) <|
  .nu x (.nu y (.trans (.nu v (.trans (.par_assoc _ _ _) (.trans (.par (.par_comm _ _) (.refl _))
    (.symm (.par_assoc _ _ _))))) (.symm (.nu_par v Pc _ hv))))

theorem not_fn_cont {Γ Δc Ξc Δ₀ : List Hyp} {Pc P : Proc} {x y z n : Name} {A B C : Form}
    (tP : Typ ⟨Γ, (y, A) :: Δc, Pc, x, B⟩) (hΞc : Ξc.Perm (Δc ++ Δ₀))
    (hn : n ∉ (PJ.mk Γ Ξc P z C).names) (hny : n ≠ y) (hnx : n ≠ x) : n ∉ Pc.fn := fun hm =>
  not_mem_sub1 hn (fun p hp => hΞc.symm.subset (List.mem_append_left _ hp)) (Ne.symm hnx)
    (Ne.symm hny) (tP.fn_names hm)

theorem not_mem_cont {Γ Ξc Δc Δ₀ : List Hyp} {Pc Pc' : Proc} {z x y n : Name} {C A B D : Form}
    (hnc : (PJ.mk Γ Ξc Pc z C).names.Nodup) (hΞc : Ξc.Perm (Δc ++ Δ₀)) (hn : (n, D) ∈ Δ₀)
    (hny : n ∉ [y]) (hnx : n ∉ [x]) : n ∉ (PJ.mk Γ ((y, A) :: Δc) Pc' x B).names := by
  obtain ⟨L, hL⟩ : ∃ L, Δ₀.Perm ((n, D) :: L) := ⟨_, perm_cons_erase' hn⟩
  nm (n) [hnc] [hΞc, hL] [hny, hnx] [y, x, z]

theorem cli_bout_aux : ∀ (n : Nat) {j : PJ} (t : Typ j), t.size ≤ n →
    ∀ {x : Name} {D : Form} {Δ₀ : List Hyp} {y : Name} {R : Proc},
    j.lin.Perm ((x, D) :: Δ₀) → Trans j.proc (.bout x y) R → y ∉ j.names →
    ∀ (Δc : List Hyp) (Pc : Proc) (Ξc : List Hyp), Ξc.Perm (Δc ++ Δ₀) →
    (PJ.mk j.unr Ξc Pc j.chan j.goal).names.Nodup → x ∉ (PJ.mk j.unr Ξc Pc j.chan j.goal).names →
    y ∉ (PJ.mk j.unr Ξc Pc j.chan j.goal).names →
    CliOut j.unr Δ₀ x D y j.chan j.goal R Δc Pc Ξc := by
  intro n
  induction n with
  | zero => intro j t hs; exact absurd t.size_pos (by omega)
  | succ n ih =>
    intro j t hs x D Δ₀ y R hp t' hy Δc Pc Ξc hΞc hnc hxc hyc
    have hxD : (x, D) ∈ j.lin := hp.symm.subset (List.mem_cons_self ..)
    cases t with
    | @oneL Γ Ξ P z C x' Δ h w d =>
      simp only [Typ.size] at hs
      by_cases hxx : x' = x
      · subst hxx
        exact absurd (d.fn_names (t'.subj_fn rfl)) (head_not_mem h w)
      · obtain ⟨Δ₂, hΔ, hΔ₀⟩ := perm_cons_cons_ne (h.symm.trans hp) (fun e => hxx (congrArg Prod.fst e))
        have hy' : y ∉ (PJ.mk Γ Δ P z C).names :=
          not_mem_sub hy (fun p hm => h.symm.subset (List.mem_cons_of_mem _ hm)) (ne_names hy).2.2
        rcases ih d (by omega) hΔ t' hy' Δc Pc (Δc ++ Δ₂) (List.Perm.refl _)
            (by nd [hnc] [hΞc, hΔ₀] [] [z]) (by nm (x) [] [hΞc, hΔ₀] [hxc] [z])
            (by nm (y) [] [hΞc, hΔ₀] [hyc] [z]) with
          ⟨A, B, eD, k⟩ | ⟨A, eD, ⟨d'⟩⟩
        · refine .inl ⟨A, B, eD, fun hP => ?_⟩
          obtain ⟨T⟩ := k hP
          exact ⟨.oneL x' (Δc ++ Δ₂) (by pc [hΞc, hΔ₀]) (nd_re hnc) T⟩
        · exact .inr ⟨A, eD, ⟨.oneL x' ((y, A) :: (x, !A) :: Δ₂) (by pc [hΔ₀])
            (nodup_cons2 hp w hy) d'⟩⟩
    | oneR w => exact absurd (perm_nil_eq' hp.symm) (List.cons_ne_nil _ _)
    | @tensorL Γ Ξ P z C x' y' A' B' Δ h w d =>
      obtain ⟨v, e, -⟩ := t'.inp_inv; cases e
    | @tensorR Γ Ξ P Q x₀ y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv
      injection e with e1
      exact absurd e1 (lin_ne_chan w hxD)
    | @lolliL Γ Ξ P₁ Q₁ z C x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, hα, rfl⟩ := t'.bout_prefix_inv
      injection e with e1 e2
      subst e1 e2
      have hxΞ : (x, A' ⊸ B') ∈ Ξ := h.symm.subset (List.mem_cons_self ..)
      obtain rfl := lin_unique w hxD hxΞ
      have hΔ₀ : Δ₀.Perm (Δ ++ Δ') := (List.perm_cons _).1 (hp.symm.trans h)
      refine .inl ⟨A', B', rfl, fun hP => ?_⟩
      obtain ⟨tP⟩ := hP
      obtain ⟨hyΓ, hyΞ, hyz⟩ := ne_names hy
      have hsub₁ : ∀ p ∈ Δ, p ∈ Ξ := fun p hm =>
        h.symm.subset (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
      have hsub₂ : ∀ p ∈ Δ', p ∈ Ξ := fun p hm =>
        h.symm.subset (List.mem_cons_of_mem _ (List.mem_append_right _ hm))
      obtain ⟨d₁y⟩ := d₁.swap_chan (y := y) hyΓ (fun p hm => hyΞ p (hsub₁ p hm))
      have hxy : x ≠ y := fun e => hy (e ▸ mem_names_lin hxD)
      have hxy₀ : x ≠ y' := fun e => fr (e ▸ mem_names_lin hxD)
      have hyx : y ∉ [x] := fun e => hxy (List.mem_singleton.1 e).symm
      have T1 : Typ ⟨Γ, Δ ++ Δc, .nu y (P₁.swap y' y ∣ Pc), x, B'⟩ :=
        .cut y A' Δ Δc (List.Perm.refl _) (by nd [hnc] [hΞc, hΔ₀] [hxc] [x, z])
          (by nm (y) [] [hΞc, hΔ₀] [hyc, hyx] [x, z]) d₁y tP
      have T2 : Typ ⟨Γ, Ξc, .nu x (.nu y (P₁.swap y' y ∣ Pc) ∣ Q₁), z, C⟩ :=
        .cut x B' (Δ ++ Δc) Δ' (by pc [hΞc, hΔ₀]) (nd_re hnc) (nm_re hxc) T1 d₂
      have hy'Q : y' ∉ Q₁.fn := fun hm =>
        not_mem_sub1 fr hsub₂ (ne_names fr).2.2 hxy₀ (d₂.fn_names hm)
      have hyQ : y ∉ Q₁.fn := fun hm => not_mem_sub1 hy hsub₂ hyz hxy (d₂.fn_names hm)
      refine ⟨.equiv ?_ T2⟩
      refine .nu x (.trans (.symm (nu_par_r hyQ)) (.nu y ?_))
      refine .trans (.par (.par_comm _ _) (.refl _)) (.trans (.symm (.par_assoc _ _ _))
        (.par (.refl _) ?_))
      exact .symm (.trans (.alpha (hα.swap y' y).symm)
        (.par (.refl _) (.alpha (swap_fresh hy'Q hyQ))))
    | @lolliR Γ Ξ P x' y' A' B' w d =>
      obtain ⟨v, e, -⟩ := t'.inp_inv; cases e
    | @cut Γ Ξ P₁ P₂ z C x₀ A₀ Δ₁ Δ₂ h w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      obtain ⟨v, hv, hvn, hvfn⟩ := fresh_cut (y :: (PJ.mk Γ Ξc Pc z C).names)
        (Γ := Γ) (Ξ := Ξ) (P₁ := P₁) (P₂ := P₂) (x₀ := x₀) (z := z) (C := C)
      have hvy : v ≠ y := hv y (by simp)
      have hvc : v ∉ (PJ.mk Γ Ξc Pc z C).names := fun hm => hv v (by simp [hm]) rfl
      have hvx : v ≠ x := fun e => hvn (e ▸ mem_names_lin hxD)
      have hvy1 : v ∉ [y] := fun e => hvy (List.mem_singleton.1 e)
      obtain ⟨d₁', d₂', s₁, s₂⟩ := cut_rename d₁ d₂ h fr hvn
      have t₁ : Trans (.nu v (P₁.swap x₀ v ∣ P₂.swap x₀ v)) (.bout x y) R :=
        Trans.of_alpha (.symm (.nu_rn x₀ v _ hvfn)) t'
      have hxΓ : ∀ A, (x, A) ∉ Γ := fun A hm => unr_not_lin w hm hxD
      have hyz := (ne_names hy).2.2
      rcases t₁.nu_inv2 (not_mem_names_bout hvx hvy) with ⟨R₀, t₂, hR⟩ | ⟨a, w', R₁, -, t₂, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, hQ, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · obtain ⟨D', hD'⟩ := lin_of_names (d₁'.fn_names (t₃.subj_fn rfl)) hxΓ hvx.symm
          obtain rfl := lin_unique w hxD (h.symm.subset (List.mem_append_left _ hD'))
          obtain ⟨Δ₁e, hΔ₁⟩ : ∃ L, Δ₁.Perm ((x, D) :: L) := ⟨_, perm_cons_erase' hD'⟩
          have hy₁ : y ∉ (PJ.mk Γ Δ₁ (P₁.swap x₀ v) v A₀).names :=
            not_mem_sub hy (fun p hm => h.symm.subset (List.mem_append_left _ hm)) hvy
          rcases ih d₁' (by omega) hΔ₁ t₃ hy₁ Δc Pc (Δc ++ Δ₁e) (List.Perm.refl _)
              (by nd [hnc] [hΞc, hp, h, hΔ₁] [hvc] [v, z])
              (by nm (x) [] [hΞc, hp, h, hΔ₁] [hxc, hvn] [v, z])
              (by nm (y) [] [hΞc, hp, h, hΔ₁] [hyc, hvy1] [v, z]) with
            ⟨A, B, rfl, k⟩ | ⟨A, rfl, ⟨d₁''⟩⟩
          · refine .inl ⟨A, B, rfl, fun hP => ?_⟩
            obtain ⟨tP⟩ := hP
            obtain ⟨T⟩ := k ⟨tP⟩
            have T2 : Typ ⟨Γ, Ξc, .nu v (.nu x (.nu y (Pc ∣ P₁')) ∣ P₂.swap x₀ v), z, C⟩ :=
              .cut v A₀ (Δc ++ Δ₁e) Δ₂ (by pc [hΞc, hp, h, hΔ₁]) (nd_re hnc) (nm_re hvc) T d₂'
            have hx2 : x ∉ (P₂.swap x₀ v).fn := fun hm =>
              (by nm (x) [w] [h, hΔ₁] [hvn] [v, z] :
                x ∉ (PJ.mk Γ ((v, A₀) :: Δ₂) (P₂.swap x₀ v) z C).names) (d₂'.fn_names hm)
            have hy2 : y ∉ (P₂.swap x₀ v).fn := fun hm =>
              not_mem_sub1 hy (fun p hm => h.symm.subset (List.mem_append_right _ hm)) hyz hvy
                (d₂'.fn_names hm)
            refine ⟨.equiv ?_ T2⟩
            refine .trans (.nu v (.par_comm _ _)) (.trans
              (sc_extrude_l hx2 hy2 (not_fn_cont tP hΞc hvc hvy hvx))
              (.nu x (.nu y (.par (.refl _) ?_))))
            exact .trans (.nu v (.par_comm _ _))
              (.symm (.trans (.alpha hR) (.nu v (.par (.refl _) (.alpha hQ.symm)))))
          · refine .inr ⟨A, rfl, ⟨.equiv ?_ (.cut v A₀ ((y, A) :: (x, !A) :: Δ₁e) Δ₂
              (by pc [h, hΔ₁, hp]) (nodup_cons2 hp w hy) (not_mem_cons2 hp hvn hvy) d₁'' d₂')⟩⟩
            exact .symm (.trans (.alpha hR) (.nu v (.par (.refl _) (.alpha hQ.symm))))
        · have hz : x ≠ z := lin_ne_chan w hxD
          obtain ⟨D', hD'⟩ := lin_of_names (d₂'.fn_names (t₃.subj_fn rfl)) hxΓ hz
          rcases List.mem_cons.1 hD' with e | hD'
          · cases e; exact absurd rfl hvx
          obtain rfl := lin_unique w hxD (h.symm.subset (List.mem_append_right _ hD'))
          obtain ⟨Δ₂e, hΔ₂⟩ : ∃ L, Δ₂.Perm ((x, D) :: L) := ⟨_, perm_cons_erase' hD'⟩
          have hy₂ : y ∉ (PJ.mk Γ ((v, A₀) :: Δ₂) (P₂.swap x₀ v) z C).names :=
            not_mem_sub1 hy (fun p hm => h.symm.subset (List.mem_append_right _ hm)) hyz hvy
          rcases ih d₂' (by omega)
              (show ((v, A₀) :: Δ₂).Perm ((x, D) :: (v, A₀) :: Δ₂e) by pc [hΔ₂]) t₃ hy₂
              Δc Pc ((v, A₀) :: (Δc ++ Δ₂e)) (by pc [])
              (by nd [hnc] [hΞc, hp, h, hΔ₂] [hvc] [v, z])
              (by nm (x) [] [hΞc, hp, h, hΔ₂] [hxc, hvn] [v, z])
              (by nm (y) [] [hΞc, hp, h, hΔ₂] [hyc, hvy1] [v, z]) with
            ⟨A, B, rfl, k⟩ | ⟨A, rfl, ⟨d₂''⟩⟩
          · refine .inl ⟨A, B, rfl, fun hP => ?_⟩
            obtain ⟨tP⟩ := hP
            obtain ⟨T⟩ := k ⟨tP⟩
            have T2 : Typ ⟨Γ, Ξc, .nu v (P₁.swap x₀ v ∣ .nu x (.nu y (Pc ∣ P₂'))), z, C⟩ :=
              .cut v A₀ Δ₁ (Δc ++ Δ₂e) (by pc [hΞc, hp, h, hΔ₂]) (nd_re hnc) (nm_re hvc) d₁' T
            have hx1 : x ∉ (P₁.swap x₀ v).fn := fun hm =>
              (by nm (x) [w] [h, hΔ₂] [hvn] [v, z] :
                x ∉ (PJ.mk Γ Δ₁ (P₁.swap x₀ v) v A₀).names) (d₁'.fn_names hm)
            have hy1 : y ∉ (P₁.swap x₀ v).fn :=
              not_fn_sub hy (fun p hm => h.symm.subset (List.mem_append_left _ hm)) hvy d₁'
            refine ⟨.equiv ?_ T2⟩
            refine .trans (sc_extrude_l hx1 hy1 (not_fn_cont tP hΞc hvc hvy hvx))
              (.nu x (.nu y (.par (.refl _) ?_)))
            exact .symm (.trans (.alpha hR) (.nu v (.par (.alpha hP.symm) (.refl _))))
          · obtain ⟨d₂'''⟩ := d₂''.perm_lin' (Ξ' := (v, A₀) :: (y, A) :: (x, !A) :: Δ₂e) (by pc [])
            refine .inr ⟨A, rfl, ⟨.equiv ?_ (.cut v A₀ Δ₁ ((y, A) :: (x, !A) :: Δ₂e)
              (by pc [h, hΔ₂, hp]) (nodup_cons2 hp w hy) (not_mem_cons2 hp hvn hvy) d₁' d₂''')⟩⟩
            exact .symm (.trans (.alpha hR) (.nu v (.par (.alpha hP.symm) (.refl _))))
        all_goals cases e
      · rcases t₂.par_inv with ⟨_, _, t₃, -⟩ | ⟨_, _, t₃, -⟩ | ⟨_, _, _, _, e, -⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · exact absurd rfl ((d₁'.label t₃).1 a v)
        · exact absurd rfl ((d₂'.label t₃).1 a v)
        all_goals cases e
    | @cutU Γ Ξ P₁ P₂ z C u₀ y₀ A₀ w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      obtain ⟨v, hv, hvn, hvfn⟩ := fresh_cutU (y :: (PJ.mk Γ Ξc Pc z C).names)
        (Γ := Γ) (Ξ := Ξ) (P₁ := P₁) (P₂ := P₂) (u₀ := u₀) (y₀ := y₀) (z := z) (C := C)
      have hvy : v ≠ y := hv y (by simp)
      have hvc : v ∉ (PJ.mk Γ Ξc Pc z C).names := fun hm => hv v (by simp [hm]) rfl
      have hvx : v ≠ x := fun e => hvn (e ▸ mem_names_lin hxD)
      obtain ⟨d₁', d₂', s₁, s₂⟩ := cutU_rename d₁ d₂ fr hvn
      have t₁ := Trans.of_alpha (alpha_cutU_rename hvfn).symm t'
      rcases t₁.nu_inv2 (not_mem_names_bout hvx hvy) with ⟨R₀, t₂, hR⟩ | ⟨a, w', R₁, -, t₂, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, -, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · obtain ⟨_, e, -⟩ := t₃.rep_inv; cases e
        · rcases ih d₂' (by omega) hp t₃ (not_mem_unr1 hy hvy) Δc Pc Ξc hΞc
              (by nd [hnc] [] [hvc] [v, z]) (not_mem_unr1 hxc hvx) (not_mem_unr1 hyc hvy) with
            ⟨A, B, rfl, k⟩ | ⟨A, rfl, ⟨d₂''⟩⟩
          · refine .inl ⟨A, B, rfl, fun hP => ?_⟩
            obtain ⟨tP⟩ := hP
            have hvP : v ∉ (PJ.mk Γ ((y, A) :: Δc) Pc x B).names :=
              not_mem_sub1 hvc (fun p hp => hΞc.symm.subset (List.mem_append_left _ hp))
                (Ne.symm hvx) (Ne.symm hvy)
            obtain ⟨tPw⟩ := tP.weaken hvP A₀
            obtain ⟨T⟩ := k ⟨tPw⟩
            have T2 : Typ ⟨Γ, Ξc, .nu v (.rep v (tr u₀ v y₀) (P₁.swap u₀ v) ∣
                .nu x (.nu y (Pc ∣ P₂'))), z, C⟩ :=
              .cutU v (tr u₀ v y₀) A₀ (nd_re hnc) (nm_re hvc) d₁' T
            have hrep := fn_rep_cutU (v := v) d₁'
            have hx1 : x ∉ (Proc.rep v (tr u₀ v y₀) (P₁.swap u₀ v)).fn := by
              intro hm
              rcases hrep x hm with e | ⟨B', hB⟩
              · exact hvx e.symm
              · exact unr_not_lin w hB hxD
            have hy1 : y ∉ (Proc.rep v (tr u₀ v y₀) (P₁.swap u₀ v)).fn := by
              intro hm
              rcases hrep y hm with e | ⟨B', hB⟩
              · exact hvy e.symm
              · exact hy (mem_names_unr hB)
            refine ⟨.equiv ?_ T2⟩
            refine .trans (sc_extrude_l hx1 hy1 (fun hm => hvP (tP.fn_names hm)))
              (.nu x (.nu y (.par (.refl _) ?_)))
            exact .symm (.trans (.alpha hR) (.nu v (.par (.alpha hP.symm) (.refl _))))
          · refine .inr ⟨A, rfl, ⟨.equiv ?_ (.cutU v (tr u₀ v y₀) A₀ (nodup_cons2 hp w hy)
              (not_mem_cons2 hp hvn hvy) d₁' d₂'')⟩⟩
            exact .symm (.trans (.alpha hR) (.nu v (.par (.alpha hP.symm) (.refl _))))
        all_goals cases e
      · rcases t₂.par_inv with ⟨_, _, t₃, -⟩ | ⟨_, _, t₃, -⟩ | ⟨_, _, _, _, e, -⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · obtain ⟨_, e, -⟩ := t₃.rep_inv; cases e
        · exact absurd rfl ((d₂'.label t₃).1 a v)
        all_goals cases e
    | @copy Γ Ξ P z C u y' A' hΓ w fr d =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv
      injection e with e1
      subst e1
      exact (unr_not_lin w hΓ hxD).elim
    | @bangL Γ Ξ P P' z C x' u A' Δ h hb hr w d =>
      simp only [Typ.size] at hs
      subst hr
      have hx'Ξ : (x', !A') ∈ Ξ := h.symm.subset (List.mem_cons_self ..)
      have hyx' : y ≠ x' := fun e => hy (by rw [e]; exact mem_names_lin hx'Ξ)
      have hzx' : z ≠ x' := fun e => lin_ne_chan w hx'Ξ e.symm
      obtain ⟨u', d', s', t₁, hu'y, hu'z, hu'c, hu'n⟩ : ∃ u' : Name,
          ∃ d' : Typ ⟨(u', A') :: Γ, Δ, P.swap u u', z, C⟩, d'.size = d.size ∧
          Trans (P.swap u u') ((Label.bout x y).swap u' x') (R.swap u' x') ∧ u' ≠ y ∧ u' ≠ z ∧
          (u' ∉ (PJ.mk Γ Ξc Pc z C).names ∨ u' = x') ∧
          (u' ∉ (PJ.mk Γ Ξ (P.rename x' u) z C).names ∨ u' = x') := by
        by_cases hxu : x' = u
        · subst hxu
          rw [rename_same] at t'
          refine ⟨x', Typ.cast' (by rw [swap_self]) d, by rw [Typ.size_cast'], ?_, Ne.symm hyx',
            Ne.symm hzx', .inr rfl, .inr rfl⟩
          rw [swap_self, Label.swap_self, swap_self]; exact t'
        · obtain ⟨u', hu', hu'n, hu'P, hu'u⟩ := fresh_bangL
            (y :: z :: (PJ.mk Γ Ξc Pc z C).names) (Γ := Γ) (Ξ := Ξ) (P := P)
            (P' := P.rename x' u) (u := u) (z := z) (C := C)
          have hu'y : u' ≠ y := hu' y (by simp)
          have hu'z : u' ≠ z := hu' z (by simp)
          have hu'c : u' ∉ (PJ.mk Γ Ξc Pc z C).names := fun hm => hu' u' (by simp [hm]) rfl
          obtain ⟨d', s', hα, hb', hf'⟩ := bangL_rename h w hb d hxu hu'n hu'P hu'u
          exact ⟨u', d', s', (Trans.of_alpha hα.symm t').rename_pull (.inl hf') hb', hu'y, hu'z,
            .inl hu'c, .inl hu'n⟩
      have hy' : y ∉ (PJ.mk ((u', A') :: Γ) Δ (P.swap u u') z C).names :=
        not_mem_unr1 (not_mem_sub (P' := .nil) (C' := C) hy
          (fun p hm => h.symm.subset (List.mem_cons_of_mem _ hm)) (ne_names hy).2.2) hu'y
      by_cases hxx : x' = x
      · subst hxx
        obtain rfl := lin_unique w hxD hx'Ξ
        have hΔ : Δ.Perm Δ₀ := (List.perm_cons _).1 (h.symm.trans hp)
        rw [show (Label.bout x' y).swap u' x' = .bout u' y by
          simp [Label.swap, tr_right, tr_of_ne (Ne.symm hu'y) hyx']] at t₁
        obtain ⟨d''⟩ := copy_lemma d' (List.mem_cons_self ..) t₁ hy'
        obtain ⟨d'''⟩ := d''.bangL_swap (Ξ := (y, A') :: (x', !A') :: Δ₀) (P' := R) (x := x')
          (by pc [hΔ]) (nodup_cons2 hp w hy)
        rw [swap_swap] at d'''
        exact .inr ⟨A', rfl, ⟨d'''⟩⟩
      · obtain ⟨Δ₂, hΔ, hΔ₀⟩ := perm_cons_cons_ne (h.symm.trans hp)
          (fun e => hxx (congrArg Prod.fst e))
        have hu'x : u' ≠ x := by
          rcases hu'n with hu'n | e
          · exact fun e => hu'n (e ▸ mem_names_lin hxD)
          · rw [e]; exact hxx
        rw [show (Label.bout x y).swap u' x' = .bout x y by
          simp [Label.swap, tr_of_ne (Ne.symm hu'x) (Ne.symm hxx),
            tr_of_ne (Ne.symm hu'y) hyx']] at t₁
        have hsubc : ∀ p ∈ Δc ++ Δ₂, p ∈ Ξc := by
          intro p hm
          rcases List.mem_append.1 hm with hm | hm
          · exact hΞc.symm.subset (List.mem_append_left _ hm)
          · exact hΞc.symm.subset (List.mem_append_right _
              (hΔ₀.symm.subset (List.mem_cons_of_mem _ hm)))
        have hnd' : (PJ.mk ((u', A') :: Γ) (Δc ++ Δ₂) Pc z C).names.Nodup := by
          rcases hu'c with hu'c | e
          · nd [hnc] [hΞc, hΔ₀] [hu'c] [u', z]
          · subst e; nd [hnc] [hΞc, hΔ₀] [] [u', z]
        rcases ih d' (by omega) hΔ t₁ hy' Δc Pc (Δc ++ Δ₂) (List.Perm.refl _) hnd'
            (not_mem_unr1 (not_mem_sub (P' := Pc) (C' := C) hxc hsubc (ne_names hxc).2.2) hu'x)
            (not_mem_unr1 (not_mem_sub (P' := Pc) (C' := C) hyc hsubc (ne_names hyc).2.2) hu'y)
          with ⟨A, B, rfl, k⟩ | ⟨A, rfl, ⟨d''⟩⟩
        · refine .inl ⟨A, B, rfl, fun hP => ?_⟩
          obtain ⟨tP⟩ := hP
          have hx'P : x' ∉ (PJ.mk Γ ((y, A) :: Δc) Pc x B).names :=
            not_mem_cont hnc hΞc (hΔ₀.symm.subset (List.mem_cons_self ..))
              (fun e => hyx' (List.mem_singleton.1 e).symm) (fun e => hxx (List.mem_singleton.1 e))
          have hu'P : u' ∉ (PJ.mk Γ ((y, A) :: Δc) Pc x B).names := by
            rcases hu'c with hu'c | e
            · exact not_mem_sub1 hu'c (fun p hm => hΞc.symm.subset (List.mem_append_left _ hm))
                (Ne.symm hu'x) (Ne.symm hu'y)
            · rw [e]; exact hx'P
          obtain ⟨tPw⟩ := tP.weaken hu'P A'
          obtain ⟨T⟩ := k ⟨tPw⟩
          obtain ⟨T'⟩ := T.bangL_swap (Ξ := Ξc) (P' := Pc) (x := x') (by pc [hΞc, hΔ₀])
            (nd_re hnc)
          refine ⟨.equiv ?_ T'⟩
          simp only [Proc.swap]
          rw [tr_of_ne (Ne.symm hu'x) (Ne.symm hxx), tr_of_ne (Ne.symm hu'y) hyx', swap_swap]
          refine .nu x (.nu y (.par (.alpha ?_) (.refl _)))
          rcases hu'c with hu'c | e
          · exact swap_fresh (fun hm => hu'P (tP.fn_names hm)) (fun hm => hx'P (tP.fn_names hm))
          · rw [e, swap_self]; exact .refl _
        · obtain ⟨d'''⟩ := d''.bangL_swap (Ξ := (y, A) :: (x, !A) :: Δ₀) (P' := R) (x := x')
            (by pc [hΔ₀]) (nodup_cons2 hp w hy)
          rw [swap_swap] at d'''
          exact .inr ⟨A, rfl, ⟨d'''⟩⟩
    | @bangR Γ Q x' y' A' w d => exact absurd (perm_nil_eq' hp.symm) (List.cons_ne_nil _ _)
    | @plusL Γ Ξ P Q z C x' A' B' Δ h w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
    | @withL₂ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, -⟩ := t'.inr_inv; cases e
    | @withR Γ Ξ P Q x' A' B' w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
    | @withL₁ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, -⟩ := t'.inl_inv; cases e
    | @plusR₁ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, -⟩ := t'.inl_inv; cases e
    | @plusR₂ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, -⟩ := t'.inr_inv; cases e
    | @equiv Γ Δ P Q z C e d =>
      simp only [Typ.size] at hs
      obtain ⟨R', t₁, eR⟩ := Trans.of_scong e t'
      rcases ih d (by omega) hp t₁ hy Δc Pc Ξc hΞc hnc hxc hyc with
        ⟨A, B, eD, k⟩ | ⟨A, eD, ⟨d'⟩⟩
      · refine .inl ⟨A, B, eD, fun hP => ?_⟩
        obtain ⟨T⟩ := k hP
        exact ⟨.equiv (.nu x (.nu y (.par (.refl _) eR.symm))) T⟩
      · exact .inr ⟨A, eD, ⟨.equiv eR.symm d'⟩⟩

/-- **The client halves of the `⊸` and `!` cases** (CPT Lemmas A.4 and
A.8). -/
theorem cli_bout : CliBoutStmt := by
  intro j t x D Δ₀ y R hp t' hy
  obtain ⟨Γ, Ξ, P, z, C⟩ := j
  have hw := t.nodup
  have hx0 : x ∉ (PJ.mk Γ Δ₀ .nil z C).names := by nm (x) [hw] [hp] [] [z]
  have hy0 : y ∉ (PJ.mk Γ Δ₀ .nil z C).names := by nm (y) [] [hp] [hy] [z]
  rcases cli_bout_aux _ t (Nat.le_refl _) hp t' hy [] .nil Δ₀ (List.Perm.refl _)
      (by nd [hw] [hp] [] [z]) hx0 hy0 with ⟨A, B, rfl, -⟩ | ⟨A, rfl, d⟩
  · refine .inl ⟨A, B, rfl, fun Δ₁ Pc Ξc h1 h2 h3 h4 h5 => ?_⟩
    rcases cli_bout_aux _ t (Nat.le_refl _) hp t' hy Δ₁ Pc Ξc h1 h2 h3 h4 with
      ⟨A', B', e, k⟩ | ⟨A', e, -⟩
    · injection e with e1 e2
      subst e1 e2
      exact k h5
    · cases e
  · exact .inr ⟨A, rfl, d⟩

/-! ## G3 -/

/-- **G3, subject reduction** (CPT Thm 4.4, Thm A.1): a typed process that
reduces reduces to a process of the same typing. -/
theorem subjectReduction : SubjectReduction :=
  subjectReduction_of prov_bout prov_bang cli_bout

end PiDILL

#axioms_within_file [propext, Quot.sound]
