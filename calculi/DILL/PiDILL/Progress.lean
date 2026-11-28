/-
G4, progress (CPT Thm 4.5, through Lemma 4.3, Lemmas A.11, A.12 and
Thm A.2): a live process typed in the empty context at `1` reduces.
`pg_claim` gives it a `τ`-transition, a visible action on a name other
than the one it provides, or the action its type promises on that name;
in the empty context at `1` only the first is possible, and a
`τ`-transition gives a reduction (`pg_tau_red`).  Brief 2-3.  Theory file:
it ends with its bound on axioms.
-/
import PiDILL.ProgressLemmas
import PiDILL.Continuation

namespace PiDILL

open DILL Proc

/-- `C` is `!D` for some `D`. -/
def pg_isBang : Form → Bool
  | .bang _ => true
  | _ => false

theorem pg_sub_cons {v : Name} {l m : List Name} : ∀ n ∈ v :: l, n ∈ v :: (l ++ m) := by
  intro n hn
  rcases List.mem_cons.1 hn with e | hn
  · exact e ▸ List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hn)

theorem pg_sub_cons' {v : Name} {l : List Name} : ∀ n ∈ v :: l, n ∈ v :: l := fun _ h => h

theorem pg_claim : ∀ (n : Nat) {j : PJ} (t : Typ j), t.size ≤ n →
    (pg_guard j.proc = true ∨ j.goal ≠ 𝟏) → ∀ L, pg_ok j.proc j.chan j.goal L := by
  intro n
  induction n with
  | zero => intro j t hs; exact absurd t.size_pos (by omega)
  | succ n ih =>
    intro j t hs hpre L
    cases t with
    | @oneL Γ Ξ P z C x' Δ h w d =>
      simp only [Typ.size] at hs
      exact ih d (by omega) hpre L
    | oneR w => simp [pg_guard] at hpre
    | @tensorL Γ Ξ P z C x' y' A' B' Δ h w d =>
      obtain ⟨b, hb, Q, tQ⟩ := pg_inp_any x' y' P L
      have hx := lin_ne_chan w (h.symm.subset (List.mem_cons_self ..))
      exact .inr (.inl ⟨_, Q, tQ, (by intro e; cases e), fun e => hx (Option.some.inj e),
        by simpa [pg_obj] using hb⟩)
    | @tensorR Γ Ξ P₁ P₂ x y₀ A' B' Δ₁ Δ₂ h w fr d₁ d₂ =>
      exact .inr (.inr (pg_bout_any x y₀ _ (fun e => fr (e ▸ mem_names_chan)) L))
    | @lolliL Γ Ξ P Q z C x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      have hx'Ξ : (x', A' ⊸ B') ∈ Ξ := h.symm.subset (List.mem_cons_self ..)
      obtain ⟨b, hb, R, tR⟩ := pg_bout_any x' y' (P ∣ Q)
        (fun e => fr (e ▸ mem_names_lin hx'Ξ)) L
      have hx := lin_ne_chan w hx'Ξ
      exact .inr (.inl ⟨_, R, tR, (by intro e; cases e), fun e => hx (Option.some.inj e),
        by simpa [pg_obj] using hb⟩)
    | @lolliR Γ Ξ P x' y' A' B' w d =>
      exact .inr (.inr (pg_inp_any x' y' P L))
    | @cut Γ Ξ P₁ P₂ z C x₀ A₀ Δ₁ Δ₂ h w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      obtain ⟨v, -, hvn, hvfn⟩ := fresh_cut L (Γ := Γ) (Ξ := Ξ) (P₁ := P₁) (P₂ := P₂)
        (x₀ := x₀) (z := z) (C := C)
      obtain ⟨d₁', d₂', s₁, s₂⟩ := cut_rename d₁ d₂ h fr hvn
      have hα : Alpha (.nu x₀ (P₁ ∣ P₂)) (.nu v (P₁.swap x₀ v ∣ P₂.swap x₀ v)) :=
        .nu_rn x₀ v _ hvfn
      refine pg_ok_scong (.alpha hα) ?_
      have hvz : v ≠ z := fun e => hvn (e ▸ mem_names_chan)
      have hsub₁ : ∀ p ∈ Δ₁, p ∈ Ξ := fun p hm => h.symm.subset (List.mem_append_left _ hm)
      have hz1 : z ∉ (P₁.swap x₀ v).fn := fun hm =>
        chan_not_mem_cut hsub₁ w hvn (d₁'.fn_names hm)
      have hg : pg_guard (P₁.swap x₀ v) = true ∨ pg_guard (P₂.swap x₀ v) = true ∨ C ≠ 𝟏 := by
        rcases hpre with hg | hg
        · have := (pg_guard_alpha hα).symm.trans hg
          simp only [pg_guard, Bool.or_eq_true] at this
          exact this.elim .inl (fun h => .inr (.inl h))
        · exact .inr (.inr hg)
      -- the actions of the provider side that the composite has
      have lift1 : ∀ L₁ : List Name, (∀ n ∈ v :: ((P₂.swap x₀ v).fn ++ L), n ∈ L₁) →
          ((∃ Q, Trans (P₁.swap x₀ v) .tau Q) ∨ pg_vis (P₁.swap x₀ v) v L₁) →
          pg_ok (.nu v (P₁.swap x₀ v ∣ P₂.swap x₀ v)) z C L := by
        intro L₁ hL₁ k
        have hL' : ∀ n ∈ v :: (P₂.swap x₀ v).fn, n ∈ L₁ := fun n hn => hL₁ n (pg_sub_cons n hn)
        rcases k with ⟨Q, tQ⟩ | ⟨α, Q, tQ, h1, h2, h3⟩
        · exact .inl ⟨_, pg_liftL (L := L₁) tQ (by simp [Label.subj]) (by simp [pg_obj]) hL'⟩
        · exact .inr (.inl ⟨α, _, pg_liftL tQ h2 h3 hL', h1, fun e => hz1 (tQ.subj_fn e),
            fun n hn hm => h3 n hn (hL₁ n (List.mem_cons_of_mem _ (List.mem_append_right _ hm)))⟩)
      have key : pg_guard (P₂.swap x₀ v) = false → pg_guard (P₁.swap x₀ v) = true →
          pg_ok (.nu v (P₁.swap x₀ v ∣ P₂.swap x₀ v)) z C L := by
        intro hg2 hg1
        rcases ih d₁' (by omega) (.inl hg1) (v :: ((P₂.swap x₀ v).fn ++ L)) with k | k | hp
        · exact lift1 _ pg_sub_cons' (.inl k)
        · exact lift1 _ pg_sub_cons' (.inr k)
        · have hG : pg_nt A₀ = true → False := fun hn =>
            absurd (hg2.symm.trans (pg_guard_lin d₂' (v, A₀) (List.mem_cons_self ..) hn))
              (by decide)
          cases A₀ with
          | one => exact hp.elim
          | tensor A B => exact (hG rfl).elim
          | lolli A B => exact (hG rfl).elim
          | wth A B => exact (hG rfl).elim
          | plus A B => exact (hG rfl).elim
          | bang A => exact absurd (hg1.symm.trans hp.2) (by decide)
          | atom _ => exact hp.elim
          | top => exact hp.elim
          | zero => exact hp.elim
      by_cases hg2 : pg_guard (P₂.swap x₀ v) = true ∨ C ≠ 𝟏
      · let L₂ : List Name := v :: (((P₁.swap x₀ v).fn ++ L) ++
          ((PJ.mk Γ ((v, A₀) :: Δ₂) (P₂.swap x₀ v) z C).names ++
            (PJ.mk Γ Δ₁ (P₁.swap x₀ v) v A₀).names))
        have hL₂ : ∀ n ∈ v :: ((P₁.swap x₀ v).fn ++ L), n ∈ L₂ := pg_sub_cons
        have hL₂' : ∀ n ∈ v :: (P₁.swap x₀ v).fn, n ∈ L₂ := fun n hn => by
          rcases List.mem_cons.1 hn with e | hn
          · exact e ▸ List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hn))
        rcases ih d₂' (by omega) hg2 L₂ with ⟨Q, tQ⟩ | ⟨α, Q, tQ, h1, h2, h3⟩ | hp
        · exact .inl ⟨_, pg_liftR (L := L₂) tQ (by simp [Label.subj]) (by simp [pg_obj]) hL₂'⟩
        · by_cases hsv : α.subj = some v
          · -- the client side acts on the cut name: synchronise
            have hn₂ : ∀ b ∈ pg_obj α, b ∉ (PJ.mk Γ ((v, A₀) :: Δ₂) (P₂.swap x₀ v) z C).names :=
              fun b hb hm => h3 b hb (List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_append_left _ hm)))
            have hn₁ : ∀ b ∈ pg_obj α, b ∉ (P₁.swap x₀ v).fn := fun b hb hm => h3 b hb
              (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hm)))
            have hnv : ∀ b ∈ pg_obj α, b ≠ v := fun b hb e => h3 b hb (e ▸ List.mem_cons_self ..)
            have hres : v ∉ Label.tau.names := by simp [Label.names]
            cases α with
            | tau => exact absurd rfl h1
            | out a b => exact absurd rfl ((d₂'.label tQ).1 a b)
            | inp a b =>
              obtain rfl : v = a := (Option.some.inj hsv).symm
              have hb₂ := hn₂ b (by simp [pg_obj])
              have hb₁ := hn₁ b (by simp [pg_obj])
              have hbv := hnv b (by simp [pg_obj])
              obtain ⟨A, B, rfl, -⟩ := cli_inp d₂' (List.Perm.refl _) tQ hb₂
              rcases ih d₁' (by omega) (.inr (by intro e; cases e))
                  (v :: ((P₂.swap x₀ v).fn ++ L) ++ (b :: (P₁.swap x₀ v).fn)) with
                k | k | ⟨y, hy, Q₁, t₁⟩
              · exact lift1 (v :: ((P₂.swap x₀ v).fn ++ L) ++ (b :: (P₁.swap x₀ v).fn)) (fun n hn => List.mem_append_left _ hn) (.inl k)
              · exact lift1 (v :: ((P₂.swap x₀ v).fn ++ L) ++ (b :: (P₁.swap x₀ v).fn)) (fun n hn => List.mem_append_left _ hn) (.inr k)
              · have hy1 : y ∉ (P₁.swap x₀ v).fn := fun hm => hy (by simp [hm])
                have hyv : v ≠ y := fun e => hy (by simp [e])
                have t₁' := t₁.swap_fresh hy1 hb₁
                rw [show (Label.bout v y).swap y b = .bout v b by
                  simp [Label.swap, tr_left, pg_tr_ne hyv (Ne.symm hbv)]] at t₁'
                exact .inl ⟨_, Trans.res v (Trans.closeL t₁' tQ
                  (fun hm => hb₂ (d₂'.fn_names hm))) hres⟩
            | bout a b =>
              obtain rfl : v = a := (Option.some.inj hsv).symm
              have hb₂ := hn₂ b (by simp [pg_obj])
              have hb₁ := hn₁ b (by simp [pg_obj])
              have hbv := hnv b (by simp [pg_obj])
              have fin : ∀ y, y ∉ (v :: ((P₂.swap x₀ v).fn ++ L) ++ (b :: (P₁.swap x₀ v).fn)) →
                  pg_act (P₁.swap x₀ v) (.inp v y) →
                  pg_ok (.nu v (P₁.swap x₀ v ∣ P₂.swap x₀ v)) z C L := by
                intro y hy ⟨Q₁, t₁⟩
                have hy1 : y ∉ (P₁.swap x₀ v).fn := fun hm => hy (by simp [hm])
                have hyv : v ≠ y := fun e => hy (by simp [e])
                have t₁' := t₁.swap_fresh hy1 hb₁
                rw [show (Label.inp v y).swap y b = .inp v b by
                  simp [Label.swap, tr_left, pg_tr_ne hyv (Ne.symm hbv)]] at t₁'
                exact .inl ⟨_, Trans.res v (Trans.closeR t₁' tQ hb₁) hres⟩
              rcases cli_bout d₂' (List.Perm.refl _) tQ hb₂ with ⟨A, B, rfl, -⟩ | ⟨A, rfl, -⟩
              · rcases ih d₁' (by omega) (.inr (by intro e; cases e))
                    (v :: ((P₂.swap x₀ v).fn ++ L) ++ (b :: (P₁.swap x₀ v).fn)) with
                  k | k | ⟨y, hy, a⟩
                · exact lift1 (v :: ((P₂.swap x₀ v).fn ++ L) ++ (b :: (P₁.swap x₀ v).fn)) (fun n hn => List.mem_append_left _ hn) (.inl k)
                · exact lift1 (v :: ((P₂.swap x₀ v).fn ++ L) ++ (b :: (P₁.swap x₀ v).fn)) (fun n hn => List.mem_append_left _ hn) (.inr k)
                · exact fin y hy a
              · rcases ih d₁' (by omega) (.inr (by intro e; cases e))
                    (v :: ((P₂.swap x₀ v).fn ++ L) ++ (b :: (P₁.swap x₀ v).fn)) with
                  k | k | ⟨⟨y, hy, a⟩, -⟩
                · exact lift1 (v :: ((P₂.swap x₀ v).fn ++ L) ++ (b :: (P₁.swap x₀ v).fn)) (fun n hn => List.mem_append_left _ hn) (.inl k)
                · exact lift1 (v :: ((P₂.swap x₀ v).fn ++ L) ++ (b :: (P₁.swap x₀ v).fn)) (fun n hn => List.mem_append_left _ hn) (.inr k)
                · exact fin y hy a
            | sel a l =>
              obtain rfl : v = a := (Option.some.inj hsv).symm
              obtain ⟨A, B, rfl, -⟩ := cli_sel d₂' (List.Perm.refl _) tQ
              rcases ih d₁' (by omega) (.inr (by intro e; cases e))
                  (v :: ((P₂.swap x₀ v).fn ++ L)) with k | k | hp
              · exact lift1 _ pg_sub_cons' (.inl k)
              · exact lift1 _ pg_sub_cons' (.inr k)
              · obtain ⟨Q₁, t₁⟩ := hp l
                exact .inl ⟨_, Trans.res v (Trans.com t₁ tQ (.bra_sel v l)) hres⟩
            | bra a l =>
              obtain rfl : v = a := (Option.some.inj hsv).symm
              obtain ⟨A, B, rfl, -⟩ := cli_bra d₂' (List.Perm.refl _) tQ
              rcases ih d₁' (by omega) (.inr (by intro e; cases e))
                  (v :: ((P₂.swap x₀ v).fn ++ L)) with k | k | ⟨l', Q₁, t₁⟩
              · exact lift1 _ pg_sub_cons' (.inl k)
              · exact lift1 _ pg_sub_cons' (.inr k)
              · obtain ⟨Q₂, t₂⟩ := pg_bra_any tQ l'
                exact .inl ⟨_, Trans.res v (Trans.com t₁ t₂ (.sel_bra v l')) hres⟩
          · exact .inr (.inl ⟨α, _, pg_liftR tQ hsv h3 hL₂', h1, h2,
              fun n hn hm => h3 n hn (hL₂ n (List.mem_cons_of_mem _ (List.mem_append_right _ hm)))⟩)
        · cases hbang : pg_isBang C
          · exact .inr (.inr (pg_prov_liftR hvz
              (fun D e => by subst e; simp [pg_isBang] at hbang) hL₂ hp))
          · obtain ⟨D, rfl⟩ : ∃ D, C = .bang D := by
              cases C <;> simp [pg_isBang] at hbang ⊢
            cases hg1 : pg_guard (P₁.swap x₀ v)
            · exact .inr (.inr (pg_prov_liftR hvz (fun _ _ => hg1) hL₂ hp))
            · exact key hp.2 hg1
      · have hg2' : pg_guard (P₂.swap x₀ v) = false := by
          cases e : pg_guard (P₂.swap x₀ v)
          · rfl
          · exact absurd (.inl e) hg2
        have hg1 : pg_guard (P₁.swap x₀ v) = true := by
          rcases hg with h | h | h
          · exact h
          · exact absurd (.inl h) hg2
          · exact absurd (.inr h) hg2
        exact key hg2' hg1
    | @cutU Γ Ξ P₁ P₂ z C u₀ y₀ A₀ w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      obtain ⟨v, -, hvn, hvfn⟩ := fresh_cutU L (Γ := Γ) (Ξ := Ξ) (P₁ := P₁) (P₂ := P₂)
        (u₀ := u₀) (y₀ := y₀) (z := z) (C := C)
      obtain ⟨d₁', d₂', s₁, s₂⟩ := cutU_rename d₁ d₂ fr hvn
      have hα := alpha_cutU_rename hvfn
      refine pg_ok_scong (.alpha hα) ?_
      have hvz : v ≠ z := fun e => hvn (e ▸ mem_names_chan)
      have hpre₂ : pg_guard (P₂.swap u₀ v) = true ∨ C ≠ 𝟏 := hpre.imp_left (fun hg => by
        have := (pg_guard_alpha hα).symm.trans hg
        simpa [pg_guard] using this)
      let X : Proc := .rep v (tr u₀ v y₀) (P₁.swap u₀ v)
      have hL₂ : ∀ n ∈ v :: (X.fn ++ L), n ∈ v :: (X.fn ++ L) := fun _ h => h
      have hL₂' : ∀ n ∈ v :: X.fn, n ∈ v :: (X.fn ++ L) := pg_sub_cons
      rcases ih d₂' (by omega) hpre₂ (v :: (X.fn ++ L)) with ⟨Q, tQ⟩ | ⟨α, Q, tQ, h1, h2, h3⟩ | hp
      · exact .inl ⟨_, pg_liftR tQ (by simp [Label.subj]) (by simp [pg_obj]) hL₂'⟩
      · by_cases hsv : α.subj = some v
        · obtain ⟨b, rfl⟩ := (d₂'.label tQ).2 v A₀ hsv (List.mem_cons_self ..)
          have hbX : b ∉ X.fn := fun hm =>
            h3 b (by simp [pg_obj]) (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
          obtain ⟨Q₁, tX⟩ := pg_rep_inp v (tr u₀ v y₀) (P₁.swap u₀ v) b
          exact .inl ⟨_, Trans.res v (Trans.closeR tX tQ hbX) (by simp [Label.names])⟩
        · exact .inr (.inl ⟨α, _, pg_liftR tQ hsv h3 hL₂', h1, h2,
            fun n hn hm => h3 n hn (List.mem_cons_of_mem _ (List.mem_append_right _ hm))⟩)
      · exact .inr (.inr (pg_prov_liftR hvz (fun _ _ => rfl) hL₂ hp))
    | @copy Γ Ξ P z C u y' A' hΓ w fr d =>
      obtain ⟨b, hb, R, tR⟩ := pg_bout_any u y' P (fun e => fr (e ▸ mem_names_unr hΓ)) L
      have hu := unr_ne_chan w hΓ
      exact .inr (.inl ⟨_, R, tR, (by intro e; cases e), fun e => hu (Option.some.inj e),
        by simpa [pg_obj] using hb⟩)
    | @bangL Γ Ξ P P' z C x' u A' Δ h hb hr w d =>
      simp only [Typ.size] at hs
      subst hr
      by_cases hxu : x' = u
      · subst hxu
        have e := rename_same x' P
        show pg_ok (P.rename x' x') z C L
        rw [e]
        exact ih d (by omega) (hpre.imp_left (fun hg => by rw [← e]; exact hg)) L
      · have hf := (bangL_hf h w d).resolve_right hxu
        have hα := rename_alpha_swap (z := u) hf hb
        have hzu : z ≠ u := (unr_ne_chan d.nodup (List.mem_cons_self ..)).symm
        have hzx : z ≠ x' := (lin_ne_chan w (h.symm.subset (List.mem_cons_self ..))).symm
        have k := ih d (by omega) (hpre.imp_left (fun hg => by
          have := (pg_guard_alpha hα).symm.trans hg
          rwa [pg_guard_swap] at this)) (u :: x' :: L)
        exact pg_ok_mono (fun n hn => by simp [hn])
          (pg_ok_scong (.alpha hα) (pg_ok_swap (by simp) (by simp) hzu hzx k))
    | @bangR Γ Q₀ x y₀ A' w d =>
      obtain ⟨b, hb⟩ := pg_fresh L
      exact .inr (.inr ⟨⟨b, hb, pg_rep_inp _ _ _ _⟩, rfl⟩)
    | @plusL Γ Ξ P Q z C x' A' B' Δ h w d₁ d₂ =>
      have hx := lin_ne_chan w (h.symm.subset (List.mem_cons_self ..))
      exact .inr (.inl ⟨_, _, (TransR.caseL x' P Q).toTrans, (by intro e; cases e),
        fun e => hx (Option.some.inj e), by simp [pg_obj]⟩)
    | @withL₂ Γ Ξ P z C x' A' B' Δ h w d =>
      have hx := lin_ne_chan w (h.symm.subset (List.mem_cons_self ..))
      exact .inr (.inl ⟨_, _, (TransR.inr x' P).toTrans, (by intro e; cases e),
        fun e => hx (Option.some.inj e), by simp [pg_obj]⟩)
    | @withR Γ Ξ P Q x' A' B' w d₁ d₂ =>
      refine .inr (.inr fun l => ?_)
      cases l
      · exact ⟨_, (TransR.caseR x' P Q).toTrans⟩
      · exact ⟨_, (TransR.caseL x' P Q).toTrans⟩
    | @withL₁ Γ Ξ P z C x' A' B' Δ h w d =>
      have hx := lin_ne_chan w (h.symm.subset (List.mem_cons_self ..))
      exact .inr (.inl ⟨_, _, (TransR.inl x' P).toTrans, (by intro e; cases e),
        fun e => hx (Option.some.inj e), by simp [pg_obj]⟩)
    | @plusR₁ Γ Ξ P x' A' B' w d =>
      exact .inr (.inr ⟨true, _, (TransR.inl x' P).toTrans⟩)
    | @plusR₂ Γ Ξ P x' A' B' w d =>
      exact .inr (.inr ⟨false, _, (TransR.inr x' P).toTrans⟩)
    | @equiv Γ Δ P Q z C e d =>
      simp only [Typ.size] at hs
      exact pg_ok_scong e.symm
        (ih d (by omega) (hpre.imp_left (fun hg => (pg_guard_scong e).trans hg)) L)

/-- **G4, progress** (CPT Thm 4.5): a live process typed in the empty
context at `1` reduces. -/
theorem progress : Progress := by
  intro P x ⟨t⟩ hl
  rcases pg_claim _ t (Nat.le_refl _) (.inl (pg_live_guard hl)) [] with
    ⟨Q, tQ⟩ | ⟨α, Q, tQ, h1, h2, -⟩ | hp
  · exact pg_tau_red tQ
  · exfalso
    cases hα : α.subj with
    | none => cases α <;> simp_all [Label.subj]
    | some a =>
      have ha := t.fn_names (tQ.subj_fn hα)
      simp [PJ.names] at ha
      subst ha
      exact h2 hα
  · exact hp.elim

end PiDILL

#axioms_within_file [propext, Quot.sound]
