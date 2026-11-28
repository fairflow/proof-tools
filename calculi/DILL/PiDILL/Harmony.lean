/-
CPT Prop. 2.5 (p. 5), the parts G3 needs: transitions transfer along `≡`
(2.5.1, `scong_tt`), and every reduction is a `τ`-transition followed by
`≡` (the direction "only if" of 2.5.2, `red_trans`).  Towards G3
(`SubjectReduction`), brief 2-2.  Theory file: it ends with its bound on
axioms.
-/
import PiDILL.LTS

namespace PiDILL

open DILL Proc

theorem fresh_for (l : List Name) : ∃ v, v ∉ l := ⟨_, fresh_not_mem l⟩

/-- The transitions of `P` are, up to `≡` on the target, transitions of
`P'`. -/
def TT (P P' : Proc) : Prop := ∀ α R, Trans P α R → ∃ R', Trans P' α R' ∧ R ≡ₛ R'

theorem TT.refl (P : Proc) : TT P P := fun _ R t => ⟨R, t, .refl _⟩

theorem TT.trans {P Q R : Proc} (h₁ : TT P Q) (h₂ : TT Q R) : TT P R := fun α S t =>
  let ⟨S₁, t₁, e₁⟩ := h₁ α S t; let ⟨S₂, t₂, e₂⟩ := h₂ α S₁ t₁; ⟨S₂, t₂, e₁.trans e₂⟩

theorem TT.of_alpha {P P' : Proc} (h : Alpha P P') : TT P P' := fun _ R t =>
  ⟨R, Trans.of_alpha h.symm t, .refl _⟩

/-- `(νy)P`, when `y` is not in the label: of `P`, or a bound output of
`y` renamed. -/
theorem Trans.nu_inv2 {y : Name} {P R : Proc} {α : Label} (t : Trans (.nu y P) α R)
    (hy : y ∉ α.names) :
    (∃ R₀, Trans P α R₀ ∧ Alpha R (.nu y R₀)) ∨
    (∃ a w R₀, α = .bout a w ∧ Trans P (.out a y) R₀ ∧ R = R₀.swap y w ∧ a ≠ y ∧
      w ∉ (Proc.nu y P).fn) := by
  rcases t.nu_inv [] with ⟨v, R₁, -, hvα, hvy, hvP, t1, hR⟩ | ⟨x, w, R₁, e, hxy, hw, t1, hR⟩
  · rw [Label.swap_of_not_mem hy hvα] at t1
    refine .inl ⟨R₁, t1, hR.trans (.symm (.nu_rn y v R₁ ?_))⟩
    intro hm
    rcases t1.fn_sub v (mem_fn_nu.1 hm).1 with h | h
    · exact hvP h
    · exact hvα h
  · exact .inr ⟨x, w, R₁, e, t1, hR, hxy, hw⟩

/-- The bound name of a communication renamed to a fresh one. -/
theorem close_freshL {P P' Q Q' : Proc} {a y y' : Name} (t₁ : Trans P (.bout a y) P')
    (t₂ : Trans Q (.inp a y) Q') (hy : y ∉ Q.fn) (h₁ : y' ∉ P.fn) (h₂ : y' ∉ Q.fn) :
    Trans P (.bout a y') (P'.swap y y') ∧ Trans Q (.inp a y') (Q'.swap y y') ∧
    Alpha (.nu y (.par P' Q')) (.nu y' (.par (P'.swap y y') (Q'.swap y y'))) := by
  have hyP : y ∉ P.fn := t₁.label_fn.2 y (by simp [Label.bn])
  have haP : a ∈ P.fn := t₁.label_fn.1 a (by simp [Label.fnames])
  have ha1 : a ≠ y := fun e => hyP (e ▸ haP)
  have ha2 : a ≠ y' := fun e => h₁ (e ▸ haP)
  have e1 : (Label.bout a y).swap y y' = .bout a y' := by
    simp [Label.swap, tr_left, tr_of_ne ha1 ha2]
  have e2 : (Label.inp a y).swap y y' = .inp a y' := by
    simp [Label.swap, tr_left, tr_of_ne ha1 ha2]
  refine ⟨e1 ▸ t₁.swap_fresh hyP h₁, e2 ▸ t₂.swap_fresh hy h₂, .nu_rn y y' _ ?_⟩
  intro hm
  obtain ⟨hm, hne⟩ := mem_fn_nu.1 hm
  simp only [fn, List.mem_append] at hm
  rcases hm with hm | hm
  · rcases t₁.fn_sub y' hm with h | h
    · exact h₁ h
    · simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact ha2 h.symm
      · exact hne h
  · rcases t₂.fn_sub y' hm with h | h
    · exact h₂ h
    · simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact ha2 h.symm
      · exact hne h

theorem close_freshR {P P' Q Q' : Proc} {a y y' : Name} (t₁ : Trans P (.inp a y) P')
    (t₂ : Trans Q (.bout a y) Q') (hy : y ∉ P.fn) (h₁ : y' ∉ P.fn) (h₂ : y' ∉ Q.fn) :
    Trans P (.inp a y') (P'.swap y y') ∧ Trans Q (.bout a y') (Q'.swap y y') ∧
    Alpha (.nu y (.par P' Q')) (.nu y' (.par (P'.swap y y') (Q'.swap y y'))) := by
  have hyQ : y ∉ Q.fn := t₂.label_fn.2 y (by simp [Label.bn])
  have haQ : a ∈ Q.fn := t₂.label_fn.1 a (by simp [Label.fnames])
  have ha1 : a ≠ y := fun e => hyQ (e ▸ haQ)
  have ha2 : a ≠ y' := fun e => h₂ (e ▸ haQ)
  have e1 : (Label.bout a y).swap y y' = .bout a y' := by
    simp [Label.swap, tr_left, tr_of_ne ha1 ha2]
  have e2 : (Label.inp a y).swap y y' = .inp a y' := by
    simp [Label.swap, tr_left, tr_of_ne ha1 ha2]
  refine ⟨e2 ▸ t₁.swap_fresh hy h₁, e1 ▸ t₂.swap_fresh hyQ h₂, .nu_rn y y' _ ?_⟩
  intro hm
  obtain ⟨hm, hne⟩ := mem_fn_nu.1 hm
  simp only [fn, List.mem_append] at hm
  rcases hm with hm | hm
  · rcases t₁.fn_sub y' hm with h | h
    · exact h₁ h
    · simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact ha2 h.symm
      · exact hne h
  · rcases t₂.fn_sub y' hm with h | h
    · exact h₂ h
    · simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact ha2 h.symm
      · exact hne h

theorem nu_par_r {y : Name} {A R : Proc} (h : y ∉ R.fn) :
    Proc.nu y (.par A R) ≡ₛ .par (.nu y A) R :=
  .trans (.nu y (.par_comm A R)) (.trans (.symm (.nu_par y R A h)) (.par_comm R _))

/-! ## The axioms of `≡`, one by one -/

theorem tt_par_nil (P : Proc) : TT (.par P .nil) P := by
  intro α R t
  rcases t.par_inv with ⟨P', Q₀, t', -, hQ, rfl⟩ | ⟨_, _, t', -⟩ | ⟨_, _, _, _, -, -, t', -⟩ |
    ⟨_, _, _, _, -, -, t', -⟩ | ⟨_, _, _, _, -, -, t', -⟩
  · rw [alpha_nil_inv hQ]; exact ⟨P', t', .par_nil _⟩
  all_goals exact t'.nil_inv.elim

theorem tt_par_nil' (P : Proc) : TT P (.par P .nil) := fun _ R t =>
  ⟨_, t.parL .nil (by simp [fn]), .symm (.par_nil _)⟩

theorem tt_par_comm (P Q : Proc) : TT (.par P Q) (.par Q P) := by
  intro α R t
  rcases t.par_inv with ⟨P', Q₀, t', hb, hQ, rfl⟩ | ⟨P₀, Q', t', hb, hP, rfl⟩ |
    ⟨β, γ, P', Q', rfl, t₁, t₂, s, rfl⟩ | ⟨x, y, P', Q', rfl, t₁, t₂, hy, rfl⟩ |
    ⟨x, y, P', Q', rfl, t₁, t₂, hy, rfl⟩
  · exact ⟨_, t'.parR Q hb, .trans (.par_comm _ _) (.par (.alpha hQ.symm) (.refl _))⟩
  · exact ⟨_, t'.parL P hb, .trans (.par_comm _ _) (.par (.refl _) (.alpha hP.symm))⟩
  · exact ⟨_, t₂.com t₁ s.symm, .par_comm _ _⟩
  · exact ⟨_, t₂.closeR t₁ hy, .nu y (.par_comm _ _)⟩
  · exact ⟨_, t₂.closeL t₁ hy, .nu y (.par_comm _ _)⟩

theorem tt_par_assoc (P Q R : Proc) : TT (.par P (.par Q R)) (.par (.par P Q) R) := by
  intro α S t
  rcases t.par_inv with ⟨P', X, tP, hb, hX, rfl⟩ | ⟨P₀, X, tX, hb, hP, rfl⟩ |
    ⟨β, γ, P', X, rfl, tP, tX, s, rfl⟩ | ⟨a, y, P', X, rfl, tP, tX, hy, rfl⟩ |
    ⟨a, y, P', X, rfl, tP, tX, hy, rfl⟩
  · obtain ⟨Q₀, R₀, rfl, hQ, hR⟩ := alpha_par_inv hX
    have hbQ : ∀ n ∈ α.bn, n ∉ Q.fn := fun n hn hm => hb n hn (by simp [fn, hm])
    have hbR : ∀ n ∈ α.bn, n ∉ R.fn := fun n hn hm => hb n hn (by simp [fn, hm])
    exact ⟨_, (tP.parL Q hbQ).parL R hbR,
      .trans (.par (.refl _) (.par (.alpha hQ.symm) (.alpha hR.symm))) (.par_assoc _ _ _)⟩
  · rcases tX.par_inv with ⟨Q', R₀, tQ, hb2, hR, rfl⟩ | ⟨Q₀, R', tR, hb2, hQ, rfl⟩ |
      ⟨β, γ, Q', R', rfl, tQ, tR, s, rfl⟩ | ⟨a, y, Q', R', rfl, tQ, tR, hy, rfl⟩ |
      ⟨a, y, Q', R', rfl, tQ, tR, hy, rfl⟩
    · exact ⟨_, (tQ.parR P hb).parL R hb2,
        .trans (.par (.alpha hP.symm) (.par (.refl _) (.alpha hR.symm))) (.par_assoc _ _ _)⟩
    · have hbPQ : ∀ n ∈ α.bn, n ∉ (Proc.par P Q).fn := fun n hn hm => by
        simp only [fn, List.mem_append] at hm; exact hm.elim (hb n hn) (hb2 n hn)
      exact ⟨_, tR.parR (.par P Q) hbPQ,
        .trans (.par (.alpha hP.symm) (.par (.alpha hQ.symm) (.refl _))) (.par_assoc _ _ _)⟩
    · exact ⟨_, (tQ.parR P (by rw [s.bn_left]; simp)).com tR s,
        .trans (.par (.alpha hP.symm) (.refl _)) (.par_assoc _ _ _)⟩
    · obtain ⟨y', hy'⟩ := fresh_for (P.fn ++ Q.fn ++ R.fn)
      have h1 : y' ∉ P.fn := fun h => hy' (by simp [h])
      have h2 : y' ∉ Q.fn := fun h => hy' (by simp [h])
      have h3 : y' ∉ R.fn := fun h => hy' (by simp [h])
      obtain ⟨tQ', tR', hA⟩ := close_freshL tQ tR hy h2 h3
      exact ⟨_, (tQ'.parR P (by simpa [Label.bn] using h1)).closeL tR' h3,
        .trans (.par (.alpha hP.symm) (.alpha hA))
          (.trans (.nu_par y' P _ h1) (.nu y' (.par_assoc _ _ _)))⟩
    · obtain ⟨y', hy'⟩ := fresh_for (P.fn ++ Q.fn ++ R.fn)
      have h1 : y' ∉ P.fn := fun h => hy' (by simp [h])
      have h2 : y' ∉ Q.fn := fun h => hy' (by simp [h])
      have h3 : y' ∉ R.fn := fun h => hy' (by simp [h])
      obtain ⟨tQ', tR', hA⟩ := close_freshR tQ tR hy h2 h3
      have h12 : y' ∉ (Proc.par P Q).fn := fun hm => by
        simp only [fn, List.mem_append] at hm; exact hm.elim h1 h2
      exact ⟨_, (tQ'.parR P (by simp [Label.bn])).closeR tR' h12,
        .trans (.par (.alpha hP.symm) (.alpha hA))
          (.trans (.nu_par y' P _ h1) (.nu y' (.par_assoc _ _ _)))⟩
  · rcases tX.par_inv with ⟨Q', R₀, tQ, -, hR, rfl⟩ | ⟨Q₀, R', tR, -, hQ, rfl⟩ |
      ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
    · exact ⟨_, (tP.com tQ s).parL R (by simp [Label.bn]),
        .trans (.par (.refl _) (.par (.refl _) (.alpha hR.symm))) (.par_assoc _ _ _)⟩
    · exact ⟨_, (tP.parL Q (by rw [s.bn_left]; simp)).com tR s,
        .trans (.par (.refl _) (.par (.alpha hQ.symm) (.refl _))) (.par_assoc _ _ _)⟩
    all_goals (subst e; cases s)
  · have hyQ : y ∉ Q.fn := fun h => hy (by simp [fn, h])
    have hyR : y ∉ R.fn := fun h => hy (by simp [fn, h])
    rcases tX.par_inv with ⟨Q', R₀, tQ, -, hR, rfl⟩ | ⟨Q₀, R', tR, -, hQ, rfl⟩ |
      ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
    · exact ⟨_, (tP.closeL tQ hyQ).parL R (by simp [Label.bn]),
        .trans (.nu y (.par (.refl _) (.par (.refl _) (.alpha hR.symm))))
          (.trans (.nu y (.par_assoc _ _ _)) (nu_par_r hyR))⟩
    · exact ⟨_, (tP.parL Q (by simpa [Label.bn] using hyQ)).closeL tR hyR,
        .trans (.nu y (.par (.refl _) (.par (.alpha hQ.symm) (.refl _))))
          (.nu y (.par_assoc _ _ _))⟩
    all_goals cases e
  · rcases tX.par_inv with ⟨Q', R₀, tQ, hb2, hR, rfl⟩ | ⟨Q₀, R', tR, hb2, hQ, rfl⟩ |
      ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
    · have hyR : y ∉ R.fn := hb2 y (by simp [Label.bn])
      exact ⟨_, (tP.closeR tQ hy).parL R (by simp [Label.bn]),
        .trans (.nu y (.par (.refl _) (.par (.refl _) (.alpha hR.symm))))
          (.trans (.nu y (.par_assoc _ _ _)) (nu_par_r hyR))⟩
    · have hyQ : y ∉ Q.fn := hb2 y (by simp [Label.bn])
      have h12 : y ∉ (Proc.par P Q).fn := fun hm => by
        simp only [fn, List.mem_append] at hm; exact hm.elim hy hyQ
      exact ⟨_, (tP.parL Q (by simp [Label.bn])).closeR tR h12,
        .trans (.nu y (.par (.refl _) (.par (.alpha hQ.symm) (.refl _))))
          (.nu y (.par_assoc _ _ _))⟩
    all_goals cases e

theorem tt_par_assoc' (P Q R : Proc) : TT (.par (.par P Q) R) (.par P (.par Q R)) :=
  (tt_par_comm _ _).trans <| (tt_par_assoc R P Q).trans <| (tt_par_comm _ _).trans <|
    (tt_par_assoc Q R P).trans (tt_par_comm _ _)

theorem tt_nu_nil (x : Name) : TT (.nu x .nil) .nil := by
  intro α R t
  rcases t.nu_inv [] with ⟨_, _, -, -, -, -, t1, -⟩ | ⟨_, _, _, -, -, -, t1, -⟩
  · exact t1.nil_inv.elim
  · exact t1.nil_inv.elim

theorem tt_nu_nil' (x : Name) : TT .nil (.nu x .nil) := fun _ _ t => t.nil_inv.elim

/-- (Sν∣) from left to right, when the restricted name is not in the label. -/
theorem core_nu_par {x : Name} {P Q S : Proc} {α : Label} (hx : x ∉ P.fn) (hα : x ∉ α.names)
    (t : Trans (.par P (.nu x Q)) α S) : ∃ S', Trans (.nu x (.par P Q)) α S' ∧ S ≡ₛ S' := by
  rcases t.par_inv with ⟨P', Y, t', hb, hY, rfl⟩ | ⟨P₀, Y, t', hb, hP, rfl⟩ |
    ⟨β, γ, P', Y, rfl, t₁, t₂, s, rfl⟩ | ⟨a, y, P', Y, rfl, t₁, t₂, hy, rfl⟩ |
    ⟨a, y, P', Y, rfl, t₁, t₂, hy, rfl⟩
  · have hbQ : ∀ n ∈ α.bn, n ∉ Q.fn := fun n hn hm =>
      hb n hn (mem_fn_nu.2 ⟨hm, fun e => hα (e ▸ Label.bn_sub hn)⟩)
    have hxP' : x ∉ P'.fn := fun hm => (t'.fn_sub x hm).elim hx hα
    exact ⟨_, (t'.parL Q hbQ).res x hα,
      .trans (.par (.refl _) (.alpha hY.symm)) (.nu_par x P' Q hxP')⟩
  · rcases t'.nu_inv2 hα with ⟨R₀, t₀, hR⟩ | ⟨a, w, R₀, rfl, t₀, rfl, ha, hw⟩
    · exact ⟨_, (t₀.parR P hb).res x hα,
        .trans (.par (.alpha hP.symm) (.alpha hR)) (.nu_par x P R₀ hx)⟩
    · have hwP : w ∉ P.fn := hb w (by simp [Label.bn])
      have haQ : a ∈ (Proc.nu x Q).fn := t'.label_fn.1 a (by simp [Label.fnames])
      have haw : a ≠ w := fun e => hw (e ▸ haQ)
      have hw2 : w ∉ (Proc.nu x (.par P Q)).fn := by
        intro hm; obtain ⟨hm, hne⟩ := mem_fn_nu.1 hm
        simp only [fn, List.mem_append] at hm
        rcases hm with hm | hm
        · exact hwP hm
        · exact hw (mem_fn_nu.2 ⟨hm, hne⟩)
      have t1 := ((t₀.parR P (by simp [Label.bn])).opn x ha).swap_fresh
        (c := x) (d := w) (fun hm => (mem_fn_nu.1 hm).2 rfl) hw2
      simp only [Label.swap, tr_left, tr_of_ne ha haw] at t1
      exact ⟨_, t1, .par (.trans (.alpha hP.symm) (.alpha (swap_fresh hx hwP).symm)) (.refl _)⟩
  · have hxγ : x ∉ γ.names := by
      intro hm
      rcases s.names_sub.2 hm with h | h
      · exact hx (t₁.label_fn.1 x h)
      · exact (mem_fn_nu.1 (t₂.label_fn.1 x h)).2 rfl
    rcases t₂.nu_inv2 hxγ with ⟨R₀, t₀, hR⟩ | ⟨a, w, R₀, rfl, -⟩
    · have hxP' : x ∉ P'.fn := by
        intro hm
        rcases t₁.fn_sub x hm with h | h
        · exact hx h
        · rcases s.names_sub.1 h with h | h
          · exact hx (t₁.label_fn.1 x h)
          · exact (mem_fn_nu.1 (t₂.label_fn.1 x h)).2 rfl
      exact ⟨_, (t₁.com t₀ s).res x (by simp [Label.names]),
        .trans (.par (.refl _) (.alpha hR)) (.nu_par x P' R₀ hxP')⟩
    · cases s
  · obtain ⟨y', hy'⟩ := fresh_for (x :: a :: y :: P.fn ++ Q.fn)
    have h1 : y' ∉ P.fn := fun h => hy' (by simp [h])
    have h2 : y' ∉ Q.fn := fun h => hy' (by simp [h])
    have hxy' : x ≠ y' := fun h => hy' (by simp [h])
    have h2' : y' ∉ (Proc.nu x Q).fn := fun hm => h2 (mem_fn_nu.1 hm).1
    obtain ⟨t₁', t₂', hA⟩ := close_freshL t₁ t₂ hy h1 h2'
    have hxa : x ≠ a := fun e => hx (e ▸ t₁.label_fn.1 a (by simp [Label.fnames]))
    rcases t₂'.nu_inv2 (by simp [Label.names]; exact ⟨hxa, hxy'⟩) with
      ⟨R₀, t₀, hR⟩ | ⟨_, _, _, e, -⟩
    · have hxP'' : x ∉ (P'.swap y y').fn := by
        intro hm
        rcases t₁'.fn_sub x hm with h | h
        · exact hx h
        · simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at h
          exact h.elim hxa hxy'
      exact ⟨_, (t₁'.closeL t₀ h2).res x (by simp [Label.names]),
        .trans (.alpha hA) (.trans (.nu y' (.par (.refl _) (.alpha hR)))
          (.trans (.nu y' (.nu_par x _ R₀ hxP'')) (.nu_nu _ _ _)))⟩
    · cases e
  · obtain ⟨y', hy'⟩ := fresh_for (x :: a :: y :: P.fn ++ Q.fn)
    have h1 : y' ∉ P.fn := fun h => hy' (by simp [h])
    have h2 : y' ∉ Q.fn := fun h => hy' (by simp [h])
    have hxy' : x ≠ y' := fun h => hy' (by simp [h])
    have h2' : y' ∉ (Proc.nu x Q).fn := fun hm => h2 (mem_fn_nu.1 hm).1
    obtain ⟨t₁', t₂', hA⟩ := close_freshR t₁ t₂ hy h1 h2'
    have haP : a ∈ P.fn := t₁.label_fn.1 a (by simp [Label.fnames])
    have hxa : x ≠ a := fun e => hx (e ▸ haP)
    have hay' : a ≠ y' := fun e => h1 (e ▸ haP)
    have hxP'' : x ∉ (P'.swap y y').fn := by
      intro hm
      rcases t₁'.fn_sub x hm with h | h
      · exact hx h
      · simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at h
        exact h.elim hxa hxy'
    rcases t₂'.nu_inv2 (by simp [Label.names]; exact ⟨hxa, hxy'⟩) with
      ⟨R₀, t₀, hR⟩ | ⟨a₂, w, R₀, e, t₀, hR, ha, hw⟩
    · exact ⟨_, (t₁'.closeR t₀ h1).res x (by simp [Label.names]),
        .trans (.alpha hA) (.trans (.nu y' (.par (.refl _) (.alpha hR)))
          (.trans (.nu y' (.nu_par x _ R₀ hxP'')) (.nu_nu _ _ _)))⟩
    · cases e
      -- `Q` sends `x` itself: the input receives `x`, and they communicate freely
      have t₃ := t₁'.swap_fresh (c := y') (d := x) h1 hx
      simp only [Label.swap, tr_left, tr_of_ne hay' (Ne.symm hxa)] at t₃
      refine ⟨_, (t₃.com t₀ (.inp_out a x)).res x (by simp [Label.names]), ?_⟩
      rw [hR] at hA
      refine .trans (.alpha hA) (.alpha (.trans (.nu_rn y' x _ ?_) ?_))
      · intro hm
        obtain ⟨hm, hne⟩ := mem_fn_nu.1 hm
        simp only [fn, List.mem_append] at hm
        rcases hm with hm | hm
        · rcases t₁'.fn_sub x hm with h | h
          · exact hx h
          · simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at h
            exact h.elim hxa hne
        · rw [mem_fn_swap, tr_left] at hm
          rcases t₀.fn_sub y' hm with h | h
          · exact h2 h
          · simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at h
            exact h.elim (fun h => hay' h.symm) (fun h => hxy' h.symm)
      · show Alpha (.nu x (.par _ ((R₀.swap x y').swap y' x))) _
        rw [swap_comm y' x (R₀.swap x y'), swap_swap]; exact .refl _

/-- (Sν∣) from right to left, when the restricted name is not in the label. -/
theorem core_nu_par' {x : Name} {P Q S : Proc} {α : Label} (hx : x ∉ P.fn) (hα : x ∉ α.names)
    (t : Trans (.nu x (.par P Q)) α S) : ∃ S', Trans (.par P (.nu x Q)) α S' ∧ S ≡ₛ S' := by
  rcases t.nu_inv2 hα with ⟨R₁, t₁, hS⟩ | ⟨a, w, R₁, rfl, t₁, rfl, ha, hw⟩
  · rcases t₁.par_inv with ⟨P', Q₀, t', hb, hQ, rfl⟩ | ⟨P₀, Q', t', hb, hP, rfl⟩ |
      ⟨β, γ, P', Q', rfl, tP, tQ, s, rfl⟩ | ⟨a, y, P', Q', rfl, tP, tQ, hy, rfl⟩ |
      ⟨a, y, P', Q', rfl, tP, tQ, hy, rfl⟩
    · have hxP' : x ∉ P'.fn := fun hm => (t'.fn_sub x hm).elim hx hα
      exact ⟨_, t'.parL _ (fun n hn hm => hb n hn (mem_fn_nu.1 hm).1),
        .trans (.alpha hS) (.trans (.symm (.nu_par x P' Q₀ hxP'))
          (.par (.refl _) (.nu x (.alpha hQ.symm))))⟩
    · exact ⟨_, (t'.res x hα).parR P hb,
        .trans (.alpha hS) (.trans (.nu x (.par (.alpha hP.symm) (.refl _)))
          (.symm (.nu_par x P Q' hx)))⟩
    · by_cases hxγ : x ∈ γ.names
      · -- `Q` sends `x`: it is extruded, and the communication is a close
        cases s with
        | out_inp a b =>
          exfalso
          simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at hxγ
          rcases hxγ with e | e <;> exact hx (e ▸ tP.label_fn.1 _ (by simp [Label.fnames]))
        | inp_out a b =>
          simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at hxγ
          rcases hxγ with e | e
          · exact absurd (e ▸ tP.label_fn.1 a (by simp [Label.fnames])) hx
          · subst e
            have hax : a ≠ x := fun e => hx (e ▸ tP.label_fn.1 a (by simp [Label.fnames]))
            exact ⟨_, tP.closeR (tQ.opn x hax) hx, .alpha hS⟩
        | sel_bra a l =>
          exfalso
          simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at hxγ
          exact hx (hxγ ▸ tP.label_fn.1 _ (by simp [Label.fnames]))
        | bra_sel a l =>
          exfalso
          simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at hxγ
          exact hx (hxγ ▸ tP.label_fn.1 _ (by simp [Label.fnames]))
      · have hxP' : x ∉ P'.fn := by
          intro hm
          rcases tP.fn_sub x hm with h | h
          · exact hx h
          · rcases s.names_sub.1 h with h | h
            · exact hx (tP.label_fn.1 x h)
            · exact hxγ (Label.fnames_sub h)
        exact ⟨_, tP.com (tQ.res x hxγ) s,
          .trans (.alpha hS) (.symm (.nu_par x P' Q' hxP'))⟩
    · obtain ⟨y', hy'⟩ := fresh_for (x :: a :: y :: P.fn ++ Q.fn)
      have h1 : y' ∉ P.fn := fun h => hy' (by simp [h])
      have h2 : y' ∉ Q.fn := fun h => hy' (by simp [h])
      have hxy' : x ≠ y' := fun h => hy' (by simp [h])
      obtain ⟨tP', tQ', hA⟩ := close_freshL tP tQ hy h1 h2
      have hxa : x ≠ a := fun e => hx (e ▸ tP.label_fn.1 a (by simp [Label.fnames]))
      have hxP'' : x ∉ (P'.swap y y').fn := by
        intro hm
        rcases tP'.fn_sub x hm with h | h
        · exact hx h
        · simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at h
          exact h.elim hxa hxy'
      exact ⟨_, tP'.closeL (tQ'.res x (by simp [Label.names]; exact ⟨hxa, hxy'⟩))
          (fun hm => h2 (mem_fn_nu.1 hm).1),
        .trans (.alpha hS) (.trans (.alpha (.nu x hA))
          (.trans (.nu_nu _ _ _) (.nu y' (.symm (.nu_par x _ _ hxP'')))))⟩
    · obtain ⟨y', hy'⟩ := fresh_for (x :: a :: y :: P.fn ++ Q.fn)
      have h1 : y' ∉ P.fn := fun h => hy' (by simp [h])
      have h2 : y' ∉ Q.fn := fun h => hy' (by simp [h])
      have hxy' : x ≠ y' := fun h => hy' (by simp [h])
      obtain ⟨tP', tQ', hA⟩ := close_freshR tP tQ hy h1 h2
      have hxa : x ≠ a := fun e => hx (e ▸ tP.label_fn.1 a (by simp [Label.fnames]))
      have hxP'' : x ∉ (P'.swap y y').fn := by
        intro hm
        rcases tP'.fn_sub x hm with h | h
        · exact hx h
        · simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at h
          exact h.elim hxa hxy'
      exact ⟨_, tP'.closeR (tQ'.res x (by simp [Label.names]; exact ⟨hxa, hxy'⟩)) h1,
        .trans (.alpha hS) (.trans (.alpha (.nu x hA))
          (.trans (.nu_nu _ _ _) (.nu y' (.symm (.nu_par x _ _ hxP'')))))⟩
  · have hwx : w ≠ x := fun e => hα (by simp [Label.names, e])
    rcases t₁.par_inv with ⟨P', Q₀, t', -, hQ, rfl⟩ | ⟨P₀, Q', t', -, hP, rfl⟩ |
      ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
    · exact absurd (t'.label_fn.1 x (by simp [Label.fnames])) hx
    · have hwP : w ∉ P.fn := fun hm => hw (mem_fn_nu.2 ⟨by simp [fn, hm], hwx⟩)
      have hwQ : w ∉ (Proc.nu x Q).fn := fun hm =>
        hw (mem_fn_nu.2 ⟨by simp [fn, (mem_fn_nu.1 hm).1], hwx⟩)
      have haQ : a ∈ (Proc.nu x Q).fn := mem_fn_nu.2 ⟨t'.label_fn.1 a (by simp [Label.fnames]), ha⟩
      have haw : a ≠ w := fun e => hwQ (e ▸ haQ)
      have t2 := (t'.opn x ha).swap_fresh (c := x) (d := w) (fun hm => (mem_fn_nu.1 hm).2 rfl) hwQ
      simp only [Label.swap, tr_left, tr_of_ne ha haw] at t2
      have hxP₀ : x ∉ P₀.fn := fun hm => hx ((fn_alpha hP x).2 hm)
      have hwP₀ : w ∉ P₀.fn := fun hm => hwP ((fn_alpha hP w).2 hm)
      exact ⟨_, t2.parR P (by simpa [Label.bn] using hwP),
        .par (.trans (.alpha (swap_fresh hxP₀ hwP₀)) (.alpha hP.symm)) (.refl _)⟩
    all_goals cases e

theorem tt_nu_par (x : Name) (P Q : Proc) (h : x ∉ P.fn) :
    TT (.par P (.nu x Q)) (.nu x (.par P Q)) := by
  intro α S t
  obtain ⟨x', hx'⟩ := fresh_for (x :: P.fn ++ Q.fn ++ α.names)
  have hx'P : x' ∉ P.fn := fun hm => hx' (by simp [hm])
  have h1 : x' ∉ (Proc.nu x Q).fn := fun hm => hx' (by simp [(mem_fn_nu.1 hm).1])
  have hA1 : Alpha (.par P (.nu x Q)) (.par P (.nu x' (Q.swap x x'))) :=
    .par (.refl _) (.nu_rn x x' Q h1)
  have hA2 : Alpha (.nu x (.par P Q)) (.nu x' (.par P (Q.swap x x'))) := by
    refine .trans (.nu_rn x x' _ ?_) (.nu x' (.par (swap_fresh h hx'P) (.refl _)))
    intro hm; obtain ⟨hm, -⟩ := mem_fn_nu.1 hm; simp only [fn, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hx'P hm
    · exact hx' (by simp [hm])
  obtain ⟨S', t', e⟩ := core_nu_par hx'P (fun hm => hx' (by simp [hm])) (Trans.of_alpha hA1.symm t)
  exact ⟨S', Trans.of_alpha hA2 t', e⟩

theorem tt_nu_par' (x : Name) (P Q : Proc) (h : x ∉ P.fn) :
    TT (.nu x (.par P Q)) (.par P (.nu x Q)) := by
  intro α S t
  obtain ⟨x', hx'⟩ := fresh_for (x :: P.fn ++ Q.fn ++ α.names)
  have hx'P : x' ∉ P.fn := fun hm => hx' (by simp [hm])
  have h1 : x' ∉ (Proc.nu x Q).fn := fun hm => hx' (by simp [(mem_fn_nu.1 hm).1])
  have hA1 : Alpha (.par P (.nu x Q)) (.par P (.nu x' (Q.swap x x'))) :=
    .par (.refl _) (.nu_rn x x' Q h1)
  have hA2 : Alpha (.nu x (.par P Q)) (.nu x' (.par P (Q.swap x x'))) := by
    refine .trans (.nu_rn x x' _ ?_) (.nu x' (.par (swap_fresh h hx'P) (.refl _)))
    intro hm; obtain ⟨hm, -⟩ := mem_fn_nu.1 hm; simp only [fn, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hx'P hm
    · exact hx' (by simp [hm])
  obtain ⟨S', t', e⟩ := core_nu_par' hx'P (fun hm => hx' (by simp [hm])) (Trans.of_alpha hA2.symm t)
  exact ⟨S', Trans.of_alpha hA1 t', e⟩

/-- (Sνν), when neither restricted name is in the label. -/
theorem core_nu_nu {x y : Name} {P S : Proc} {α : Label} (hxy : x ≠ y) (hx : x ∉ α.names)
    (hy : y ∉ α.names) (t : Trans (.nu x (.nu y P)) α S) :
    ∃ S', Trans (.nu y (.nu x P)) α S' ∧ S ≡ₛ S' := by
  rcases t.nu_inv2 hx with ⟨R₁, t₁, hS⟩ | ⟨a, w, R₁, rfl, t₁, rfl, ha, hw⟩
  · rcases t₁.nu_inv2 hy with ⟨R₂, t₂, hR⟩ | ⟨a, w, R₂, rfl, t₂, rfl, ha, hw⟩
    · exact ⟨_, (t₂.res x hx).res y hy,
        .trans (.alpha hS) (.trans (.alpha (.nu x hR)) (.nu_nu _ _ _))⟩
    · simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hy
      have haP : a ∈ (Proc.nu y P).fn := t₁.label_fn.1 a (by simp [Label.fnames])
      have haw : a ≠ w := fun e => hw (e ▸ haP)
      have t3 := ((t₂.res x (by simp [Label.names]; exact ⟨hx.1, hxy⟩)).opn y ha)
      have hw' : w ∉ (Proc.nu y (.nu x P)).fn := by
        intro hm
        obtain ⟨hm, hne⟩ := mem_fn_nu.1 hm
        obtain ⟨hm, hne'⟩ := mem_fn_nu.1 hm
        exact hw (mem_fn_nu.2 ⟨hm, hne⟩)
      have t4 := t3.swap_fresh (c := y) (d := w) (fun hm => (mem_fn_nu.1 hm).2 rfl) hw'
      simp only [Label.swap, tr_left, tr_of_ne ha haw, Proc.swap] at t4
      rw [tr_of_ne hxy hx.2] at t4
      exact ⟨_, t4, .alpha hS⟩
  · simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hy
    rcases t₁.nu_inv2 (by simp [Label.names]; exact ⟨hy.1, Ne.symm hxy⟩) with
      ⟨R₂, t₂, hR⟩ | ⟨_, _, _, e, -⟩
    · have t3 := (t₂.opn x ha).res y (by simp [Label.names]; exact ⟨hy.1, Ne.symm hxy⟩)
      have haP : a ∈ (Proc.nu x (.nu y P)).fn :=
        mem_fn_nu.2 ⟨t₁.label_fn.1 a (by simp [Label.fnames]), ha⟩
      have haw : a ≠ w := fun e => hw (e ▸ haP)
      have hw' : w ∉ (Proc.nu y (.nu x P)).fn := by
        intro hm
        obtain ⟨hm, hne⟩ := mem_fn_nu.1 hm
        obtain ⟨hm, hne'⟩ := mem_fn_nu.1 hm
        exact hw (mem_fn_nu.2 ⟨mem_fn_nu.2 ⟨hm, hne⟩, hne'⟩)
      have t4 := t3.swap_fresh (c := x) (d := w)
        (fun hm => (mem_fn_nu.1 (mem_fn_nu.1 hm).1).2 rfl) hw'
      simp only [Label.swap, tr_left, tr_of_ne ha haw] at t4
      exact ⟨_, t4, .alpha (hR.swap x w)⟩
    · cases e

theorem swap_comm_disj {a b c d : Name} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (P : Proc) : (P.swap a b).swap c d = (P.swap c d).swap a b := by
  rw [swap_conj, tr_of_ne hac had, tr_of_ne hbc hbd]

theorem tt_nu_nu (x y : Name) (P : Proc) : TT (.nu x (.nu y P)) (.nu y (.nu x P)) := by
  by_cases hxy : x = y
  · subst hxy; exact .refl _
  intro α S t
  obtain ⟨x', hx'⟩ := fresh_for (x :: y :: P.fn ++ α.names)
  obtain ⟨y', hy'⟩ := fresh_for (x' :: x :: y :: P.fn ++ α.names)
  have hx'x : x' ≠ x := fun e => hx' (by simp [e])
  have hx'y : x' ≠ y := fun e => hx' (by simp [e])
  have hx'P : x' ∉ P.fn := fun e => hx' (by simp [e])
  have hx'α : x' ∉ α.names := fun e => hx' (by simp [e])
  have hy'x' : y' ≠ x' := fun e => hy' (by simp [e])
  have hy'x : y' ≠ x := fun e => hy' (by simp [e])
  have hy'y : y' ≠ y := fun e => hy' (by simp [e])
  have hy'P : y' ∉ P.fn := fun e => hy' (by simp [e])
  have hy'α : y' ∉ α.names := fun e => hy' (by simp [e])
  have e1 : (Proc.nu y P).swap x x' = .nu y (P.swap x x') := by
    simp only [Proc.swap]; rw [tr_of_ne (Ne.symm hxy) (Ne.symm hx'y)]
  have e2 : (Proc.nu x P).swap y y' = .nu x (P.swap y y') := by
    simp only [Proc.swap]; rw [tr_of_ne hxy (Ne.symm hy'x)]
  have hA1 : Alpha (.nu x (.nu y P)) (.nu x' (.nu y' ((P.swap x x').swap y y'))) := by
    refine .trans (.nu_rn x x' _ ?_) ?_
    · intro hm; exact hx'P (mem_fn_nu.1 (mem_fn_nu.1 hm).1).1
    · rw [e1]; refine .nu x' (.nu_rn y y' _ ?_)
      intro hm
      obtain ⟨hm, -⟩ := mem_fn_nu.1 hm
      rw [mem_fn_swap, tr_of_ne hy'x hy'x'] at hm; exact hy'P hm
  have hA2 : Alpha (.nu y (.nu x P)) (.nu y' (.nu x' ((P.swap x x').swap y y'))) := by
    refine .trans (.nu_rn y y' _ ?_) ?_
    · intro hm; exact hy'P (mem_fn_nu.1 (mem_fn_nu.1 hm).1).1
    · rw [e2]; refine .nu y' ?_
      rw [swap_comm_disj (a := x) (b := x') (c := y) (d := y') hxy (Ne.symm hy'x) hx'y (Ne.symm hy'x')]
      refine .nu_rn x x' _ ?_
      intro hm
      obtain ⟨hm, -⟩ := mem_fn_nu.1 hm
      rw [mem_fn_swap, tr_of_ne hx'y (Ne.symm hy'x')] at hm; exact hx'P hm
  obtain ⟨S', t', e⟩ := core_nu_nu (Ne.symm hy'x') hx'α hy'α (Trans.of_alpha hA1.symm t)
  exact ⟨S', Trans.of_alpha hA2 t', e⟩

/-! ## The congruence rules -/

theorem tt_par_cong {P P' Q Q' : Proc} (h₁ : TT P P') (h₂ : TT Q Q') (e₁ : P ≡ₛ P')
    (e₂ : Q ≡ₛ Q') : TT (.par P Q) (.par P' Q') := by
  intro α S t
  rcases t.par_inv with ⟨P₁, Q₀, t', hb, hQ, rfl⟩ | ⟨P₀, Q₁, t', hb, hP, rfl⟩ |
    ⟨β, γ, P₁, Q₁, rfl, t₁, t₂, s, rfl⟩ | ⟨x, y, P₁, Q₁, rfl, t₁, t₂, hy, rfl⟩ |
    ⟨x, y, P₁, Q₁, rfl, t₁, t₂, hy, rfl⟩
  · obtain ⟨P₂, t₂, e⟩ := h₁ _ _ t'
    exact ⟨_, t₂.parL Q' (fun n hn hm => hb n hn ((fn_scong e₂ n).2 hm)),
      .par e (.trans (.alpha hQ.symm) e₂)⟩
  · obtain ⟨Q₂, t₂, e⟩ := h₂ _ _ t'
    exact ⟨_, t₂.parR P' (fun n hn hm => hb n hn ((fn_scong e₁ n).2 hm)),
      .par (.trans (.alpha hP.symm) e₁) e⟩
  · obtain ⟨P₂, t₁', e⟩ := h₁ _ _ t₁
    obtain ⟨Q₂, t₂', e'⟩ := h₂ _ _ t₂
    exact ⟨_, t₁'.com t₂' s, .par e e'⟩
  · obtain ⟨P₂, t₁', e⟩ := h₁ _ _ t₁
    obtain ⟨Q₂, t₂', e'⟩ := h₂ _ _ t₂
    exact ⟨_, t₁'.closeL t₂' (fun hm => hy ((fn_scong e₂ y).2 hm)), .nu y (.par e e')⟩
  · obtain ⟨P₂, t₁', e⟩ := h₁ _ _ t₁
    obtain ⟨Q₂, t₂', e'⟩ := h₂ _ _ t₂
    exact ⟨_, t₁'.closeR t₂' (fun hm => hy ((fn_scong e₁ y).2 hm)), .nu y (.par e e')⟩

theorem tt_nu_cong {y : Name} {P P' : Proc} (h : TT P P') (e : P ≡ₛ P') :
    TT (.nu y P) (.nu y P') := by
  intro α S t
  rcases t.nu_inv [] with ⟨v, R₁, -, hvα, hvy, hvP, t1, hS⟩ | ⟨x, w, R₁, rfl, hxy, hw, t1, rfl⟩
  · obtain ⟨R₂, t2, e'⟩ := h _ _ t1
    have t3 := t2.swap y v
    rw [Label.swap_swap] at t3
    have hvP' : v ∉ P'.fn := fun hm => hvP ((fn_scong e v).2 hm)
    exact ⟨_, Trans.of_alpha (.nu_rn y v P' (fun hm => hvP' (mem_fn_nu.1 hm).1))
      (t3.res v hvα), .trans (.alpha hS) (.nu v (e'.swap y v))⟩
  · obtain ⟨R₂, t2, e'⟩ := h _ _ t1
    have hxP : x ∈ (Proc.nu y P).fn := mem_fn_nu.2 ⟨t1.label_fn.1 x (by simp [Label.fnames]), hxy⟩
    have hxw : x ≠ w := fun e => hw (e ▸ hxP)
    have hw' : w ∉ (Proc.nu y P').fn := fun hm => hw ((fn_scong (.nu y e) w).2 hm)
    have t3 := (t2.opn y hxy).swap_fresh (c := y) (d := w) (fun hm => (mem_fn_nu.1 hm).2 rfl) hw'
    simp only [Label.swap, tr_left, tr_of_ne hxy hxw] at t3
    exact ⟨_, t3, e'.swap y w⟩

theorem tt_out_cong {x y : Name} {P P' : Proc} (e : P ≡ₛ P') : TT (.out x y P) (.out x y P') := by
  intro α R t
  obtain ⟨rfl, h⟩ := t.out_inv
  exact ⟨P', (TransR.out x y P').toTrans, .trans (.alpha h.symm) e⟩

theorem tt_inl_cong {x : Name} {P P' : Proc} (e : P ≡ₛ P') : TT (.inl x P) (.inl x P') := by
  intro α R t
  obtain ⟨rfl, h⟩ := t.inl_inv
  exact ⟨P', (TransR.inl x P').toTrans, .trans (.alpha h.symm) e⟩

theorem tt_inr_cong {x : Name} {P P' : Proc} (e : P ≡ₛ P') : TT (.inr x P) (.inr x P') := by
  intro α R t
  obtain ⟨rfl, h⟩ := t.inr_inv
  exact ⟨P', (TransR.inr x P').toTrans, .trans (.alpha h.symm) e⟩

theorem tt_case_cong {x : Name} {P P' Q Q' : Proc} (e : P ≡ₛ P') (e' : Q ≡ₛ Q') :
    TT (.case x P Q) (.case x P' Q') := by
  intro α R t
  rcases t.case_inv with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact ⟨P', (TransR.caseL x P' Q').toTrans, .trans (.alpha h.symm) e⟩
  · exact ⟨Q', (TransR.caseR x P' Q').toTrans, .trans (.alpha h.symm) e'⟩

theorem tt_inp_cong {x z : Name} {P P' : Proc} (e : P ≡ₛ P') : TT (.inp x z P) (.inp x z P') := by
  intro α R t
  obtain ⟨X, h₀, t₀⟩ := t
  obtain ⟨z', P'', rfl, hfn, hk⟩ := alpha_inp_inv h₀
  cases t₀ with
  | @inp _ _ y _ P₀ e₀ h =>
    have hz' : z' ∉ (Proc.nu z P).fn := fun hm => (mem_fn_nu.1 ((hfn z').1 hm)).2 rfl
    have hk' := hk z' hz'
    rw [swap_self] at hk'
    have hz'' : z' ∉ (Proc.nu z P').fn := fun hm => hz' ((fn_scong (.nu z e) z').2 hm)
    refine ⟨_, ⟨_, Alpha.inp_rn' x z z' P' hz'', .inp x z' y ?_ h⟩, .refl _⟩
    exact .trans (e.symm.swap z z') (.trans (.alpha hk') e₀)

theorem tt_rep_cong {x z : Name} {P P' : Proc} (e : P ≡ₛ P') : TT (.rep x z P) (.rep x z P') := by
  intro α R t
  obtain ⟨X, h₀, t₀⟩ := t
  obtain ⟨z', P'', rfl, hfn, hk⟩ := alpha_rep_inv h₀
  cases t₀ with
  | @rep _ _ y _ P₀ e₀ h =>
    have hz' : z' ∉ (Proc.nu z P).fn := fun hm => (mem_fn_nu.1 ((hfn z').1 hm)).2 rfl
    have hk' := hk z' hz'
    rw [swap_self] at hk'
    have hz'' : z' ∉ (Proc.nu z P').fn := fun hm => hz' ((fn_scong (.nu z e) z').2 hm)
    have e₁ : P'.swap z z' ≡ₛ P'' := .trans (e.symm.swap z z') (.alpha hk')
    refine ⟨_, ⟨_, Alpha.rep_rn' x z z' P' hz'', .rep x z' y (e₁.trans e₀) h⟩, ?_⟩
    exact .par (.refl _) (.rep x z' e₁.symm)

/-! ## Prop. 2.5.1 and the direction of 2.5.2 that G3 needs -/

/-- **CPT Prop. 2.5.1**: a transition of `P ≡ P'` is, up to `≡` on the
target, a transition of `P'` with the same label (both ways). -/
theorem scong_tt {P P' : Proc} (h : P ≡ₛ P') : TT P P' ∧ TT P' P := by
  induction h with
  | par_nil P => exact ⟨tt_par_nil P, tt_par_nil' P⟩
  | par_comm P Q => exact ⟨tt_par_comm P Q, tt_par_comm Q P⟩
  | par_assoc P Q R => exact ⟨tt_par_assoc P Q R, tt_par_assoc' P Q R⟩
  | nu_nil x => exact ⟨tt_nu_nil x, tt_nu_nil' x⟩
  | nu_par x P Q h => exact ⟨tt_nu_par x P Q h, tt_nu_par' x P Q h⟩
  | nu_nu x y P => exact ⟨tt_nu_nu x y P, tt_nu_nu y x P⟩
  | alpha h => exact ⟨TT.of_alpha h, TT.of_alpha h.symm⟩
  | refl P => exact ⟨.refl _, .refl _⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₂.2.trans ih₁.2⟩
  | par h₁ h₂ ih₁ ih₂ => exact ⟨tt_par_cong ih₁.1 ih₂.1 h₁ h₂, tt_par_cong ih₁.2 ih₂.2 h₁.symm h₂.symm⟩
  | nu y h ih => exact ⟨tt_nu_cong ih.1 h, tt_nu_cong ih.2 h.symm⟩
  | out x y h _ => exact ⟨tt_out_cong h, tt_out_cong h.symm⟩
  | inp x y h _ => exact ⟨tt_inp_cong h, tt_inp_cong h.symm⟩
  | rep x y h _ => exact ⟨tt_rep_cong h, tt_rep_cong h.symm⟩
  | inl x h _ => exact ⟨tt_inl_cong h, tt_inl_cong h.symm⟩
  | inr x h _ => exact ⟨tt_inr_cong h, tt_inr_cong h.symm⟩
  | case x h₁ h₂ _ _ => exact ⟨tt_case_cong h₁ h₂, tt_case_cong h₁.symm h₂.symm⟩

/-- `P ≡ P'` and `P' -α→ R` give `P -α→ R'` with `R ≡ R'`. -/
theorem Trans.of_scong {P P' R : Proc} {α : Label} (e : P ≡ₛ P') (t : Trans P' α R) :
    ∃ R', Trans P α R' ∧ R ≡ₛ R' :=
  (scong_tt e).2 α R t

/-- **CPT Prop. 2.5.2, "only if"**: a reduction is a `τ`-transition
followed by `≡`. -/
theorem red_trans {P Q : Proc} (h : P ⟶ Q) : ∃ Q', Trans P .tau Q' ∧ Q' ≡ₛ Q := by
  induction h with
  | comm x y z P Q h =>
    exact ⟨_, (TransR.com (.out x y Q) (.inp x z y (.refl P) h) (.out_inp x y)).toTrans, .refl _⟩
  | repl x y z P Q h =>
    exact ⟨_, (TransR.com (.out x y Q) (.rep x z y (.refl P) h) (.out_inp x y)).toTrans, .refl _⟩
  | left x P Q R =>
    exact ⟨_, (TransR.com (.inl x P) (.caseL x Q R) (.sel_bra x true)).toTrans, .refl _⟩
  | right x P Q R =>
    exact ⟨_, (TransR.com (.inr x P) (.caseR x Q R) (.sel_bra x false)).toTrans, .refl _⟩
  | par P _ ih =>
    obtain ⟨Q', t, e⟩ := ih
    exact ⟨_, t.parR P (by simp [Label.bn]), .par (.refl _) e⟩
  | nu y _ ih =>
    obtain ⟨Q', t, e⟩ := ih
    exact ⟨_, t.res y (by simp [Label.names]), .nu y e⟩
  | cong e₁ _ e₂ ih =>
    obtain ⟨Q₁, t, e⟩ := ih
    obtain ⟨Q₂, t', e'⟩ := Trans.of_scong e₁ t
    exact ⟨Q₂, t', e'.symm.trans (e.trans e₂)⟩

end PiDILL

#axioms_within_file [propext, Quot.sound]
