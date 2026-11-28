/-
CPT Prop. 2.5.2, "if": a `τ`-transition is a reduction, up to `≡`.  Here
in the form G4 needs: a process with a `τ`-transition reduces.  Proved by
induction on the transition; a synchronisation is taken apart by
induction on each side's transition, a restriction crossed by renaming its
name fresh (`pg_red_swap`).  Towards G4 (`Progress`), brief 2-3.  Theory
file: it ends with its bound on axioms.
-/
import PiDILL.Harmony

namespace PiDILL

open DILL Proc

/-- Reduction is equivariant. -/
theorem pg_red_swap {P Q : Proc} (h : P ⟶ Q) (a b : Name) : P.swap a b ⟶ Q.swap a b := by
  induction h with
  | comm x y z P Q h =>
    simp only [Proc.swap, swap_rename]
    exact .comm _ _ _ _ _ (by rw [PiDILL.mem_bn_swap, tr_tr]; exact h)
  | repl x y z P Q h =>
    simp only [Proc.swap, swap_rename]
    exact .repl _ _ _ _ _ (by rw [PiDILL.mem_bn_swap, tr_tr]; exact h)
  | left x P Q R => exact .left _ _ _ _
  | right x P Q R => exact .right _ _ _ _
  | par P _ ih => exact .par _ ih
  | nu y _ ih => exact .nu _ ih
  | cong e₁ _ e₂ ih => exact .cong (e₁.swap a b) ih (e₂.swap a b)

/-- A fresh name: not in a list. -/
theorem pg_fresh (l : List Name) : ∃ v, v ∉ l := ⟨_, fresh_not_mem l⟩

theorem pg_tr_ne {a b n : Name} (h1 : n ≠ a) (h2 : n ≠ b) : tr a b n = n := tr_of_ne h1 h2

/-! ## An output meets an input -/

theorem pg_out_inp : ∀ {Q : Proc} {α : Label} {Q' : Proc}, TransR Q α Q' → ∀ {a b : Name},
    α = .inp a b → ∀ S, ∃ R, Proc.par (.out a b S) Q ⟶ R := by
  intro Q α Q' t
  induction t with
  | inp x z y e h =>
    intro a b hα S; cases hα
    exact ⟨_, .cong (.par (.refl _) (.inp _ _ e)) (.comm _ _ _ _ _ h) (.refl _)⟩
  | rep x z y e h =>
    intro a b hα S; cases hα
    exact ⟨_, .cong (.par (.refl _) (.rep _ _ e)) (.repl _ _ _ _ _ h) (.refl _)⟩
  | @res y Q₁ Q₂ β t hy ih =>
    intro a b hα S; subst hα
    simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨y', hy'⟩ := pg_fresh (S.fn ++ [a, b, y] ++ (Proc.nu y Q₁).fn)
    have h1 : y' ∉ S.fn := fun hm => hy' (by simp [hm])
    have h2 : y' ≠ a := fun e => hy' (by simp [e])
    have h3 : y' ≠ b := fun e => hy' (by simp [e])
    have h4 : y' ∉ (Proc.nu y Q₁).fn := fun hm => hy' (by simp [hm])
    obtain ⟨R, hR⟩ := ih rfl (S.swap y y')
    have h5 := pg_red_swap hR y y'
    simp only [Proc.swap, swap_swap, pg_tr_ne (Ne.symm hy.1) (Ne.symm h2),
      pg_tr_ne (Ne.symm hy.2) (Ne.symm h3)] at h5
    have hS : y' ∉ (Proc.out a b S).fn := by
      simp only [fn, List.mem_cons, not_or]; exact ⟨h2, h3, h1⟩
    exact ⟨_, .cong (.trans (.par (.refl _) (.alpha (.nu_rn y y' Q₁ h4))) (.nu_par y' _ _ hS))
      (.nu y' h5) (.refl _)⟩
  | @parL Q₁ Q₁' Q₂ β t h ih =>
    intro a b hα S; subst hα
    obtain ⟨R, hR⟩ := ih rfl S
    exact ⟨_, .cong (.trans (.par_assoc _ _ _) (.par_comm _ _)) (.par _ hR) (.refl _)⟩
  | @parR Q₁ Q₂ Q₂' β t h ih =>
    intro a b hα S; subst hα
    obtain ⟨R, hR⟩ := ih rfl S
    exact ⟨_, .cong (.trans (.par_assoc _ _ _) (.trans (.par (.par_comm _ _) (.refl _))
      (.symm (.par_assoc _ _ _)))) (.par _ hR) (.refl _)⟩
  | out => intro a b hα; cases hα
  | inl => intro a b hα; cases hα
  | inr => intro a b hα; cases hα
  | caseL => intro a b hα; cases hα
  | caseR => intro a b hα; cases hα
  | opn => intro a b hα; cases hα
  | com => intro a b hα; cases hα
  | closeL => intro a b hα; cases hα
  | closeR => intro a b hα; cases hα

/-- A free or bound output meets an input. -/
theorem pg_snd : ∀ {P : Proc} {α : Label} {P' : Proc}, TransR P α P' → ∀ {a b : Name},
    (α = .out a b ∨ α = .bout a b) → ∀ {Q Q' : Proc}, TransR Q (.inp a b) Q' →
    (α = .bout a b → b ∉ Q.fn) → ∃ R, Proc.par P Q ⟶ R := by
  intro P α P' t
  induction t with
  | out x y S =>
    intro a b hα Q Q' tQ _
    rcases hα with hα | hα <;> cases hα
    exact pg_out_inp tQ rfl S
  | @res y P₁ P₂ β t hy ih =>
    intro a b hα Q Q' tQ hb
    have hya : y ≠ a ∧ y ≠ b := by
      rcases hα with hα | hα <;> subst hα <;>
        simp_all [Label.names]
    obtain ⟨y', hy'⟩ := pg_fresh (Q.fn ++ [a, b, y] ++ (Proc.nu y P₁).fn)
    have h1 : y' ∉ Q.fn := fun hm => hy' (by simp [hm])
    have h2 : y' ≠ a := fun e => hy' (by simp [e])
    have h3 : y' ≠ b := fun e => hy' (by simp [e])
    have h4 : y' ∉ (Proc.nu y P₁).fn := fun hm => hy' (by simp [hm])
    have tQ₀ := tQ.swap y y'
    rw [show (Label.inp a b).swap y y' = .inp a b by
      simp [Label.swap, pg_tr_ne (Ne.symm hya.1) (Ne.symm h2),
        pg_tr_ne (Ne.symm hya.2) (Ne.symm h3)]] at tQ₀
    have hb₀ : β = .bout a b → b ∉ (Q.swap y y').fn := fun e hm => by
      rw [mem_fn_swap, pg_tr_ne (Ne.symm hya.2) (Ne.symm h3)] at hm
      exact hb e hm
    obtain ⟨R, hR⟩ := ih hα tQ₀ hb₀
    have h5 := pg_red_swap hR y y'
    simp only [Proc.swap, swap_swap] at h5
    exact ⟨_, .cong (.trans (.par (.alpha (.nu_rn y y' P₁ h4)) (.refl _)) (.trans (.par_comm _ _)
      (.trans (.nu_par y' _ _ h1) (.nu y' (.par_comm _ _))))) (.nu y' h5) (.refl _)⟩
  | @opn y x P₁ P₂ t hxy ih =>
    intro a b hα Q Q' tQ hb
    rcases hα with hα | hα
    · cases hα
    · cases hα
      obtain ⟨R, hR⟩ := ih (.inl rfl) tQ (fun h => nomatch h)
      exact ⟨_, .cong (.trans (.par_comm _ _) (.trans (.nu_par _ Q P₁ (hb rfl))
        (.nu _ (.par_comm _ _)))) (.nu _ hR) (.refl _)⟩
  | @parL P₁ P₁' P₂ β t h ih =>
    intro a b hα Q Q' tQ hb
    obtain ⟨R, hR⟩ := ih hα tQ hb
    exact ⟨_, .cong (.trans (.par (.par_comm _ _) (.refl _)) (.symm (.par_assoc _ _ _)))
      (.par _ hR) (.refl _)⟩
  | @parR P₁ P₂ P₂' β t h ih =>
    intro a b hα Q Q' tQ hb
    obtain ⟨R, hR⟩ := ih hα tQ hb
    exact ⟨_, .cong (.symm (.par_assoc _ _ _)) (.par _ hR) (.refl _)⟩
  | inp => intro a b hα; rcases hα with hα | hα <;> cases hα
  | rep => intro a b hα; rcases hα with hα | hα <;> cases hα
  | inl => intro a b hα; rcases hα with hα | hα <;> cases hα
  | inr => intro a b hα; rcases hα with hα | hα <;> cases hα
  | caseL => intro a b hα; rcases hα with hα | hα <;> cases hα
  | caseR => intro a b hα; rcases hα with hα | hα <;> cases hα
  | com => intro a b hα; rcases hα with hα | hα <;> cases hα
  | closeL => intro a b hα; rcases hα with hα | hα <;> cases hα
  | closeR => intro a b hα; rcases hα with hα | hα <;> cases hα

/-! ## A selection meets a case offer -/

/-- The selection prefix `x.inl; S` or `x.inr; S`. -/
def pg_sel (a : Name) (l : Bool) (S : Proc) : Proc := cond l (.inl a S) (.inr a S)

theorem pg_sel_swap (a : Name) (l : Bool) (S : Proc) (c d : Name) :
    (pg_sel a l S).swap c d = pg_sel (tr c d a) l (S.swap c d) := by cases l <;> rfl

theorem pg_sel_fn {a n : Name} {l : Bool} {S : Proc} (h1 : n ≠ a) (h2 : n ∉ S.fn) :
    n ∉ (pg_sel a l S).fn := by
  cases l <;> simp only [pg_sel, cond, fn, List.mem_cons, not_or] <;> exact ⟨h1, h2⟩

theorem pg_sel_bra : ∀ {Q : Proc} {α : Label} {Q' : Proc}, TransR Q α Q' → ∀ {a : Name} {l : Bool},
    α = .bra a l → ∀ S, ∃ R, Proc.par (pg_sel a l S) Q ⟶ R := by
  intro Q α Q' t
  induction t with
  | caseL x P₁ P₂ => intro a l hα S; cases hα; exact ⟨_, .left _ _ _ _⟩
  | caseR x P₁ P₂ => intro a l hα S; cases hα; exact ⟨_, .right _ _ _ _⟩
  | @res y Q₁ Q₂ β t hy ih =>
    intro a l hα S; subst hα
    simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain ⟨y', hy'⟩ := pg_fresh (S.fn ++ [a, y] ++ (Proc.nu y Q₁).fn)
    have h1 : y' ∉ S.fn := fun hm => hy' (by simp [hm])
    have h2 : y' ≠ a := fun e => hy' (by simp [e])
    have h4 : y' ∉ (Proc.nu y Q₁).fn := fun hm => hy' (by simp [hm])
    obtain ⟨R, hR⟩ := ih rfl (S.swap y y')
    have h5 := pg_red_swap hR y y'
    simp only [Proc.swap, pg_sel_swap, swap_swap, pg_tr_ne (Ne.symm hy) (Ne.symm h2)] at h5
    exact ⟨_, .cong (.trans (.par (.refl _) (.alpha (.nu_rn y y' Q₁ h4)))
      (.nu_par y' _ _ (pg_sel_fn h2 h1))) (.nu y' h5) (.refl _)⟩
  | @parL Q₁ Q₁' Q₂ β t h ih =>
    intro a l hα S; subst hα
    obtain ⟨R, hR⟩ := ih rfl S
    exact ⟨_, .cong (.trans (.par_assoc _ _ _) (.par_comm _ _)) (.par _ hR) (.refl _)⟩
  | @parR Q₁ Q₂ Q₂' β t h ih =>
    intro a l hα S; subst hα
    obtain ⟨R, hR⟩ := ih rfl S
    exact ⟨_, .cong (.trans (.par_assoc _ _ _) (.trans (.par (.par_comm _ _) (.refl _))
      (.symm (.par_assoc _ _ _)))) (.par _ hR) (.refl _)⟩
  | out => intro a l hα; cases hα
  | inp => intro a l hα; cases hα
  | rep => intro a l hα; cases hα
  | inl => intro a l hα; cases hα
  | inr => intro a l hα; cases hα
  | opn => intro a l hα; cases hα
  | com => intro a l hα; cases hα
  | closeL => intro a l hα; cases hα
  | closeR => intro a l hα; cases hα

theorem pg_snd_sel : ∀ {P : Proc} {α : Label} {P' : Proc}, TransR P α P' → ∀ {a : Name} {l : Bool},
    α = .sel a l → ∀ {Q Q' : Proc}, TransR Q (.bra a l) Q' → ∃ R, Proc.par P Q ⟶ R := by
  intro P α P' t
  induction t with
  | inl x S => intro a l hα Q Q' tQ; cases hα; exact pg_sel_bra tQ rfl S
  | inr x S => intro a l hα Q Q' tQ; cases hα; exact pg_sel_bra tQ rfl S
  | @res y P₁ P₂ β t hy ih =>
    intro a l hα Q Q' tQ; subst hα
    simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain ⟨y', hy'⟩ := pg_fresh (Q.fn ++ [a, y] ++ (Proc.nu y P₁).fn)
    have h1 : y' ∉ Q.fn := fun hm => hy' (by simp [hm])
    have h2 : y' ≠ a := fun e => hy' (by simp [e])
    have h4 : y' ∉ (Proc.nu y P₁).fn := fun hm => hy' (by simp [hm])
    have tQ₀ := tQ.swap y y'
    rw [show (Label.bra a l).swap y y' = .bra a l by
      simp [Label.swap, pg_tr_ne (Ne.symm hy) (Ne.symm h2)]] at tQ₀
    obtain ⟨R, hR⟩ := ih rfl tQ₀
    have h5 := pg_red_swap hR y y'
    simp only [Proc.swap, swap_swap] at h5
    exact ⟨_, .cong (.trans (.par (.alpha (.nu_rn y y' P₁ h4)) (.refl _)) (.trans (.par_comm _ _)
      (.trans (.nu_par y' _ _ h1) (.nu y' (.par_comm _ _))))) (.nu y' h5) (.refl _)⟩
  | @parL P₁ P₁' P₂ β t h ih =>
    intro a l hα Q Q' tQ
    obtain ⟨R, hR⟩ := ih hα tQ
    exact ⟨_, .cong (.trans (.par (.par_comm _ _) (.refl _)) (.symm (.par_assoc _ _ _)))
      (.par _ hR) (.refl _)⟩
  | @parR P₁ P₂ P₂' β t h ih =>
    intro a l hα Q Q' tQ
    obtain ⟨R, hR⟩ := ih hα tQ
    exact ⟨_, .cong (.symm (.par_assoc _ _ _)) (.par _ hR) (.refl _)⟩
  | out => intro a l hα; cases hα
  | inp => intro a l hα; cases hα
  | rep => intro a l hα; cases hα
  | caseL => intro a l hα; cases hα
  | caseR => intro a l hα; cases hα
  | opn => intro a l hα; cases hα
  | com => intro a l hα; cases hα
  | closeL => intro a l hα; cases hα
  | closeR => intro a l hα; cases hα

/-! ## A `τ`-transition is a reduction -/

theorem pg_tauR_red : ∀ {P : Proc} {α : Label} {P' : Proc}, TransR P α P' → α = .tau →
    ∃ R, P ⟶ R := by
  intro P α P' t
  induction t with
  | res y t h ih => intro hα; obtain ⟨R, hR⟩ := ih hα; exact ⟨_, .nu y hR⟩
  | parL Q t h ih =>
    intro hα; obtain ⟨R, hR⟩ := ih hα
    exact ⟨_, .cong (.par_comm _ _) (.par Q hR) (.refl _)⟩
  | parR P t h ih => intro hα; obtain ⟨R, hR⟩ := ih hα; exact ⟨_, .par P hR⟩
  | com t₁ t₂ s =>
    intro _
    cases s with
    | out_inp a b => exact pg_snd t₁ (.inl rfl) t₂ (fun h => nomatch h)
    | inp_out a b =>
      obtain ⟨R, hR⟩ := pg_snd t₂ (.inl rfl) t₁ (fun h => nomatch h)
      exact ⟨_, .cong (.par_comm _ _) hR (.refl _)⟩
    | sel_bra a l => exact pg_snd_sel t₁ rfl t₂
    | bra_sel a l =>
      obtain ⟨R, hR⟩ := pg_snd_sel t₂ rfl t₁
      exact ⟨_, .cong (.par_comm _ _) hR (.refl _)⟩
  | closeL t₁ t₂ h => intro _; exact pg_snd t₁ (.inr rfl) t₂ (fun _ => h)
  | closeR t₁ t₂ h =>
    intro _
    obtain ⟨R, hR⟩ := pg_snd t₂ (.inr rfl) t₁ (fun _ => h)
    exact ⟨_, .cong (.par_comm _ _) hR (.refl _)⟩
  | out => intro hα; cases hα
  | inp => intro hα; cases hα
  | rep => intro hα; cases hα
  | inl => intro hα; cases hα
  | inr => intro hα; cases hα
  | caseL => intro hα; cases hα
  | caseR => intro hα; cases hα
  | opn => intro hα; cases hα

/-- **CPT Prop. 2.5.2, "if", in the form G4 uses**: a process with a
`τ`-transition reduces. -/
theorem pg_tau_red {P Q : Proc} (t : Trans P .tau Q) : ∃ R, P ⟶ R := by
  obtain ⟨P₀, h₀, t₀⟩ := t
  obtain ⟨R, hR⟩ := pg_tauR_red t₀ rfl
  exact ⟨R, .cong (.alpha h₀) hR (.refl _)⟩

end PiDILL

#axioms_within_file [propext, Quot.sound]
