/-
G8c, part N (brief 2-3): structural congruence of processes is the
structural congruence of their nameless forms,

    cd_scong_iff_tc : P ≡ₛ Q ↔ TC (db [] P) (db [] Q).

"→" by induction on `≡ₛ`: `≡α` keeps the nameless form (`cd_db_alpha`),
(Sν∣) is a shift there (`cd_db_weak`), (Sνν) an exchange (`cd_db_exch`).
"←" by a simulation proved both ways at once (`cd_sim_of_tc`): each
step of `TC` from the nameless form of `P` is matched by a step of `≡ₛ`
from `P`, renaming binders to fresh names where the step needs it; at the
end, two processes with one nameless form are α-equivalent
(`cd_alpha_of_db`).

Theory file: it ends with its bound on axioms.
-/
import PiDILL.CongT

namespace PiDILL.CD

open Proc

/-! ## Renaming of indices -/

theorem cd_lift_congr {ρ ρ' : Nat → Nat} (h : ∀ i, ρ i = ρ' i) (i : Nat) :
    lift ρ i = lift ρ' i := by
  cases i <;> simp [lift, h]

theorem cd_V_ren_congr {ρ ρ' : Nat → Nat} (h : ∀ i, ρ i = ρ' i) (v : V) :
    v.ren ρ = v.ren ρ' := by
  cases v <;> simp [V.ren, h]

theorem cd_db_ren_congr {ρ ρ' : Nat → Nat} (h : ∀ i, ρ i = ρ' i) (A : T) : A.ren ρ = A.ren ρ' := by
  induction A generalizing ρ ρ' with
  | nil => rfl
  | par A B ihA ihB => simp only [T.ren, ihA h, ihB h]
  | nu A ih => simp only [T.ren, ih (cd_lift_congr h)]
  | out x y A ih => simp only [T.ren, ih h, cd_V_ren_congr h]
  | inp x A ih => simp only [T.ren, ih (cd_lift_congr h), cd_V_ren_congr h]
  | rep x A ih => simp only [T.ren, ih (cd_lift_congr h), cd_V_ren_congr h]
  | inl x A ih => simp only [T.ren, ih h, cd_V_ren_congr h]
  | inr x A ih => simp only [T.ren, ih h, cd_V_ren_congr h]
  | case x A B ihA ihB => simp only [T.ren, ihA h, ihB h, cd_V_ren_congr h]

theorem cd_V_ren_id' {ρ : Nat → Nat} (h : ∀ i, ρ i = i) (v : V) : v.ren ρ = v := by
  cases v <;> simp [V.ren, h]

theorem cd_lift_id' {ρ : Nat → Nat} (h : ∀ i, ρ i = i) (i : Nat) : lift ρ i = i := by
  cases i <;> simp [lift, h]

theorem cd_ren_id' {ρ : Nat → Nat} (h : ∀ i, ρ i = i) (A : T) : A.ren ρ = A := by
  induction A generalizing ρ with
  | nil => rfl
  | par A B ihA ihB => simp only [T.ren, ihA h, ihB h]
  | nu A ih => simp only [T.ren, ih (cd_lift_id' h)]
  | out x y A ih => simp only [T.ren, ih h, cd_V_ren_id' h]
  | inp x A ih => simp only [T.ren, ih (cd_lift_id' h), cd_V_ren_id' h]
  | rep x A ih => simp only [T.ren, ih (cd_lift_id' h), cd_V_ren_id' h]
  | inl x A ih => simp only [T.ren, ih h, cd_V_ren_id' h]
  | inr x A ih => simp only [T.ren, ih h, cd_V_ren_id' h]
  | case x A B ihA ihB => simp only [T.ren, ihA h, ihB h, cd_V_ren_id' h]

theorem cd_V_ren_comp (f g : Nat → Nat) (v : V) : (v.ren g).ren f = v.ren (fun i => f (g i)) := by
  cases v <;> rfl

theorem cd_db_lift_comp (f g : Nat → Nat) (i : Nat) :
    lift f (lift g i) = lift (fun i => f (g i)) i := by
  cases i <;> rfl

theorem cd_ren_comp (f g : Nat → Nat) (A : T) : (A.ren g).ren f = A.ren (fun i => f (g i)) := by
  induction A generalizing f g with
  | nil => rfl
  | par A B ihA ihB => simp only [T.ren, ihA, ihB]
  | nu A ih => simp only [T.ren, ih]; exact congrArg T.nu (cd_db_ren_congr (cd_db_lift_comp f g) A)
  | out x y A ih => simp only [T.ren, ih, cd_V_ren_comp]
  | inp x A ih =>
    simp only [T.ren, ih, cd_V_ren_comp]; exact congrArg _ (cd_db_ren_congr (cd_db_lift_comp f g) A)
  | rep x A ih =>
    simp only [T.ren, ih, cd_V_ren_comp]; exact congrArg _ (cd_db_ren_congr (cd_db_lift_comp f g) A)
  | inl x A ih => simp only [T.ren, ih, cd_V_ren_comp]
  | inr x A ih => simp only [T.ren, ih, cd_V_ren_comp]
  | case x A B ihA ihB => simp only [T.ren, ihA, ihB, cd_V_ren_comp]

theorem cd_V_ren_inj {ρ : Nat → Nat} (hρ : ∀ i j, ρ i = ρ j → i = j) {v w : V}
    (h : v.ren ρ = w.ren ρ) : v = w := by
  cases v <;> cases w <;> simp [V.ren] at h ⊢ <;> first | exact h | exact hρ _ _ h

theorem cd_lift_inj {ρ : Nat → Nat} (hρ : ∀ i j, ρ i = ρ j → i = j) :
    ∀ i j, lift ρ i = lift ρ j → i = j := by
  intro i j h
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact absurd (h.symm : ρ j + 1 = 0) (Nat.succ_ne_zero _)
  | succ i =>
    cases j with
    | zero => exact absurd (h : ρ i + 1 = 0) (Nat.succ_ne_zero _)
    | succ j => exact congrArg Nat.succ (hρ _ _ (Nat.add_right_cancel (h : ρ i + 1 = ρ j + 1)))

theorem cd_ren_inj : ∀ (A : T) {B : T} {ρ : Nat → Nat}, (∀ i j, ρ i = ρ j → i = j) →
    A.ren ρ = B.ren ρ → A = B := by
  intro A
  induction A with
  | nil => intro B ρ _ h; cases B <;> simp [T.ren] at h ⊢
  | par A₁ A₂ ih₁ ih₂ =>
    intro B ρ hρ h; cases B <;> simp [T.ren] at h ⊢
    exact ⟨ih₁ hρ h.1, ih₂ hρ h.2⟩
  | nu A ih =>
    intro B ρ hρ h; cases B <;> simp [T.ren] at h ⊢
    exact ih (cd_lift_inj hρ) h
  | out x y A ih =>
    intro B ρ hρ h; cases B <;> simp [T.ren] at h ⊢
    exact ⟨cd_V_ren_inj hρ h.1, cd_V_ren_inj hρ h.2.1, ih hρ h.2.2⟩
  | inp x A ih =>
    intro B ρ hρ h; cases B <;> simp [T.ren] at h ⊢
    exact ⟨cd_V_ren_inj hρ h.1, ih (cd_lift_inj hρ) h.2⟩
  | rep x A ih =>
    intro B ρ hρ h; cases B <;> simp [T.ren] at h ⊢
    exact ⟨cd_V_ren_inj hρ h.1, ih (cd_lift_inj hρ) h.2⟩
  | inl x A ih =>
    intro B ρ hρ h; cases B <;> simp [T.ren] at h ⊢
    exact ⟨cd_V_ren_inj hρ h.1, ih hρ h.2⟩
  | inr x A ih =>
    intro B ρ hρ h; cases B <;> simp [T.ren] at h ⊢
    exact ⟨cd_V_ren_inj hρ h.1, ih hρ h.2⟩
  | case x A₁ A₂ ih₁ ih₂ =>
    intro B ρ hρ h; cases B <;> simp [T.ren] at h ⊢
    exact ⟨cd_V_ren_inj hρ h.1, ih₁ hρ h.2.1, ih₂ hρ h.2.2⟩

theorem cd_sw_ge (i : Nat) : sw (i + 2) = i + 2 := by
  have h0 : i + 2 ≠ 0 := Nat.succ_ne_zero _
  have h1 : i + 2 ≠ 1 := fun e => Nat.succ_ne_zero i (Nat.succ.inj (e : Nat.succ (i + 1) = Nat.succ 0))
  unfold sw; rw [if_neg h0, if_neg h1]

theorem cd_sw_sw (i : Nat) : sw (sw i) = i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | i + 2 => rw [cd_sw_ge, cd_sw_ge]

theorem cd_ren_sw_sw (A : T) : (A.ren sw).ren sw = A := by
  rw [cd_ren_comp]; exact cd_ren_id' cd_sw_sw A

/-! ## Names read in an environment -/

theorem cd_bump_ren (v : V) (ρ : Nat → Nat) : (v.ren ρ).bump = v.bump.ren (lift ρ) := by
  cases v <;> rfl

theorem cd_bump_eq_ren_succ (v : V) : v.bump = v.ren Nat.succ := by
  cases v <;> rfl

theorem cd_bump_ne_b0 (v : V) : v.bump ≠ .b 0 := by
  cases v <;> simp [V.bump]

theorem cd_bump_inj {v w : V} (h : v.bump = w.bump) : v = w := by
  cases v <;> cases w <;> simp_all [V.bump]

theorem cd_look_self (m : Name) (E : List Name) : look (m :: E) m = .b 0 := by
  show (if m = m then V.b 0 else (look E m).bump) = V.b 0
  rw [if_pos rfl]

theorem cd_look_ne {m n : Name} (h : n ≠ m) (E : List Name) : look (m :: E) n = (look E n).bump := by
  show (if n = m then V.b 0 else (look E n).bump) = (look E n).bump
  rw [if_neg h]

theorem cd_look_inj : ∀ {E : List Name} {a c : Name}, look E a = look E c → a = c
  | [], a, c, h => by simpa [look] using h
  | m :: E, a, c, h => by
    simp only [look] at h
    by_cases ha : a = m <;> by_cases hc : c = m
    · exact ha.trans hc.symm
    · rw [if_pos ha, if_neg hc] at h; exact absurd h.symm (cd_bump_ne_b0 _)
    · rw [if_neg ha, if_pos hc] at h; exact absurd h (cd_bump_ne_b0 _)
    · rw [if_neg ha, if_neg hc] at h; exact cd_look_inj (cd_bump_inj h)

/-! ## The nameless form of a renamed process -/

theorem cd_bind_cond {g : Name → Name} (hg : ∀ a b, g a = g b → a = b) {w : Name} {P : Proc}
    {E E' : List Name} {ρ : Nat → Nat}
    (h : ∀ n ∈ (Proc.nu w P).fn, look E' (g n) = (look E n).ren ρ) :
    ∀ n ∈ P.fn, look (g w :: E') (g n) = (look (w :: E) n).ren (lift ρ) := by
  intro n hn
  by_cases hw : n = w
  · subst hw; simp [look, V.ren, lift]
  · have hg' : g n ≠ g w := fun e => hw (hg _ _ e)
    simp only [look]
    rw [if_neg hg', if_neg hw, h n (mem_fn_nu.2 ⟨hn, hw⟩)]
    exact cd_bump_ren _ _

/-- **The nameless form of a renamed process**: renaming the names of
`P` by an injective `g` and reading it in `E′` is renaming the indices of
its nameless form in `E`, where the two readings agree on each free name. -/
theorem cd_db_mapN {g : Name → Name} (hg : ∀ a b, g a = g b → a = b) (P : Proc) :
    ∀ {E E' : List Name} {ρ : Nat → Nat},
    (∀ n ∈ P.fn, look E' (g n) = (look E n).ren ρ) → db E' (P.mapN g) = (db E P).ren ρ := by
  induction P with
  | nil => intros; rfl
  | par P Q ihP ihQ =>
    intro E E' ρ h
    simp only [Proc.mapN, db, T.ren]
    rw [ihP (fun n hn => h n (by simp [fn, hn])), ihQ (fun n hn => h n (by simp [fn, hn]))]
  | nu w P ih =>
    intro E E' ρ h
    simp only [Proc.mapN, db, T.ren]
    rw [ih (cd_bind_cond hg h)]
  | out x y P ih =>
    intro E E' ρ h
    simp only [Proc.mapN, db, T.ren]
    rw [h x (by simp [fn]), h y (by simp [fn]), ih (fun n hn => h n (by simp [fn, hn]))]
  | inp x w P ih =>
    intro E E' ρ h
    simp only [Proc.mapN, db, T.ren]
    rw [h x (by simp [fn]), ih (cd_bind_cond hg (fun n hn => h n (mem_fn_inp.2 (.inr hn))))]
  | rep x w P ih =>
    intro E E' ρ h
    simp only [Proc.mapN, db, T.ren]
    rw [h x (by simp [fn]), ih (cd_bind_cond hg (fun n hn => h n (mem_fn_rep.2 (.inr hn))))]
  | inl x P ih =>
    intro E E' ρ h
    simp only [Proc.mapN, db, T.ren]
    rw [h x (by simp [fn]), ih (fun n hn => h n (by simp [fn, hn]))]
  | inr x P ih =>
    intro E E' ρ h
    simp only [Proc.mapN, db, T.ren]
    rw [h x (by simp [fn]), ih (fun n hn => h n (by simp [fn, hn]))]
  | case x P Q ihP ihQ =>
    intro E E' ρ h
    simp only [Proc.mapN, db, T.ren]
    rw [h x (by simp [fn]), ihP (fun n hn => h n (by simp [fn, hn])),
      ihQ (fun n hn => h n (by simp [fn, hn]))]

/-- Weakening: a binder of a name that is not free shifts the indices. -/
theorem cd_db_weak {x : Name} {P : Proc} (h : x ∉ P.fn) (E : List Name) :
    db (x :: E) P = (db E P).ren Nat.succ := by
  have := cd_db_mapN (g := fun n => n) (fun _ _ e => e) P (E := E) (E' := x :: E)
    (ρ := Nat.succ) (fun n hn => by
      have hx : n ≠ x := fun e => h (e ▸ hn)
      simp only [look]; rw [if_neg hx]; exact cd_bump_eq_ren_succ _)
  rwa [mapN_id' (fun _ => rfl)] at this

/-- Exchange: two binders of distinct names exchanged exchange the two
innermost indices. -/
theorem cd_db_exch {x y : Name} (hxy : x ≠ y) (P : Proc) (E : List Name) :
    db (x :: y :: E) P = (db (y :: x :: E) P).ren sw := by
  have := cd_db_mapN (g := fun n => n) (fun _ _ e => e) P (E := y :: x :: E)
    (E' := x :: y :: E) (ρ := sw) (fun n _ => by
      by_cases hx : n = x
      · subst hx; rw [cd_look_self, cd_look_ne hxy, cd_look_self]; rfl
      · by_cases hy : n = y
        · subst hy; rw [cd_look_ne hx, cd_look_self, cd_look_self]; rfl
        · rw [cd_look_ne hx, cd_look_ne hy, cd_look_ne hy, cd_look_ne hx]
          generalize look E n = v
          cases v with
          | f m => rfl
          | b i => exact congrArg V.b (cd_sw_ge i).symm)
  rwa [mapN_id' (fun _ => rfl)] at this

/-- Renaming a binder to a name not free: the nameless form stays. -/
theorem cd_db_swap {y y' : Name} {P : Proc} (h : y' ∉ (Proc.nu y P).fn) (E : List Name) :
    db (y' :: E) (P.swap y y') = db (y :: E) P := by
  rw [swap_eq_mapN]
  have := cd_db_mapN (g := tr y y') (fun _ _ e => tr_inj e) P (E := y :: E) (E' := y' :: E)
    (ρ := fun i => i) (fun n hn => by
      rw [cd_V_ren_id' (fun _ => rfl)]
      by_cases hn' : n = y
      · subst hn'; simp [look, tr_left]
      · have hny' : n ≠ y' := fun e => h (e ▸ mem_fn_nu.2 ⟨hn, hn'⟩)
        rw [tr_of_ne hn' hny']; simp only [look]; rw [if_neg hn', if_neg hny'])
  rw [this, cd_ren_id' (fun _ => rfl)]

/-! ## "→": `≡α` and `≡ₛ` carried to nameless forms -/

theorem cd_db_alpha {P Q : Proc} (h : Alpha P Q) : ∀ E, db E P = db E Q := by
  induction h with
  | refl => intro; rfl
  | symm _ ih => intro E; exact (ih E).symm
  | trans _ _ ih₁ ih₂ => intro E; exact (ih₁ E).trans (ih₂ E)
  | nu_rn y y' P h => intro E; simp only [db]; rw [cd_db_swap h]
  | inp_rn x y y' P h =>
    intro E; simp only [db]; rw [cd_db_swap (fun hm => h (mem_fn_inp.2 (.inr hm)))]
  | rep_rn x y y' P h =>
    intro E; simp only [db]; rw [cd_db_swap (fun hm => h (mem_fn_rep.2 (.inr hm)))]
  | par _ _ ih₁ ih₂ => intro E; simp only [db, ih₁ E, ih₂ E]
  | nu y _ ih => intro E; simp only [db, ih]
  | out x y _ ih => intro E; simp only [db, ih]
  | inp x y _ ih => intro E; simp only [db, ih]
  | rep x y _ ih => intro E; simp only [db, ih]
  | inl x _ ih => intro E; simp only [db, ih]
  | inr x _ ih => intro E; simp only [db, ih]
  | case x _ _ ih₁ ih₂ => intro E; simp only [db, ih₁, ih₂]

theorem cd_tc_of_scong {P Q : Proc} (h : P ≡ₛ Q) : ∀ E, TC (db E P) (db E Q) := by
  induction h with
  | par_nil P => intro E; exact .par_nil _
  | par_comm P Q => intro E; exact .par_comm _ _
  | par_assoc P Q R => intro E; exact .par_assoc _ _ _
  | nu_nil x => intro E; exact .nu_nil
  | nu_par x P Q h => intro E; simp only [db]; rw [cd_db_weak h]; exact .nu_par _ _
  | nu_nu x y P =>
    intro E; simp only [db]
    by_cases hxy : x = y
    · subst hxy; exact .refl _
    · rw [cd_db_exch hxy]; exact .nu_nu _
  | alpha h => intro E; rw [cd_db_alpha h]; exact .refl _
  | refl => intro; exact .refl _
  | symm _ ih => intro E; exact .symm (ih E)
  | trans _ _ ih₁ ih₂ => intro E; exact .trans (ih₁ E) (ih₂ E)
  | par _ _ ih₁ ih₂ => intro E; exact .par (ih₁ E) (ih₂ E)
  | nu y _ ih => intro E; exact .nu (ih _)
  | out x y _ ih => intro E; exact .out _ _ (ih E)
  | inp x y _ ih => intro E; exact .inp _ (ih _)
  | rep x y _ ih => intro E; exact .rep _ (ih _)
  | inl x _ ih => intro E; exact .inl _ (ih E)
  | inr x _ ih => intro E; exact .inr _ (ih E)
  | case x _ _ ih₁ ih₂ => intro E; exact .case _ (ih₁ E) (ih₂ E)

/-! ## One nameless form: α-equivalent -/

/-- The size of a process. -/
def cdSize : Proc → Nat
  | .nil => 1
  | .par P Q => cdSize P + cdSize Q + 1
  | .nu _ P => cdSize P + 1
  | .out _ _ P => cdSize P + 1
  | .inp _ _ P => cdSize P + 1
  | .rep _ _ P => cdSize P + 1
  | .inl _ P => cdSize P + 1
  | .inr _ P => cdSize P + 1
  | .case _ P Q => cdSize P + cdSize Q + 1

theorem cd_size_mapN (f : Name → Name) (P : Proc) : cdSize (P.mapN f) = cdSize P := by
  induction P <;> simp [Proc.mapN, cdSize, *]

theorem cd_size_swap (a b : Name) (P : Proc) : cdSize (P.swap a b) = cdSize P := by
  rw [swap_eq_mapN, cd_size_mapN]

theorem cd_db_swap_both {y z w : Name} {P Q : Proc} {E : List Name} (hP : w ∉ P.fn)
    (hQ : w ∉ Q.fn) (h : db (y :: E) P = db (z :: E) Q) :
    db (w :: E) (P.swap y w) = db (w :: E) (Q.swap z w) := by
  rw [cd_db_swap (fun hm => hP (mem_fn_nu.1 hm).1), cd_db_swap (fun hm => hQ (mem_fn_nu.1 hm).1), h]

theorem cd_not_mem_inp {x y w : Name} {P : Proc} (hx : w ≠ x) (hP : w ∉ P.fn) :
    w ∉ (Proc.inp x y P).fn := by
  rw [mem_fn_inp]; rintro (e | hm)
  · exact hx e
  · exact hP (mem_fn_nu.1 hm).1

theorem cd_not_mem_rep {x y w : Name} {P : Proc} (hx : w ≠ x) (hP : w ∉ P.fn) :
    w ∉ (Proc.rep x y P).fn := by
  rw [mem_fn_rep]; rintro (e | hm)
  · exact hx e
  · exact hP (mem_fn_nu.1 hm).1

theorem cd_alpha_of_db_aux (n : Nat) :
    ∀ (P Q : Proc) (E : List Name), cdSize P ≤ n → db E P = db E Q → Alpha P Q := by
  induction n with
  | zero => intro P Q E hs; cases P <;> simp [cdSize] at hs
  | succ n ih =>
    intro P Q E hs h
    cases P with
    | nil => cases Q <;> simp [db] at h; exact .refl _
    | par P₁ P₂ =>
      cases Q <;> simp [db] at h
      simp only [cdSize] at hs
      exact .par (ih _ _ _ (by omega) h.1) (ih _ _ _ (by omega) h.2)
    | nu y P₁ =>
      cases Q <;> simp [db] at h
      rename_i z Q₁
      simp only [cdSize] at hs
      obtain ⟨w, hw⟩ : ∃ w, w ∉ P₁.fn ++ Q₁.fn := ⟨_, fresh_not_mem _⟩
      simp only [List.mem_append, not_or] at hw
      have hP : w ∉ (Proc.nu y P₁).fn := fun hm => hw.1 (mem_fn_nu.1 hm).1
      have hQ : w ∉ (Proc.nu z Q₁).fn := fun hm => hw.2 (mem_fn_nu.1 hm).1
      have ha := ih _ _ _ (by rw [cd_size_swap]; omega) (cd_db_swap_both hw.1 hw.2 h)
      exact .trans (.nu_rn y w P₁ hP) (.trans (.nu w ha) (.symm (.nu_rn z w Q₁ hQ)))
    | out a b P₁ =>
      cases Q <;> simp [db] at h
      simp only [cdSize] at hs
      rw [← cd_look_inj h.1, ← cd_look_inj h.2.1]
      exact .out _ _ (ih _ _ _ (by omega) h.2.2)
    | inp x y P₁ =>
      cases Q <;> simp [db] at h
      rename_i x' z Q₁
      rw [← cd_look_inj h.1]
      simp only [cdSize] at hs
      obtain ⟨w, hw⟩ : ∃ w, w ∉ x :: (P₁.fn ++ Q₁.fn) := ⟨_, fresh_not_mem _⟩
      simp only [List.mem_cons, List.mem_append, not_or] at hw
      have ha := ih _ _ _ (by rw [cd_size_swap]; omega) (cd_db_swap_both hw.2.1 hw.2.2 h.2)
      exact .trans (.inp_rn x y w P₁ (cd_not_mem_inp hw.1 hw.2.1))
        (.trans (.inp x w ha) (.symm (.inp_rn x z w Q₁ (cd_not_mem_inp hw.1 hw.2.2))))
    | rep x y P₁ =>
      cases Q <;> simp [db] at h
      rename_i x' z Q₁
      rw [← cd_look_inj h.1]
      simp only [cdSize] at hs
      obtain ⟨w, hw⟩ : ∃ w, w ∉ x :: (P₁.fn ++ Q₁.fn) := ⟨_, fresh_not_mem _⟩
      simp only [List.mem_cons, List.mem_append, not_or] at hw
      have ha := ih _ _ _ (by rw [cd_size_swap]; omega) (cd_db_swap_both hw.2.1 hw.2.2 h.2)
      exact .trans (.rep_rn x y w P₁ (cd_not_mem_rep hw.1 hw.2.1))
        (.trans (.rep x w ha) (.symm (.rep_rn x z w Q₁ (cd_not_mem_rep hw.1 hw.2.2))))
    | inl x P₁ =>
      cases Q <;> simp [db] at h
      simp only [cdSize] at hs
      rw [← cd_look_inj h.1]
      exact .inl _ (ih _ _ _ (by omega) h.2)
    | inr x P₁ =>
      cases Q <;> simp [db] at h
      simp only [cdSize] at hs
      rw [← cd_look_inj h.1]
      exact .inr _ (ih _ _ _ (by omega) h.2)
    | case x P₁ P₂ =>
      cases Q <;> simp [db] at h
      simp only [cdSize] at hs
      rw [← cd_look_inj h.1]
      exact .case _ (ih _ _ _ (by omega) h.2.1) (ih _ _ _ (by omega) h.2.2)

/-- **One nameless form, α-equivalent.** -/
theorem cd_alpha_of_db {P Q : Proc} {E : List Name} (h : db E P = db E Q) : Alpha P Q :=
  cd_alpha_of_db_aux _ P Q E (Nat.le_refl _) h

/-! ## "←": a simulation of `TC` by `≡ₛ` -/

/-- A name free in a process is mentioned in its nameless form. -/
def cdMentions (v : V) : T → Prop
  | .nil => False
  | .par A B => cdMentions v A ∨ cdMentions v B
  | .nu A => cdMentions v.bump A
  | .out x y A => x = v ∨ y = v ∨ cdMentions v A
  | .inp x A => x = v ∨ cdMentions v.bump A
  | .rep x A => x = v ∨ cdMentions v.bump A
  | .inl x A => x = v ∨ cdMentions v A
  | .inr x A => x = v ∨ cdMentions v A
  | .case x A B => x = v ∨ cdMentions v A ∨ cdMentions v B

theorem cd_V_ren_eq_b {ρ : Nat → Nat} {v : V} {i : Nat} (h : v.ren ρ = .b i) : ∃ j, ρ j = i := by
  cases v with
  | f n => simp [V.ren] at h
  | b j => exact ⟨j, by simpa [V.ren] using h⟩

theorem cd_lift_pre {ρ : Nat → Nat} {i : Nat} (h : ∃ j, lift ρ j = i + 1) : ∃ j, ρ j = i := by
  obtain ⟨j, hj⟩ := h
  cases j with
  | zero => exact absurd (hj.symm : i + 1 = 0) (Nat.succ_ne_zero _)
  | succ j => exact ⟨j, Nat.add_right_cancel (hj : ρ j + 1 = i + 1)⟩

theorem cd_mentions_ren : ∀ (A : T) {ρ : Nat → Nat} {i : Nat},
    cdMentions (.b i) (A.ren ρ) → ∃ j, ρ j = i := by
  intro A
  induction A with
  | nil => intro ρ i h; exact h.elim
  | par A B ihA ihB => intro ρ i h; exact h.elim ihA ihB
  | nu A ih =>
    intro ρ i h; simp only [T.ren, cdMentions, V.bump] at h; exact cd_lift_pre (ih h)
  | out x y A ih =>
    intro ρ i h; simp only [T.ren, cdMentions] at h
    rcases h with h | h | h
    · exact cd_V_ren_eq_b h
    · exact cd_V_ren_eq_b h
    · exact ih h
  | inp x A ih =>
    intro ρ i h; simp only [T.ren, cdMentions, V.bump] at h
    rcases h with h | h
    · exact cd_V_ren_eq_b h
    · exact cd_lift_pre (ih h)
  | rep x A ih =>
    intro ρ i h; simp only [T.ren, cdMentions, V.bump] at h
    rcases h with h | h
    · exact cd_V_ren_eq_b h
    · exact cd_lift_pre (ih h)
  | inl x A ih =>
    intro ρ i h; simp only [T.ren, cdMentions] at h
    rcases h with h | h
    · exact cd_V_ren_eq_b h
    · exact ih h
  | inr x A ih =>
    intro ρ i h; simp only [T.ren, cdMentions] at h
    rcases h with h | h
    · exact cd_V_ren_eq_b h
    · exact ih h
  | case x A B ihA ihB =>
    intro ρ i h; simp only [T.ren, cdMentions] at h
    rcases h with h | h | h
    · exact cd_V_ren_eq_b h
    · exact ihA h
    · exact ihB h

theorem cd_mentions_db : ∀ (P : Proc) {E : List Name} {n : Name}, n ∈ P.fn →
    cdMentions (look E n) (db E P) := by
  intro P
  induction P with
  | nil => intro E n h; simp [fn] at h
  | par P Q ihP ihQ =>
    intro E n h; simp only [fn, List.mem_append] at h; simp only [db, cdMentions]
    exact h.imp ihP ihQ
  | nu w P ih =>
    intro E n h; rw [mem_fn_nu] at h; simp only [db, cdMentions]
    have := ih (E := w :: E) h.1
    simp only [look] at this; rwa [if_neg h.2] at this
  | out x y P ih =>
    intro E n h; simp only [fn, List.mem_cons] at h; simp only [db, cdMentions]
    rcases h with rfl | rfl | h
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (ih h))
  | inp x w P ih =>
    intro E n h; rw [mem_fn_inp, mem_fn_nu] at h; simp only [db, cdMentions]
    rcases h with rfl | h
    · exact .inl rfl
    · have := ih (E := w :: E) h.1
      simp only [look] at this; rw [if_neg h.2] at this; exact .inr this
  | rep x w P ih =>
    intro E n h; rw [mem_fn_rep, mem_fn_nu] at h; simp only [db, cdMentions]
    rcases h with rfl | h
    · exact .inl rfl
    · have := ih (E := w :: E) h.1
      simp only [look] at this; rw [if_neg h.2] at this; exact .inr this
  | inl x P ih =>
    intro E n h; simp only [fn, List.mem_cons] at h; simp only [db, cdMentions]
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (ih h)
  | inr x P ih =>
    intro E n h; simp only [fn, List.mem_cons] at h; simp only [db, cdMentions]
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (ih h)
  | case x P Q ihP ihQ =>
    intro E n h; simp only [fn, List.mem_cons, List.mem_append] at h; simp only [db, cdMentions]
    rcases h with rfl | h | h
    · exact .inl rfl
    · exact .inr (.inl (ihP h))
    · exact .inr (.inr (ihQ h))

/-- A nameless form that is a shift does not mention the innermost
binder: its name is not free. -/
theorem cd_not_mem_of_db {y : Name} {E : List Name} {A : Proc} {D : T}
    (h : db (y :: E) A = D.ren Nat.succ) : y ∉ A.fn := by
  intro hm
  have := cd_mentions_db A (E := y :: E) hm
  rw [h] at this
  rw [cd_look_self] at this
  obtain ⟨j, hj⟩ := cd_mentions_ren D this
  exact Nat.succ_ne_zero j hj

/-- Each process read as `D₁` is congruent to one read as `D₂`. -/
def cdSim (D₁ D₂ : T) : Prop :=
  ∀ (E : List Name) (P : Proc), db E P = D₁ → ∃ Q, db E Q = D₂ ∧ P ≡ₛ Q

theorem cd_sim_refl (D : T) : cdSim D D := fun _ P h => ⟨P, h, .refl P⟩

theorem cd_sim_trans {A B C : T} (h₁ : cdSim A B) (h₂ : cdSim B C) : cdSim A C := by
  intro E P h
  obtain ⟨Q, hQ, e⟩ := h₁ E P h
  obtain ⟨R, hR, e'⟩ := h₂ E Q hQ
  exact ⟨R, hR, .trans e e'⟩

theorem cd_sim_par_nil_l (A : T) : cdSim (.par A .nil) A := by
  intro E P hP
  cases P <;> simp [db] at hP
  rename_i P₁ P₂
  obtain ⟨h₁, h₂⟩ := hP
  cases P₂ <;> simp [db] at h₂
  exact ⟨P₁, h₁, .par_nil _⟩

theorem cd_sim_par_nil_r (A : T) : cdSim A (.par A .nil) :=
  fun E P hP => ⟨.par P .nil, by simp [db, hP], .symm (.par_nil _)⟩

theorem cd_sim_par_comm (A B : T) : cdSim (.par A B) (.par B A) := by
  intro E P hP
  cases P <;> simp [db] at hP
  rename_i P₁ P₂
  exact ⟨.par P₂ P₁, by simp [db, hP.1, hP.2], .par_comm _ _⟩

theorem cd_sim_par_assoc_l (A B C : T) : cdSim (.par A (.par B C)) (.par (.par A B) C) := by
  intro E P hP
  cases P <;> simp [db] at hP
  rename_i P₁ X
  obtain ⟨h₁, h⟩ := hP
  cases X <;> simp [db] at h
  rename_i P₂ P₃
  exact ⟨.par (.par P₁ P₂) P₃, by simp [db, h₁, h.1, h.2], .par_assoc _ _ _⟩

theorem cd_sim_par_assoc_r (A B C : T) : cdSim (.par (.par A B) C) (.par A (.par B C)) := by
  intro E P hP
  cases P <;> simp [db] at hP
  rename_i X P₃
  obtain ⟨h, h₃⟩ := hP
  cases X <;> simp [db] at h
  rename_i P₁ P₂
  exact ⟨.par P₁ (.par P₂ P₃), by simp [db, h₃, h.1, h.2], .symm (.par_assoc _ _ _)⟩

theorem cd_sim_nu_nil_l : cdSim (.nu .nil) .nil := by
  intro E P hP
  cases P <;> simp [db] at hP
  rename_i y P₁
  cases P₁ <;> simp [db] at hP
  exact ⟨.nil, rfl, .nu_nil y⟩

theorem cd_sim_nu_nil_r : cdSim .nil (.nu .nil) := by
  intro E P hP
  cases P <;> simp [db] at hP
  exact ⟨.nu 0 .nil, rfl, .symm (.nu_nil 0)⟩

theorem cd_sim_nu_par_l (A B : T) : cdSim (.par A (.nu B)) (.nu (.par (A.ren Nat.succ) B)) := by
  intro E P hP
  cases P <;> simp [db] at hP
  rename_i P₁ X
  obtain ⟨h₁, h₂⟩ := hP
  cases X <;> simp [db] at h₂
  rename_i y P₂
  obtain ⟨w, hw⟩ : ∃ w, w ∉ P₁.fn ++ P₂.fn := ⟨_, fresh_not_mem _⟩
  simp only [List.mem_append, not_or] at hw
  have hw₂ : w ∉ (Proc.nu y P₂).fn := fun hm => hw.2 (mem_fn_nu.1 hm).1
  refine ⟨.nu w (.par P₁ (P₂.swap y w)), ?_, ?_⟩
  · simp only [db]; rw [cd_db_weak hw.1, cd_db_swap hw₂, h₁, h₂]
  · exact .trans (.par (.refl _) (.alpha (.nu_rn y w P₂ hw₂))) (.nu_par w P₁ _ hw.1)

theorem cd_sim_nu_par_r (A B : T) : cdSim (.nu (.par (A.ren Nat.succ) B)) (.par A (.nu B)) := by
  intro E P hP
  cases P <;> simp [db] at hP
  rename_i y X
  cases X <;> simp [db] at hP
  rename_i P₁ P₂
  obtain ⟨h₁, h₂⟩ := hP
  have hy : y ∉ P₁.fn := cd_not_mem_of_db h₁
  have h₁' : db E P₁ = A :=
    cd_ren_inj _ (fun _ _ e => Nat.succ.inj e) ((cd_db_weak hy E).symm.trans h₁)
  exact ⟨.par P₁ (.nu y P₂), by simp [db, h₁', h₂], .symm (.nu_par y P₁ P₂ hy)⟩

theorem cd_sim_nu_nu (A : T) : cdSim (.nu (.nu A)) (.nu (.nu (A.ren sw))) := by
  have key : ∀ (E : List Name) (x y : Name) (R : Proc), x ≠ y → db (y :: x :: E) R = A →
      ∃ Q, db E Q = .nu (.nu (A.ren sw)) ∧ (Proc.nu x (.nu y R)) ≡ₛ Q := by
    intro E x y R hxy h
    refine ⟨.nu y (.nu x R), ?_, .nu_nu x y R⟩
    simp only [db]; rw [cd_db_exch hxy, h]
  intro E P hP
  cases P <;> simp [db] at hP
  rename_i x X
  cases X <;> simp [db] at hP
  rename_i y R
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨w, hw⟩ : ∃ w, w ∉ x :: R.fn := ⟨_, fresh_not_mem _⟩
    simp only [List.mem_cons, not_or] at hw
    have hwn : w ∉ (Proc.nu x R).fn := fun hm => hw.2 (mem_fn_nu.1 hm).1
    have hα : Alpha (.nu x (.nu x R)) (.nu x (.nu w (R.swap x w))) := .nu x (.nu_rn x w R hwn)
    obtain ⟨Q, hQ, e⟩ := key E x w (R.swap x w) (Ne.symm hw.1) (by rw [cd_db_swap hwn]; exact hP)
    exact ⟨Q, hQ, .trans (.alpha hα) e⟩
  · exact key E x y R hxy hP

theorem cd_sim_par {A A' B B' : T} (h₁ : cdSim A A') (h₂ : cdSim B B') :
    cdSim (.par A B) (.par A' B') := by
  intro E P hP
  cases P <;> simp [db] at hP
  rename_i P₁ P₂
  obtain ⟨Q₁, hQ₁, e₁⟩ := h₁ E P₁ hP.1
  obtain ⟨Q₂, hQ₂, e₂⟩ := h₂ E P₂ hP.2
  exact ⟨.par Q₁ Q₂, by simp [db, hQ₁, hQ₂], .par e₁ e₂⟩

theorem cd_sim_nu {A A' : T} (h : cdSim A A') : cdSim (.nu A) (.nu A') := by
  intro E P hP
  cases P <;> simp [db] at hP
  rename_i y P₁
  obtain ⟨Q₁, hQ₁, e⟩ := h (y :: E) P₁ hP
  exact ⟨.nu y Q₁, by simp [db, hQ₁], .nu y e⟩

theorem cd_sim_out (x y : V) {A A' : T} (h : cdSim A A') : cdSim (.out x y A) (.out x y A') := by
  intro E P hP
  cases P <;> simp [db] at hP
  rename_i a b P₁
  obtain ⟨ha, hb, hP₁⟩ := hP
  obtain ⟨Q₁, hQ₁, e⟩ := h E P₁ hP₁
  exact ⟨.out a b Q₁, by simp [db, ha, hb, hQ₁], .out a b e⟩

theorem cd_sim_inp (x : V) {A A' : T} (h : cdSim A A') : cdSim (.inp x A) (.inp x A') := by
  intro E P hP
  cases P <;> simp [db] at hP
  rename_i a w P₁
  obtain ⟨ha, hP₁⟩ := hP
  obtain ⟨Q₁, hQ₁, e⟩ := h (w :: E) P₁ hP₁
  exact ⟨.inp a w Q₁, by simp [db, ha, hQ₁], .inp a w e⟩

theorem cd_sim_rep (x : V) {A A' : T} (h : cdSim A A') : cdSim (.rep x A) (.rep x A') := by
  intro E P hP
  cases P <;> simp [db] at hP
  rename_i a w P₁
  obtain ⟨ha, hP₁⟩ := hP
  obtain ⟨Q₁, hQ₁, e⟩ := h (w :: E) P₁ hP₁
  exact ⟨.rep a w Q₁, by simp [db, ha, hQ₁], .rep a w e⟩

theorem cd_sim_inl (x : V) {A A' : T} (h : cdSim A A') : cdSim (.inl x A) (.inl x A') := by
  intro E P hP
  cases P <;> simp [db] at hP
  rename_i a P₁
  obtain ⟨ha, hP₁⟩ := hP
  obtain ⟨Q₁, hQ₁, e⟩ := h E P₁ hP₁
  exact ⟨.inl a Q₁, by simp [db, ha, hQ₁], .inl a e⟩

theorem cd_sim_inr (x : V) {A A' : T} (h : cdSim A A') : cdSim (.inr x A) (.inr x A') := by
  intro E P hP
  cases P <;> simp [db] at hP
  rename_i a P₁
  obtain ⟨ha, hP₁⟩ := hP
  obtain ⟨Q₁, hQ₁, e⟩ := h E P₁ hP₁
  exact ⟨.inr a Q₁, by simp [db, ha, hQ₁], .inr a e⟩

theorem cd_sim_case (x : V) {A A' B B' : T} (h₁ : cdSim A A') (h₂ : cdSim B B') :
    cdSim (.case x A B) (.case x A' B') := by
  intro E P hP
  cases P <;> simp [db] at hP
  rename_i a P₁ P₂
  obtain ⟨ha, hP₁, hP₂⟩ := hP
  obtain ⟨Q₁, hQ₁, e₁⟩ := h₁ E P₁ hP₁
  obtain ⟨Q₂, hQ₂, e₂⟩ := h₂ E P₂ hP₂
  exact ⟨.case a Q₁ Q₂, by simp [db, ha, hQ₁, hQ₂], .case a e₁ e₂⟩

/-- **The simulation**, both ways at once. -/
theorem cd_sim_of_tc {D₁ D₂ : T} (h : TC D₁ D₂) : cdSim D₁ D₂ ∧ cdSim D₂ D₁ := by
  induction h with
  | par_nil A => exact ⟨cd_sim_par_nil_l A, cd_sim_par_nil_r A⟩
  | par_comm A B => exact ⟨cd_sim_par_comm A B, cd_sim_par_comm B A⟩
  | par_assoc A B C => exact ⟨cd_sim_par_assoc_l A B C, cd_sim_par_assoc_r A B C⟩
  | nu_nil => exact ⟨cd_sim_nu_nil_l, cd_sim_nu_nil_r⟩
  | nu_par A B => exact ⟨cd_sim_nu_par_l A B, cd_sim_nu_par_r A B⟩
  | nu_nu A =>
    refine ⟨cd_sim_nu_nu A, ?_⟩
    have := cd_sim_nu_nu (A.ren sw)
    rwa [cd_ren_sw_sw] at this
  | refl A => exact ⟨cd_sim_refl A, cd_sim_refl A⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨cd_sim_trans ih₁.1 ih₂.1, cd_sim_trans ih₂.2 ih₁.2⟩
  | par _ _ ih₁ ih₂ => exact ⟨cd_sim_par ih₁.1 ih₂.1, cd_sim_par ih₁.2 ih₂.2⟩
  | nu _ ih => exact ⟨cd_sim_nu ih.1, cd_sim_nu ih.2⟩
  | out x y _ ih => exact ⟨cd_sim_out x y ih.1, cd_sim_out x y ih.2⟩
  | inp x _ ih => exact ⟨cd_sim_inp x ih.1, cd_sim_inp x ih.2⟩
  | rep x _ ih => exact ⟨cd_sim_rep x ih.1, cd_sim_rep x ih.2⟩
  | inl x _ ih => exact ⟨cd_sim_inl x ih.1, cd_sim_inl x ih.2⟩
  | inr x _ ih => exact ⟨cd_sim_inr x ih.1, cd_sim_inr x ih.2⟩
  | case x _ _ ih₁ ih₂ => exact ⟨cd_sim_case x ih₁.1 ih₂.1, cd_sim_case x ih₁.2 ih₂.2⟩

end PiDILL.CD

namespace PiDILL

open CD

/-- **G8c, part N**: structural congruence of processes is structural
congruence of their nameless forms. -/
theorem cd_scong_iff_tc (P Q : Proc) : P ≡ₛ Q ↔ CD.TC (CD.db [] P) (CD.db [] Q) := by
  constructor
  · intro h; exact cd_tc_of_scong h []
  · intro h
    obtain ⟨Q', hQ', e⟩ := (cd_sim_of_tc h).1 [] P rfl
    exact .trans e (.alpha (cd_alpha_of_db hQ'))

end PiDILL

#axioms_within_file [propext, Quot.sound]
