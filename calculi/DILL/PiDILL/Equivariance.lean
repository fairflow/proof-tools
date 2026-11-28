/-
Equivariance of the process layer: a transposition of names commutes
with renaming and preserves `≡α` and `≡`; a swap of two names that are not
free is `≡α` the identity; renaming a free name to one that occurs nowhere
is `≡α` a swap; `≡α` is inverted by the shape of a process; any process
is `≡α` one whose bound names avoid a given list.  Lemmas towards G3
(`SubjectReduction`), brief 2-2.  Theory file: it ends with its bound on
axioms.
-/
import PiDILL.Basic

namespace PiDILL

open DILL Proc

/-! ## Transpositions -/

theorem tr_left (a b : Name) : tr a b a = b := by simp [tr]

theorem tr_right (a b : Name) : tr a b b = a := by
  unfold tr; by_cases h : b = a <;> simp [h]

theorem tr_of_ne {a b n : Name} (ha : n ≠ a) (hb : n ≠ b) : tr a b n = n := by
  simp [tr, ha, hb]

theorem tr_inj {a b n m : Name} (h : tr a b n = tr a b m) : n = m := by
  have := congrArg (tr a b) h; rwa [tr_tr, tr_tr] at this

theorem tr_comm (a b n : Name) : tr a b n = tr b a n := by
  simp only [tr]; repeat' split
  all_goals simp_all

theorem tr_self (a n : Name) : tr a a n = n := by
  simp only [tr]; repeat' split
  all_goals simp_all

theorem tr_conj (a b c d n : Name) :
    tr a b (tr c d n) = tr (tr a b c) (tr a b d) (tr a b n) := by
  simp only [tr]; repeat' split
  all_goals simp_all

/-! ## Every name mapped by a function -/

/-- Every name of `P`, bound or free, mapped by `f`. -/
def Proc.mapN (f : Name → Name) : Proc → Proc
  | .nil => .nil
  | .par P Q => .par (P.mapN f) (Q.mapN f)
  | .nu w P => .nu (f w) (P.mapN f)
  | .out x y P => .out (f x) (f y) (P.mapN f)
  | .inp x w P => .inp (f x) (f w) (P.mapN f)
  | .rep x w P => .rep (f x) (f w) (P.mapN f)
  | .inl x P => .inl (f x) (P.mapN f)
  | .inr x P => .inr (f x) (P.mapN f)
  | .case x P Q => .case (f x) (P.mapN f) (Q.mapN f)

theorem swap_eq_mapN (a b : Name) (P : Proc) : P.swap a b = P.mapN (tr a b) := by
  induction P <;> simp_all [swap, mapN]

theorem mapN_mapN (f g : Name → Name) (P : Proc) :
    (P.mapN g).mapN f = P.mapN (fun n => f (g n)) := by
  induction P <;> simp_all [mapN]

theorem mapN_id' {f : Name → Name} (h : ∀ n, f n = n) (P : Proc) : P.mapN f = P := by
  induction P <;> simp_all [mapN]

theorem mapN_congr {f g : Name → Name} (h : ∀ n, f n = g n) (P : Proc) :
    P.mapN f = P.mapN g := by
  induction P <;> simp_all [mapN]

/-! ## Swaps -/

theorem swap_swap (a b : Name) (P : Proc) : (P.swap a b).swap a b = P := by
  rw [swap_eq_mapN, swap_eq_mapN, mapN_mapN]; exact mapN_id' (fun n => tr_tr a b n) P

theorem swap_comm (a b : Name) (P : Proc) : P.swap a b = P.swap b a := by
  rw [swap_eq_mapN, swap_eq_mapN]; exact mapN_congr (tr_comm a b) P

theorem swap_self (a : Name) (P : Proc) : P.swap a a = P := by
  rw [swap_eq_mapN]; exact mapN_id' (tr_self a) P

theorem swap_conj (a b c d : Name) (P : Proc) :
    (P.swap c d).swap a b = (P.swap a b).swap (tr a b c) (tr a b d) := by
  simp only [swap_eq_mapN, mapN_mapN]; exact mapN_congr (fun n => tr_conj a b c d n) P

theorem mem_bn_swap (a b n : Name) (P : Proc) : n ∈ (P.swap a b).bn ↔ tr a b n ∈ P.bn := by
  induction P generalizing n <;> simp_all [swap, bn, eq_tr_iff]

theorem mem_fn_nu {y n : Name} {P : Proc} : n ∈ (Proc.nu y P).fn ↔ n ∈ P.fn ∧ n ≠ y := by
  simp [fn, List.mem_filter]

theorem not_mem_fn_nu {y n : Name} {P : Proc} (h : n ∉ (Proc.nu y P).fn) (hn : n ≠ y) :
    n ∉ P.fn := fun hm => h (mem_fn_nu.2 ⟨hm, hn⟩)

theorem mem_fn_inp {x y n : Name} {P : Proc} :
    n ∈ (Proc.inp x y P).fn ↔ n = x ∨ n ∈ (Proc.nu y P).fn := by
  simp [fn, List.mem_filter]

theorem mem_fn_rep {x y n : Name} {P : Proc} :
    n ∈ (Proc.rep x y P).fn ↔ n = x ∨ n ∈ (Proc.nu y P).fn := by
  simp [fn, List.mem_filter]

/-! ## Swap and renaming -/

theorem tr_sub (a b x y n : Name) :
    tr a b (Proc.sub x y n) = Proc.sub (tr a b x) (tr a b y) (tr a b n) := by
  unfold Proc.sub; by_cases h : n = y
  · simp [h]
  · have : tr a b n ≠ tr a b y := fun e => h (tr_inj e)
    simp [h, this]

theorem swap_rename (a b x y : Name) (P : Proc) :
    (P.rename x y).swap a b = (P.swap a b).rename (tr a b x) (tr a b y) := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => simp [rename, swap, ihP, ihQ]
  | nu w P ih =>
    by_cases h : w = y
    · subst h; simp [rename, swap]
    · have : tr a b w ≠ tr a b y := fun e => h (tr_inj e)
      simp [rename, swap, h, this, ih]
  | out c d P ih => simp [rename, swap, ih, tr_sub]
  | inp c w P ih =>
    by_cases h : w = y
    · subst h; simp [rename, swap, tr_sub]
    · have : tr a b w ≠ tr a b y := fun e => h (tr_inj e)
      simp [rename, swap, h, this, ih, tr_sub]
  | rep c w P ih =>
    by_cases h : w = y
    · subst h; simp [rename, swap, tr_sub]
    · have : tr a b w ≠ tr a b y := fun e => h (tr_inj e)
      simp [rename, swap, h, this, ih, tr_sub]
  | inl c P ih => simp [rename, swap, ih, tr_sub]
  | inr c P ih => simp [rename, swap, ih, tr_sub]
  | case c P Q ihP ihQ => simp [rename, swap, ihP, ihQ, tr_sub]

theorem sub_of_ne {x y n : Name} (h : n ≠ y) : Proc.sub x y n = n := by simp [Proc.sub, h]

theorem sub_self' (y n : Name) : Proc.sub y y n = n := by
  unfold Proc.sub; by_cases h : n = y <;> simp [h]

/-- Renaming a name that is not free changes nothing. -/
theorem rename_of_not_mem {x y : Name} {P : Proc} (h : y ∉ P.fn) : P.rename x y = P := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ =>
    simp only [fn, List.mem_append, not_or] at h; simp [rename, ihP h.1, ihQ h.2]
  | nu w P ih =>
    unfold rename; split
    · rfl
    · next hw => rw [ih (not_mem_fn_nu h (Ne.symm hw))]
  | out a b P ih =>
    simp only [fn, List.mem_cons, not_or] at h
    simp [rename, sub_of_ne (Ne.symm h.1), sub_of_ne (Ne.symm h.2.1), ih h.2.2]
  | inp a w P ih =>
    rw [mem_fn_inp, not_or] at h
    unfold rename; split
    · rw [sub_of_ne (Ne.symm h.1)]
    · next hw => rw [sub_of_ne (Ne.symm h.1), ih (not_mem_fn_nu h.2 (Ne.symm hw))]
  | rep a w P ih =>
    rw [mem_fn_rep, not_or] at h
    unfold rename; split
    · rw [sub_of_ne (Ne.symm h.1)]
    · next hw => rw [sub_of_ne (Ne.symm h.1), ih (not_mem_fn_nu h.2 (Ne.symm hw))]
  | inl a P ih =>
    simp only [fn, List.mem_cons, not_or] at h
    simp [rename, sub_of_ne (Ne.symm h.1), ih h.2]
  | inr a P ih =>
    simp only [fn, List.mem_cons, not_or] at h
    simp [rename, sub_of_ne (Ne.symm h.1), ih h.2]
  | case a P Q ihP ihQ =>
    simp only [fn, List.mem_cons, List.mem_append, not_or] at h
    simp [rename, sub_of_ne (Ne.symm h.1), ihP h.2.1, ihQ h.2.2]

theorem rename_same (y : Name) (P : Proc) : P.rename y y = P := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => simp [rename, ihP, ihQ]
  | nu w P ih => unfold rename; split <;> simp [ih]
  | out a b P ih => simp [rename, sub_self', ih]
  | inp a w P ih => unfold rename; split <;> simp [ih, sub_self']
  | rep a w P ih => unfold rename; split <;> simp [ih, sub_self']
  | inl a P ih => simp [rename, sub_self', ih]
  | inr a P ih => simp [rename, sub_self', ih]
  | case a P Q ihP ihQ => simp [rename, sub_self', ihP, ihQ]

/-! ## Swap preserves `≡α` and `≡` -/

theorem Alpha.swap {P Q : Proc} (h : Alpha P Q) (a b : Name) :
    Alpha (P.swap a b) (Q.swap a b) := by
  induction h with
  | refl P => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | nu_rn y y' P h =>
    simp only [Proc.swap]; rw [swap_conj]
    apply Alpha.nu_rn
    show tr a b y' ∉ ((Proc.nu y P).swap a b).fn
    rw [mem_fn_swap, tr_tr]; exact h
  | inp_rn x y y' P h =>
    simp only [Proc.swap]; rw [swap_conj]
    apply Alpha.inp_rn
    show tr a b y' ∉ ((Proc.inp x y P).swap a b).fn
    rw [mem_fn_swap, tr_tr]; exact h
  | rep_rn x y y' P h =>
    simp only [Proc.swap]; rw [swap_conj]
    apply Alpha.rep_rn
    show tr a b y' ∉ ((Proc.rep x y P).swap a b).fn
    rw [mem_fn_swap, tr_tr]; exact h
  | par _ _ ih₁ ih₂ => exact .par ih₁ ih₂
  | nu y _ ih => exact .nu _ ih
  | out x y _ ih => exact .out _ _ ih
  | inp x y _ ih => exact .inp _ _ ih
  | rep x y _ ih => exact .rep _ _ ih
  | inl x _ ih => exact .inl _ ih
  | inr x _ ih => exact .inr _ ih
  | case x _ _ ih₁ ih₂ => exact .case _ ih₁ ih₂

theorem SCong.swap {P Q : Proc} (h : P ≡ₛ Q) (a b : Name) : P.swap a b ≡ₛ Q.swap a b := by
  induction h with
  | par_nil P => exact .par_nil _
  | par_comm P Q => exact .par_comm _ _
  | par_assoc P Q R => exact .par_assoc _ _ _
  | nu_nil x => exact .nu_nil _
  | nu_par x P Q h =>
    apply SCong.nu_par
    rw [mem_fn_swap, tr_tr]; exact h
  | nu_nu x y P => exact .nu_nu _ _ _
  | alpha h => exact .alpha (h.swap a b)
  | refl P => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | par _ _ ih₁ ih₂ => exact .par ih₁ ih₂
  | nu y _ ih => exact .nu _ ih
  | out x y _ ih => exact .out _ _ ih
  | inp x y _ ih => exact .inp _ _ ih
  | rep x y _ ih => exact .rep _ _ ih
  | inl x _ ih => exact .inl _ ih
  | inr x _ ih => exact .inr _ ih
  | case x _ _ ih₁ ih₂ => exact .case _ ih₁ ih₂

/-! ## A swap of names that are not free is `≡α` the identity -/

theorem swap_fresh {a b : Name} {P : Proc} (ha : a ∉ P.fn) (hb : b ∉ P.fn) :
    Alpha (P.swap a b) P := by
  induction P with
  | nil => exact .refl _
  | par P Q ihP ihQ =>
    simp only [fn, List.mem_append, not_or] at ha hb
    exact .par (ihP ha.1 hb.1) (ihQ ha.2 hb.2)
  | nu w P ih =>
    simp only [Proc.swap]
    by_cases hwa : w = a
    · subst hwa; rw [tr_left]; exact .symm (.nu_rn w b P hb)
    · by_cases hwb : w = b
      · subst hwb; rw [tr_right, swap_comm]; exact .symm (.nu_rn w a P ha)
      · rw [tr_of_ne hwa hwb]
        exact .nu w (ih (not_mem_fn_nu ha (Ne.symm hwa)) (not_mem_fn_nu hb (Ne.symm hwb)))
  | out x y P ih =>
    simp only [fn, List.mem_cons, not_or] at ha hb
    simp only [Proc.swap]
    rw [tr_of_ne (Ne.symm ha.1) (Ne.symm hb.1), tr_of_ne (Ne.symm ha.2.1) (Ne.symm hb.2.1)]
    exact .out x y (ih ha.2.2 hb.2.2)
  | inp x w P ih =>
    have ha' := ha; have hb' := hb
    rw [mem_fn_inp, not_or] at ha' hb'
    simp only [Proc.swap]
    rw [tr_of_ne (Ne.symm ha'.1) (Ne.symm hb'.1)]
    by_cases hwa : w = a
    · subst hwa; rw [tr_left]; exact .symm (.inp_rn x w b P hb)
    · by_cases hwb : w = b
      · subst hwb; rw [tr_right, swap_comm]; exact .symm (.inp_rn x w a P ha)
      · rw [tr_of_ne hwa hwb]
        exact .inp x w (ih (not_mem_fn_nu ha'.2 (Ne.symm hwa)) (not_mem_fn_nu hb'.2 (Ne.symm hwb)))
  | rep x w P ih =>
    have ha' := ha; have hb' := hb
    rw [mem_fn_rep, not_or] at ha' hb'
    simp only [Proc.swap]
    rw [tr_of_ne (Ne.symm ha'.1) (Ne.symm hb'.1)]
    by_cases hwa : w = a
    · subst hwa; rw [tr_left]; exact .symm (.rep_rn x w b P hb)
    · by_cases hwb : w = b
      · subst hwb; rw [tr_right, swap_comm]; exact .symm (.rep_rn x w a P ha)
      · rw [tr_of_ne hwa hwb]
        exact .rep x w (ih (not_mem_fn_nu ha'.2 (Ne.symm hwa)) (not_mem_fn_nu hb'.2 (Ne.symm hwb)))
  | inl x P ih =>
    simp only [fn, List.mem_cons, not_or] at ha hb
    simp only [Proc.swap]; rw [tr_of_ne (Ne.symm ha.1) (Ne.symm hb.1)]
    exact .inl x (ih ha.2 hb.2)
  | inr x P ih =>
    simp only [fn, List.mem_cons, not_or] at ha hb
    simp only [Proc.swap]; rw [tr_of_ne (Ne.symm ha.1) (Ne.symm hb.1)]
    exact .inr x (ih ha.2 hb.2)
  | case x P Q ihP ihQ =>
    simp only [fn, List.mem_cons, List.mem_append, not_or] at ha hb
    simp only [Proc.swap]; rw [tr_of_ne (Ne.symm ha.1) (Ne.symm hb.1)]
    exact .case x (ihP ha.2.1 hb.2.1) (ihQ ha.2.2 hb.2.2)

/-! ## Fresh names -/


/-- A name not in the list. -/
def fresh (l : List Name) : Name := l.foldr max 0 + 1

theorem lt_fresh {l : List Name} {n : Name} (h : n ∈ l) : n < fresh l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [fresh, List.foldr] at ih ⊢
    rcases List.mem_cons.1 h with h | h
    · subst h; exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
    · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ (ih h)) (Nat.le_max_right _ _))

theorem fresh_not_mem (l : List Name) : fresh l ∉ l := fun h => Nat.lt_irrefl _ (lt_fresh h)

/-- The identity behind `nu_rn`: swapping in a third name `w` after a
renaming of the binder. -/
theorem alpha_swap_rn {y y' w : Name} {P : Proc} (hy' : y' ∉ (Proc.nu y P).fn)
    (hw : w ∉ (Proc.nu y P).fn) : Alpha (P.swap y w) ((P.swap y y').swap y' w) := by
  by_cases e1 : y' = y
  · subst e1; rw [swap_self]; exact .refl _
  by_cases e2 : w = y
  · subst e2; rw [swap_self, swap_comm y' w, swap_swap]; exact .refl _
  by_cases e3 : w = y'
  · subst e3; rw [swap_self]; exact .refl _
  have key : (P.swap y y').swap y' w = (P.swap y w).swap y y' := by
    simp only [swap_eq_mapN, mapN_mapN]; apply mapN_congr; intro n
    simp only [tr]; repeat' split
    all_goals simp_all
  rw [key]
  apply Alpha.symm
  apply swap_fresh
  · rw [mem_fn_swap, tr_left]; exact not_mem_fn_nu hw e2
  · rw [mem_fn_swap, tr_of_ne e1 (Ne.symm e3)]; exact not_mem_fn_nu hy' e1

/-- The renaming of an input's binder, without the source's condition
that the new name differ from the subject: through a third, fresh name. -/
theorem Alpha.inp_rn' (x y y' : Name) (P : Proc) (h : y' ∉ (Proc.nu y P).fn) :
    Alpha (.inp x y P) (.inp x y' (P.swap y y')) := by
  have hw := fresh_not_mem (x :: y :: y' :: P.fn)
  generalize fresh (x :: y :: y' :: P.fn) = w at hw
  simp only [List.mem_cons, not_or] at hw
  have hw1 : w ∉ (Proc.inp x y P).fn := by
    rw [mem_fn_inp]; rintro (e | hm)
    · exact hw.1 e
    · exact hw.2.2.2 (mem_fn_nu.1 hm).1
  have hw2 : w ∉ (Proc.inp x y' (P.swap y y')).fn := by
    rw [mem_fn_inp]; rintro (e | hm)
    · exact hw.1 e
    · have := (mem_fn_nu.1 hm).1
      rw [mem_fn_swap, tr_of_ne hw.2.1 hw.2.2.1] at this; exact hw.2.2.2 this
  have hwn : w ∉ (Proc.nu y P).fn := fun hm => hw.2.2.2 (mem_fn_nu.1 hm).1
  exact .trans (.inp_rn x y w P hw1)
    (.trans (.inp x w (alpha_swap_rn h hwn)) (.symm (.inp_rn x y' w _ hw2)))

theorem Alpha.rep_rn' (x y y' : Name) (P : Proc) (h : y' ∉ (Proc.nu y P).fn) :
    Alpha (.rep x y P) (.rep x y' (P.swap y y')) := by
  have hw := fresh_not_mem (x :: y :: y' :: P.fn)
  generalize fresh (x :: y :: y' :: P.fn) = w at hw
  simp only [List.mem_cons, not_or] at hw
  have hw1 : w ∉ (Proc.rep x y P).fn := by
    rw [mem_fn_rep]; rintro (e | hm)
    · exact hw.1 e
    · exact hw.2.2.2 (mem_fn_nu.1 hm).1
  have hw2 : w ∉ (Proc.rep x y' (P.swap y y')).fn := by
    rw [mem_fn_rep]; rintro (e | hm)
    · exact hw.1 e
    · have := (mem_fn_nu.1 hm).1
      rw [mem_fn_swap, tr_of_ne hw.2.1 hw.2.2.1] at this; exact hw.2.2.2 this
  have hwn : w ∉ (Proc.nu y P).fn := fun hm => hw.2.2.2 (mem_fn_nu.1 hm).1
  exact .trans (.rep_rn x y w P hw1)
    (.trans (.rep x w (alpha_swap_rn h hwn)) (.symm (.rep_rn x y' w _ hw2)))

/-! ## Renaming to a name that occurs nowhere is a swap, up to `≡α` -/

theorem sub_eq_tr {y z a : Name} (ha : a ≠ y) : Proc.sub y z a = tr z y a := by
  unfold Proc.sub tr; by_cases h : a = z <;> simp [h, ha]

/-- `P{y/z} ≡α P` with `z` and `y` exchanged, when `y` is neither free nor
bound in `P`. -/
theorem rename_alpha_swap {y z : Name} {P : Proc} (hf : y ∉ P.fn) (hb : y ∉ P.bn) :
    Alpha (P.rename y z) (P.swap z y) := by
  induction P with
  | nil => exact .refl _
  | par P Q ihP ihQ =>
    simp only [fn, bn, List.mem_append, not_or] at hf hb
    exact .par (ihP hf.1 hb.1) (ihQ hf.2 hb.2)
  | nu w P ih =>
    simp only [bn, List.mem_cons, not_or] at hb
    unfold rename; simp only [Proc.swap]
    split
    · next hw => subst hw; rw [tr_left]; exact .nu_rn w y P hf
    · next hw =>
      rw [tr_of_ne hw (fun e => hb.1 e.symm)]
      exact .nu w (ih (not_mem_fn_nu hf hb.1) hb.2)
  | out a b P ih =>
    simp only [fn, List.mem_cons, not_or] at hf
    simp only [bn] at hb
    simp only [rename, Proc.swap]
    rw [sub_eq_tr (Ne.symm hf.1), sub_eq_tr (Ne.symm hf.2.1)]
    exact .out _ _ (ih hf.2.2 hb)
  | inp a w P ih =>
    have hf' := hf
    rw [mem_fn_inp, not_or] at hf'
    simp only [bn, List.mem_cons, not_or] at hb
    unfold rename; simp only [Proc.swap]
    rw [sub_eq_tr (Ne.symm hf'.1)]
    split
    · next hw => subst hw; rw [tr_left]; exact .inp_rn' _ w y P hf'.2
    · next hw =>
      rw [tr_of_ne hw (fun e => hb.1 e.symm)]
      exact .inp _ w (ih (not_mem_fn_nu hf'.2 hb.1) hb.2)
  | rep a w P ih =>
    have hf' := hf
    rw [mem_fn_rep, not_or] at hf'
    simp only [bn, List.mem_cons, not_or] at hb
    unfold rename; simp only [Proc.swap]
    rw [sub_eq_tr (Ne.symm hf'.1)]
    split
    · next hw => subst hw; rw [tr_left]; exact .rep_rn' _ w y P hf'.2
    · next hw =>
      rw [tr_of_ne hw (fun e => hb.1 e.symm)]
      exact .rep _ w (ih (not_mem_fn_nu hf'.2 hb.1) hb.2)
  | inl a P ih =>
    simp only [fn, List.mem_cons, not_or] at hf
    simp only [bn] at hb
    simp only [rename, Proc.swap]; rw [sub_eq_tr (Ne.symm hf.1)]
    exact .inl _ (ih hf.2 hb)
  | inr a P ih =>
    simp only [fn, List.mem_cons, not_or] at hf
    simp only [bn] at hb
    simp only [rename, Proc.swap]; rw [sub_eq_tr (Ne.symm hf.1)]
    exact .inr _ (ih hf.2 hb)
  | case a P Q ihP ihQ =>
    simp only [fn, List.mem_cons, List.mem_append, not_or] at hf
    simp only [bn, List.mem_append, not_or] at hb
    simp only [rename, Proc.swap]; rw [sub_eq_tr (Ne.symm hf.1)]
    exact .case _ (ihP hf.2.1 hb.1) (ihQ hf.2.2 hb.2)

/-! ## `≡α` by the shape of a process -/

/-- What `≡α` keeps of a restriction. -/
def NuInv (X Y : Proc) : Prop :=
  ∀ y P, X = .nu y P → ∃ y' P', Y = .nu y' P' ∧
    ∀ w, w ∉ (Proc.nu y P).fn → Alpha (P.swap y w) (P'.swap y' w)

theorem alpha_nu_inv_aux {X Y : Proc} (h : Alpha X Y) : NuInv X Y ∧ NuInv Y X := by
  induction h with
  | refl X => exact ⟨fun y P e => ⟨y, P, e, fun _ _ => .refl _⟩,
      fun y P e => ⟨y, P, e, fun _ _ => .refl _⟩⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | @trans X Z Y h₁ h₂ ih₁ ih₂ =>
    constructor
    · intro y P e
      obtain ⟨y₁, P₁, e₁, k₁⟩ := ih₁.1 y P e
      obtain ⟨y₂, P₂, e₂, k₂⟩ := ih₂.1 y₁ P₁ e₁
      refine ⟨y₂, P₂, e₂, fun w hw => .trans (k₁ w hw) (k₂ w ?_)⟩
      intro hm; apply hw; have := (fn_alpha h₁ w).2; rw [e, e₁] at this; exact this hm
    · intro y P e
      obtain ⟨y₁, P₁, e₁, k₁⟩ := ih₂.2 y P e
      obtain ⟨y₂, P₂, e₂, k₂⟩ := ih₁.2 y₁ P₁ e₁
      refine ⟨y₂, P₂, e₂, fun w hw => .trans (k₁ w hw) (k₂ w ?_)⟩
      intro hm; apply hw; have := (fn_alpha h₂ w).1; rw [e, e₁] at this; exact this hm
  | nu_rn y y' P h =>
    constructor
    · intro y₀ P₀ e; cases e
      exact ⟨y', P.swap y y', rfl, fun w hw => alpha_swap_rn h hw⟩
    · intro y₀ P₀ e; cases e
      refine ⟨y, P, rfl, fun w hw => .symm (alpha_swap_rn h ?_)⟩
      exact fun hm => hw ((fn_alpha (.nu_rn y y' P h) w).1 hm)
  | inp_rn => exact ⟨fun _ _ e => (nomatch e), fun _ _ e => (nomatch e)⟩
  | rep_rn => exact ⟨fun _ _ e => (nomatch e), fun _ _ e => (nomatch e)⟩
  | par => exact ⟨fun _ _ e => (nomatch e), fun _ _ e => (nomatch e)⟩
  | nu y h _ =>
    constructor
    · intro y₀ P₀ e; cases e; exact ⟨y, _, rfl, fun w _ => h.swap y w⟩
    · intro y₀ P₀ e; cases e; exact ⟨y, _, rfl, fun w _ => h.symm.swap y w⟩
  | out => exact ⟨fun _ _ e => (nomatch e), fun _ _ e => (nomatch e)⟩
  | inp => exact ⟨fun _ _ e => (nomatch e), fun _ _ e => (nomatch e)⟩
  | rep => exact ⟨fun _ _ e => (nomatch e), fun _ _ e => (nomatch e)⟩
  | inl => exact ⟨fun _ _ e => (nomatch e), fun _ _ e => (nomatch e)⟩
  | inr => exact ⟨fun _ _ e => (nomatch e), fun _ _ e => (nomatch e)⟩
  | case => exact ⟨fun _ _ e => (nomatch e), fun _ _ e => (nomatch e)⟩

theorem alpha_nu_inv {y : Name} {P X : Proc} (h : Alpha (.nu y P) X) :
    ∃ y' P', X = .nu y' P' ∧ ∀ w, w ∉ (Proc.nu y P).fn → Alpha (P.swap y w) (P'.swap y' w) :=
  (alpha_nu_inv_aux h).1 y P rfl

/-- `(νy)P ≡α (νy′)P′` gives `P` with `y, y′` swapped `≡α P′`. -/
theorem alpha_nu_nu {y y' : Name} {P P' : Proc} (h : Alpha (.nu y P) (.nu y' P')) :
    Alpha (P.swap y y') P' := by
  obtain ⟨y₁, P₁, e, k⟩ := alpha_nu_inv h
  cases e
  have := k y' (fun hm => by
    have := (fn_alpha h y').1 hm; rw [mem_fn_nu] at this; exact this.2 rfl)
  rwa [swap_self] at this

theorem alpha_nu_same {y : Name} {P P' : Proc} (h : Alpha (.nu y P) (.nu y P')) : Alpha P P' := by
  have := alpha_nu_nu h; rwa [swap_self] at this

/-- What `≡α` keeps of an input. -/
def InpInv (X Y : Proc) : Prop :=
  ∀ x y P, X = .inp x y P → ∃ y' P', Y = .inp x y' P' ∧
    (∀ n, n ∈ (Proc.nu y P).fn ↔ n ∈ (Proc.nu y' P').fn) ∧
    ∀ w, w ∉ (Proc.nu y P).fn → Alpha (P.swap y w) (P'.swap y' w)

theorem alpha_inp_inv_aux {X Y : Proc} (h : Alpha X Y) : InpInv X Y ∧ InpInv Y X := by
  induction h with
  | refl X => exact ⟨fun x y P e => ⟨y, P, e, fun _ => Iff.rfl, fun _ _ => .refl _⟩,
      fun x y P e => ⟨y, P, e, fun _ => Iff.rfl, fun _ _ => .refl _⟩⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ =>
    constructor
    · intro x y P e
      obtain ⟨y₁, P₁, e₁, f₁, k₁⟩ := ih₁.1 x y P e
      obtain ⟨y₂, P₂, e₂, f₂, k₂⟩ := ih₂.1 x y₁ P₁ e₁
      exact ⟨y₂, P₂, e₂, fun n => (f₁ n).trans (f₂ n),
        fun w hw => .trans (k₁ w hw) (k₂ w (fun hm => hw ((f₁ w).2 hm)))⟩
    · intro x y P e
      obtain ⟨y₁, P₁, e₁, f₁, k₁⟩ := ih₂.2 x y P e
      obtain ⟨y₂, P₂, e₂, f₂, k₂⟩ := ih₁.2 x y₁ P₁ e₁
      exact ⟨y₂, P₂, e₂, fun n => (f₁ n).trans (f₂ n),
        fun w hw => .trans (k₁ w hw) (k₂ w (fun hm => hw ((f₁ w).2 hm)))⟩
  | nu_rn => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  | inp_rn x y y' P h =>
    have h' : y' ∉ (Proc.nu y P).fn := fun hm => h (mem_fn_inp.2 (.inr hm))
    constructor
    · intro x₀ y₀ P₀ e; cases e
      exact ⟨y', P.swap y y', rfl, fn_alpha (.nu_rn y y' P h'), fun w hw => alpha_swap_rn h' hw⟩
    · intro x₀ y₀ P₀ e; cases e
      refine ⟨y, P, rfl, fun n => (fn_alpha (.nu_rn y y' P h') n).symm,
        fun w hw => .symm (alpha_swap_rn h' ?_)⟩
      exact fun hm => hw ((fn_alpha (.nu_rn y y' P h') w).1 hm)
  | rep_rn => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  | par => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  | nu => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  | out => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  | inp x y h _ =>
    constructor
    · intro x₀ y₀ P₀ e; cases e
      exact ⟨y, _, rfl, fn_alpha (.nu y h), fun w _ => h.swap y w⟩
    · intro x₀ y₀ P₀ e; cases e
      exact ⟨y, _, rfl, fn_alpha (.nu y h.symm), fun w _ => h.symm.swap y w⟩
  | rep => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  | inl => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  | inr => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  | case => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩

theorem alpha_inp_inv {x y : Name} {P X : Proc} (h : Alpha (.inp x y P) X) :
    ∃ y' P', X = .inp x y' P' ∧ (∀ n, n ∈ (Proc.nu y P).fn ↔ n ∈ (Proc.nu y' P').fn) ∧
      ∀ w, w ∉ (Proc.nu y P).fn → Alpha (P.swap y w) (P'.swap y' w) :=
  (alpha_inp_inv_aux h).1 x y P rfl

/-- What `≡α` keeps of a replicated input. -/
def RepInv (X Y : Proc) : Prop :=
  ∀ x y P, X = .rep x y P → ∃ y' P', Y = .rep x y' P' ∧
    (∀ n, n ∈ (Proc.nu y P).fn ↔ n ∈ (Proc.nu y' P').fn) ∧
    ∀ w, w ∉ (Proc.nu y P).fn → Alpha (P.swap y w) (P'.swap y' w)

theorem alpha_rep_inv_aux {X Y : Proc} (h : Alpha X Y) : RepInv X Y ∧ RepInv Y X := by
  induction h with
  | refl X => exact ⟨fun x y P e => ⟨y, P, e, fun _ => Iff.rfl, fun _ _ => .refl _⟩,
      fun x y P e => ⟨y, P, e, fun _ => Iff.rfl, fun _ _ => .refl _⟩⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ =>
    constructor
    · intro x y P e
      obtain ⟨y₁, P₁, e₁, f₁, k₁⟩ := ih₁.1 x y P e
      obtain ⟨y₂, P₂, e₂, f₂, k₂⟩ := ih₂.1 x y₁ P₁ e₁
      exact ⟨y₂, P₂, e₂, fun n => (f₁ n).trans (f₂ n),
        fun w hw => .trans (k₁ w hw) (k₂ w (fun hm => hw ((f₁ w).2 hm)))⟩
    · intro x y P e
      obtain ⟨y₁, P₁, e₁, f₁, k₁⟩ := ih₂.2 x y P e
      obtain ⟨y₂, P₂, e₂, f₂, k₂⟩ := ih₁.2 x y₁ P₁ e₁
      exact ⟨y₂, P₂, e₂, fun n => (f₁ n).trans (f₂ n),
        fun w hw => .trans (k₁ w hw) (k₂ w (fun hm => hw ((f₁ w).2 hm)))⟩
  | nu_rn => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  | rep_rn x y y' P h =>
    have h' : y' ∉ (Proc.nu y P).fn := fun hm => h (mem_fn_rep.2 (.inr hm))
    constructor
    · intro x₀ y₀ P₀ e; cases e
      exact ⟨y', P.swap y y', rfl, fn_alpha (.nu_rn y y' P h'), fun w hw => alpha_swap_rn h' hw⟩
    · intro x₀ y₀ P₀ e; cases e
      refine ⟨y, P, rfl, fun n => (fn_alpha (.nu_rn y y' P h') n).symm,
        fun w hw => .symm (alpha_swap_rn h' ?_)⟩
      exact fun hm => hw ((fn_alpha (.nu_rn y y' P h') w).1 hm)
  | inp_rn => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  | par => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  | nu => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  | out => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  | rep x y h _ =>
    constructor
    · intro x₀ y₀ P₀ e; cases e
      exact ⟨y, _, rfl, fn_alpha (.nu y h), fun w _ => h.swap y w⟩
    · intro x₀ y₀ P₀ e; cases e
      exact ⟨y, _, rfl, fn_alpha (.nu y h.symm), fun w _ => h.symm.swap y w⟩
  | inp => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  | inl => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  | inr => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  | case => exact ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩

theorem alpha_rep_inv {x y : Name} {P X : Proc} (h : Alpha (.rep x y P) X) :
    ∃ y' P', X = .rep x y' P' ∧ (∀ n, n ∈ (Proc.nu y P).fn ↔ n ∈ (Proc.nu y' P').fn) ∧
      ∀ w, w ∉ (Proc.nu y P).fn → Alpha (P.swap y w) (P'.swap y' w) :=
  (alpha_rep_inv_aux h).1 x y P rfl

/-- `≡α` keeps the top constructor of a process without a binder at the
top, and relates the parts. -/
def TopInv (X Y : Proc) : Prop :=
  (X = .nil → Y = .nil) ∧
  (∀ P Q, X = .par P Q → ∃ P' Q', Y = .par P' Q' ∧ Alpha P P' ∧ Alpha Q Q') ∧
  (∀ x y P, X = .out x y P → ∃ P', Y = .out x y P' ∧ Alpha P P') ∧
  (∀ x P, X = .inl x P → ∃ P', Y = .inl x P' ∧ Alpha P P') ∧
  (∀ x P, X = .inr x P → ∃ P', Y = .inr x P' ∧ Alpha P P') ∧
  (∀ x P Q, X = .case x P Q → ∃ P' Q', Y = .case x P' Q' ∧ Alpha P P' ∧ Alpha Q Q')

theorem TopInv.refl (X : Proc) : TopInv X X :=
  ⟨id, fun _ _ e => ⟨_, _, e, .refl _, .refl _⟩, fun _ _ _ e => ⟨_, e, .refl _⟩,
    fun _ _ e => ⟨_, e, .refl _⟩, fun _ _ e => ⟨_, e, .refl _⟩,
    fun _ _ _ e => ⟨_, _, e, .refl _, .refl _⟩⟩

theorem TopInv.trans {X Y Z : Proc} (h₁ : TopInv X Y) (h₂ : TopInv Y Z) : TopInv X Z := by
  refine ⟨fun e => h₂.1 (h₁.1 e), ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q e
    obtain ⟨P₁, Q₁, e₁, a₁, b₁⟩ := h₁.2.1 P Q e
    obtain ⟨P₂, Q₂, e₂, a₂, b₂⟩ := h₂.2.1 P₁ Q₁ e₁
    exact ⟨P₂, Q₂, e₂, a₁.trans a₂, b₁.trans b₂⟩
  · intro x y P e
    obtain ⟨P₁, e₁, a₁⟩ := h₁.2.2.1 x y P e
    obtain ⟨P₂, e₂, a₂⟩ := h₂.2.2.1 x y P₁ e₁
    exact ⟨P₂, e₂, a₁.trans a₂⟩
  · intro x P e
    obtain ⟨P₁, e₁, a₁⟩ := h₁.2.2.2.1 x P e
    obtain ⟨P₂, e₂, a₂⟩ := h₂.2.2.2.1 x P₁ e₁
    exact ⟨P₂, e₂, a₁.trans a₂⟩
  · intro x P e
    obtain ⟨P₁, e₁, a₁⟩ := h₁.2.2.2.2.1 x P e
    obtain ⟨P₂, e₂, a₂⟩ := h₂.2.2.2.2.1 x P₁ e₁
    exact ⟨P₂, e₂, a₁.trans a₂⟩
  · intro x P Q e
    obtain ⟨P₁, Q₁, e₁, a₁, b₁⟩ := h₁.2.2.2.2.2 x P Q e
    obtain ⟨P₂, Q₂, e₂, a₂, b₂⟩ := h₂.2.2.2.2.2 x P₁ Q₁ e₁
    exact ⟨P₂, Q₂, e₂, a₁.trans a₂, b₁.trans b₂⟩

/-- A pair of processes neither of which has `0`, `∣`, an output, a choice
or a case at the top. -/
theorem TopInv.of_binders {X Y : Proc}
    (hX : ∀ P Q x y, X ≠ .nil ∧ X ≠ .par P Q ∧ X ≠ .out x y P ∧ X ≠ .inl x P ∧ X ≠ .inr x P ∧
      X ≠ .case x P Q) : TopInv X Y := by
  refine ⟨fun e => ?_, fun P Q e => ?_, fun x y P e => ?_, fun x P e => ?_, fun x P e => ?_,
    fun x P Q e => ?_⟩
  · exact absurd e (hX .nil .nil 0 0).1
  · exact absurd e (hX P Q 0 0).2.1
  · exact absurd e (hX P .nil x y).2.2.1
  · exact absurd e (hX P .nil x 0).2.2.2.1
  · exact absurd e (hX P .nil x 0).2.2.2.2.1
  · exact absurd e (hX P Q x 0).2.2.2.2.2

theorem alpha_top_inv_aux {X Y : Proc} (h : Alpha X Y) : TopInv X Y ∧ TopInv Y X := by
  induction h with
  | refl X => exact ⟨.refl X, .refl X⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₂.2.trans ih₁.2⟩
  | nu_rn => exact ⟨.of_binders (by intros; simp), .of_binders (by intros; simp)⟩
  | inp_rn => exact ⟨.of_binders (by intros; simp), .of_binders (by intros; simp)⟩
  | rep_rn => exact ⟨.of_binders (by intros; simp), .of_binders (by intros; simp)⟩
  | nu => exact ⟨.of_binders (by intros; simp), .of_binders (by intros; simp)⟩
  | inp => exact ⟨.of_binders (by intros; simp), .of_binders (by intros; simp)⟩
  | rep => exact ⟨.of_binders (by intros; simp), .of_binders (by intros; simp)⟩
  | par h₁ h₂ _ _ =>
    refine ⟨⟨fun e => (nomatch e), fun P Q e => ?_, fun _ _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩,
      ⟨fun e => (nomatch e), fun P Q e => ?_, fun _ _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩⟩
    · cases e; exact ⟨_, _, rfl, h₁, h₂⟩
    · cases e; exact ⟨_, _, rfl, h₁.symm, h₂.symm⟩
  | out x y h _ =>
    refine ⟨⟨fun e => (nomatch e), fun _ _ e => (nomatch e), fun x y P e => ?_, fun _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩,
      ⟨fun e => (nomatch e), fun _ _ e => (nomatch e), fun x y P e => ?_, fun _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩⟩
    · cases e; exact ⟨_, rfl, h⟩
    · cases e; exact ⟨_, rfl, h.symm⟩
  | inl x h _ =>
    refine ⟨⟨fun e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e), fun x P e => ?_, fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩,
      ⟨fun e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e), fun x P e => ?_, fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩⟩
    · cases e; exact ⟨_, rfl, h⟩
    · cases e; exact ⟨_, rfl, h.symm⟩
  | inr x h _ =>
    refine ⟨⟨fun e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun x P e => ?_, fun _ _ _ e => (nomatch e)⟩,
      ⟨fun e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun x P e => ?_, fun _ _ _ e => (nomatch e)⟩⟩
    · cases e; exact ⟨_, rfl, h⟩
    · cases e; exact ⟨_, rfl, h.symm⟩
  | case x h₁ h₂ _ _ =>
    refine ⟨⟨fun e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun x P Q e => ?_⟩,
      ⟨fun e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun x P Q e => ?_⟩⟩
    · cases e; exact ⟨_, _, rfl, h₁, h₂⟩
    · cases e; exact ⟨_, _, rfl, h₁.symm, h₂.symm⟩

theorem alpha_nil_inv {X : Proc} (h : Alpha .nil X) : X = .nil :=
  (alpha_top_inv_aux h).1.1 rfl

theorem alpha_par_inv {P Q X : Proc} (h : Alpha (.par P Q) X) :
    ∃ P' Q', X = .par P' Q' ∧ Alpha P P' ∧ Alpha Q Q' :=
  (alpha_top_inv_aux h).1.2.1 P Q rfl

theorem alpha_out_inv {x y : Name} {P X : Proc} (h : Alpha (.out x y P) X) :
    ∃ P', X = .out x y P' ∧ Alpha P P' :=
  (alpha_top_inv_aux h).1.2.2.1 x y P rfl

theorem alpha_inl_inv {x : Name} {P X : Proc} (h : Alpha (.inl x P) X) :
    ∃ P', X = .inl x P' ∧ Alpha P P' :=
  (alpha_top_inv_aux h).1.2.2.2.1 x P rfl

theorem alpha_inr_inv {x : Name} {P X : Proc} (h : Alpha (.inr x P) X) :
    ∃ P', X = .inr x P' ∧ Alpha P P' :=
  (alpha_top_inv_aux h).1.2.2.2.2.1 x P rfl

theorem alpha_case_inv {x : Name} {P Q X : Proc} (h : Alpha (.case x P Q) X) :
    ∃ P' Q', X = .case x P' Q' ∧ Alpha P P' ∧ Alpha Q Q' :=
  (alpha_top_inv_aux h).1.2.2.2.2.2 x P Q rfl

/-! ## Bound names renamed away -/

/-- Every process is `≡α` one none of whose bound names is in `S`. -/
theorem alpha_avoid (S : List Name) (P : Proc) : ∃ P₀, Alpha P P₀ ∧ ∀ n ∈ S, n ∉ P₀.bn := by
  induction P with
  | nil => exact ⟨.nil, .refl _, by simp [bn]⟩
  | par P Q ihP ihQ =>
    obtain ⟨P₀, h1, h2⟩ := ihP; obtain ⟨Q₀, h3, h4⟩ := ihQ
    refine ⟨.par P₀ Q₀, .par h1 h3, fun n hn => ?_⟩
    simp only [bn, List.mem_append, not_or]; exact ⟨h2 n hn, h4 n hn⟩
  | nu y P ih =>
    obtain ⟨P₀, h1, h2⟩ := ih
    have hv := fresh_not_mem (y :: S ++ P₀.fn ++ P₀.bn)
    generalize fresh (y :: S ++ P₀.fn ++ P₀.bn) = v at hv
    simp only [List.mem_append, List.mem_cons, not_or] at hv
    refine ⟨.nu v (P₀.swap y v), .trans (.nu y h1) (.nu_rn y v P₀ ?_), fun n hn => ?_⟩
    · exact fun hm => hv.1.2 (mem_fn_nu.1 hm).1
    · simp only [bn, List.mem_cons, mem_bn_swap, not_or]
      refine ⟨fun e => hv.1.1.2 (e ▸ hn), ?_⟩
      by_cases e : n = y
      · subst e; rw [tr_left]; exact hv.2
      · by_cases e' : n = v
        · exact absurd (e' ▸ hn) hv.1.1.2
        · rw [tr_of_ne e e']; exact h2 n hn
  | out x y P ih =>
    obtain ⟨P₀, h1, h2⟩ := ih
    exact ⟨.out x y P₀, .out x y h1, fun n hn => by simp only [bn]; exact h2 n hn⟩
  | inp x y P ih =>
    obtain ⟨P₀, h1, h2⟩ := ih
    have hv := fresh_not_mem (x :: y :: S ++ P₀.fn ++ P₀.bn)
    generalize fresh (x :: y :: S ++ P₀.fn ++ P₀.bn) = v at hv
    simp only [List.mem_append, List.mem_cons, not_or] at hv
    refine ⟨.inp x v (P₀.swap y v), .trans (.inp x y h1) (.inp_rn x y v P₀ ?_), fun n hn => ?_⟩
    · rw [mem_fn_inp]; rintro (e | hm)
      · exact hv.1.1.1 e
      · exact hv.1.2 (mem_fn_nu.1 hm).1
    · simp only [bn, List.mem_cons, mem_bn_swap, not_or]
      refine ⟨fun e => hv.1.1.2.2 (e ▸ hn), ?_⟩
      by_cases e : n = y
      · subst e; rw [tr_left]; exact hv.2
      · by_cases e' : n = v
        · exact absurd (e' ▸ hn) hv.1.1.2.2
        · rw [tr_of_ne e e']; exact h2 n hn
  | rep x y P ih =>
    obtain ⟨P₀, h1, h2⟩ := ih
    have hv := fresh_not_mem (x :: y :: S ++ P₀.fn ++ P₀.bn)
    generalize fresh (x :: y :: S ++ P₀.fn ++ P₀.bn) = v at hv
    simp only [List.mem_append, List.mem_cons, not_or] at hv
    refine ⟨.rep x v (P₀.swap y v), .trans (.rep x y h1) (.rep_rn x y v P₀ ?_), fun n hn => ?_⟩
    · rw [mem_fn_rep]; rintro (e | hm)
      · exact hv.1.1.1 e
      · exact hv.1.2 (mem_fn_nu.1 hm).1
    · simp only [bn, List.mem_cons, mem_bn_swap, not_or]
      refine ⟨fun e => hv.1.1.2.2 (e ▸ hn), ?_⟩
      by_cases e : n = y
      · subst e; rw [tr_left]; exact hv.2
      · by_cases e' : n = v
        · exact absurd (e' ▸ hn) hv.1.1.2.2
        · rw [tr_of_ne e e']; exact h2 n hn
  | inl x P ih =>
    obtain ⟨P₀, h1, h2⟩ := ih
    exact ⟨.inl x P₀, .inl x h1, fun n hn => by simp only [bn]; exact h2 n hn⟩
  | inr x P ih =>
    obtain ⟨P₀, h1, h2⟩ := ih
    exact ⟨.inr x P₀, .inr x h1, fun n hn => by simp only [bn]; exact h2 n hn⟩
  | case x P Q ihP ihQ =>
    obtain ⟨P₀, h1, h2⟩ := ihP; obtain ⟨Q₀, h3, h4⟩ := ihQ
    refine ⟨.case x P₀ Q₀, .case x h1 h3, fun n hn => ?_⟩
    simp only [bn, List.mem_append, not_or]; exact ⟨h2 n hn, h4 n hn⟩

end PiDILL

#axioms_within_file [propext, Quot.sound]
