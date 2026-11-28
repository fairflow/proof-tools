/-
Lemmas on the typing `Typ` towards G3 (`SubjectReduction`), brief 2-2:
the names of a judgment are distinct; the linear zone may be permuted;
`Typ` is equivariant under a swap of names; the unrestricted zone may be
weakened and permuted; T!L with a swap in place of the renaming; which
labels a typed process can do (part of CPT Lemma A.1).  Theory file: it
ends with its bound on axioms.
-/
import PiDILL.Harmony

namespace PiDILL

open DILL Proc

/-! ## Counting, for distinct names and permutations -/

theorem nodup_of_count {α : Type} [DecidableEq α] {l : List α} (h : ∀ a, l.count a ≤ 1) :
    l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons b l ih =>
    refine List.nodup_cons.2 ⟨fun hm => ?_, ih fun a => ?_⟩
    · have h1 := h b
      have h2 := List.count_pos_iff.2 hm
      rw [List.count_cons] at h1; simp at h1; omega
    · have := h a; rw [List.count_cons] at this; omega

theorem count_of_nodup {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) (a : α) :
    l.count a ≤ 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 h
    rw [List.count_cons]
    by_cases e : b = a
    · subst e; rw [List.count_eq_zero.2 hb]; simp
    · have := ih hl; simp [e]; omega

theorem perm_cons_erase' {α : Type} [DecidableEq α] {a : α} {l : List α}
    (h : a ∈ l) : l.Perm (a :: l.erase a) := by
  induction l with
  | nil => cases h
  | cons c l ih =>
    rw [List.erase_cons]
    by_cases hc : c = a
    · subst hc
      simp only [beq_self_eq_true, if_true]
      exact List.Perm.refl _
    · have hb : (c == a) = false := by simpa using hc
      simp only [hb]
      rcases List.mem_cons.1 h with h | h
      · exact absurd h.symm hc
      · exact ((ih h).cons c).trans (List.Perm.swap a c _)

theorem count_cons_self' {α : Type} [DecidableEq α] (a : α) (l : List α) :
    (a :: l).count a = l.count a + 1 := by
  rw [List.count_cons]; simp only [beq_self_eq_true, ite_true]

theorem perm_of_count' {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h : ∀ a, l₁.count a = l₂.count a) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons b l₂ =>
      have := h b
      rw [count_cons_self', List.count_nil] at this
      exact absurd this (Nat.succ_ne_zero _).symm
  | cons a l₁ ih =>
    have ha : a ∈ l₂ := by
      apply List.count_pos_iff.1
      have := h a
      rw [count_cons_self'] at this
      omega
    have hp := perm_cons_erase' ha
    refine (List.Perm.cons a (ih fun b => ?_)).trans hp.symm
    have h1 := h b
    have h2 := hp.count_eq b
    rw [List.count_cons] at h1 h2
    omega

open Lean in
/-- **Distinct names, by counting.**  `nd [w…] [p…] [f…] [n…]` proves a
goal `l.Nodup` from lists known to have distinct elements (`w`),
permutations of contexts (`p`), names not in a list (`f`), and the names
`n` that occur singly in the lists; it counts an arbitrary name `a` and
leaves the arithmetic to `omega`. -/
macro "nd" "[" ws:term,* "]" "[" ps:term,* "]" "[" fs:term,* "]" "[" ns:term,* "]" : tactic => do
  let a := mkIdent `a
  let mut tac ← `(tactic| omega)
  for n in ns.getElems.reverse do
    tac ← `(tactic| ((by_cases hh : $a = $n) <;>
      (first
        | (subst hh; (try simp only [ite_true, if_true, eq_self_iff_true] at *); $tac)
        | (have hh' := Ne.symm hh; (try simp only [hh, hh', ite_false, if_false] at *); $tac))))
  tac ← `(tactic| ((try simp only [PJ.names, List.map_append, List.map_cons, List.map_nil,
    List.count_append, List.count_cons, List.count_nil, List.count_singleton, beq_iff_eq,
    ite_true, ite_false, if_true, if_false, eq_self_iff_true, List.append_assoc,
    List.cons_append, List.nil_append, List.singleton_append] at *); $tac))
  for f in fs.getElems.reverse do
    tac ← `(tactic| (have := List.count_eq_zero.2 $f; $tac))
  for p in ps.getElems.reverse do
    tac ← `(tactic| (have := @List.Perm.count_eq _ instBEqOfDecidableEq _ _ (List.Perm.map (fun x : Hyp => x.1) $p) $a; $tac))
  for w in ws.getElems.reverse do
    tac ← `(tactic| (have := count_of_nodup $w $a; $tac))
  `(tactic| (refine nodup_of_count (fun $a => ?_); $tac))

open Lean in
/-- **A name not in a list, by counting.**  `nm (x) [w…] [p…] [f…] [n…]`
proves `x ∉ l`, with the hypotheses of `nd`. -/
macro "nm" "(" x:term ")" "[" ws:term,* "]" "[" ps:term,* "]" "[" fs:term,* "]" "[" ns:term,* "]" :
    tactic => do
  let a := mkIdent `a
  let mut tac ← `(tactic| omega)
  for n in ns.getElems.reverse do
    tac ← `(tactic| ((by_cases hh : $a = $n) <;>
      (first
        | (subst hh; (try simp only [ite_true, if_true, eq_self_iff_true] at *); $tac)
        | (have hh' := Ne.symm hh; (try simp only [hh, hh', ite_false, if_false] at *); $tac))))
  tac ← `(tactic| ((try simp only [PJ.names, List.map_append, List.map_cons, List.map_nil,
    List.count_append, List.count_cons, List.count_nil, List.count_singleton, beq_iff_eq,
    ite_true, ite_false, if_true, if_false, eq_self_iff_true, List.append_assoc,
    List.cons_append, List.nil_append, List.singleton_append] at *); $tac))
  for f in fs.getElems.reverse do
    tac ← `(tactic| (have := List.count_eq_zero.2 $f; $tac))
  for p in ps.getElems.reverse do
    tac ← `(tactic| (have := @List.Perm.count_eq _ instBEqOfDecidableEq _ _ (List.Perm.map (fun x : Hyp => x.1) $p) $a; $tac))
  for w in ws.getElems.reverse do
    tac ← `(tactic| (have := count_of_nodup $w $a; $tac))
  `(tactic| (intro hmem; have := List.count_pos_iff.2 hmem; generalize $x = $a at *; $tac))

open Lean in
/-- **A permutation, by counting.** -/
macro "pc" "[" ps:term,* "]" : tactic => do
  let a := mkIdent `a
  let mut tac ← `(tactic| ((try simp only [List.count_append, List.count_cons, List.count_nil,
    List.cons_append, List.nil_append, List.append_assoc] at *) <;> omega))
  for p in ps.getElems.reverse do
    tac ← `(tactic| (have := @List.Perm.count_eq _ instBEqOfDecidableEq _ _ $p $a; $tac))
  `(tactic| (refine perm_of_count' (fun $a => ?_); $tac))

/-! ## The names of a judgment -/

theorem Typ.nodup {j : PJ} (t : Typ j) : j.names.Nodup := by
  induction t with
  | oneL _ _ _ w => exact w
  | oneR w => exact w
  | tensorL _ _ _ _ _ _ w => exact w
  | tensorR _ _ _ w => exact w
  | lolliL _ _ _ _ _ _ _ w => exact w
  | lolliR w => exact w
  | cut _ _ _ _ _ w => exact w
  | cutU _ _ _ w => exact w
  | copy _ _ _ _ w => exact w
  | bangL _ _ _ _ _ _ _ w => exact w
  | bangR w => exact w
  | plusL _ _ _ _ _ w => exact w
  | withL₂ _ _ _ _ _ w => exact w
  | withR w => exact w
  | withL₁ _ _ _ _ _ w => exact w
  | plusR₁ w => exact w
  | plusR₂ w => exact w
  | equiv _ _ ih => exact ih

theorem Typ.fn_names {j : PJ} (t : Typ j) {n : Name} (h : n ∈ j.proc.fn) : n ∈ j.names :=
  fnDeclared j t n h

theorem mem_names_unr {Γ Ξ : List Hyp} {P : Proc} {z n : Name} {C : Form} {A : Form}
    (h : (n, A) ∈ Γ) : n ∈ (PJ.mk Γ Ξ P z C).names := by
  simp only [PJ.names, List.mem_append, List.mem_map]; exact .inl (.inl ⟨_, h, rfl⟩)

theorem mem_names_lin {Γ Ξ : List Hyp} {P : Proc} {z n : Name} {C : Form} {A : Form}
    (h : (n, A) ∈ Ξ) : n ∈ (PJ.mk Γ Ξ P z C).names := by
  simp only [PJ.names, List.mem_append, List.mem_map]; exact .inl (.inr ⟨_, h, rfl⟩)

theorem mem_names_chan {Γ Ξ : List Hyp} {P : Proc} {z : Name} {C : Form} :
    z ∈ (PJ.mk Γ Ξ P z C).names := by
  simp [PJ.names]

/-- A name of the unrestricted zone is not linear. -/
theorem unr_not_lin {Γ Ξ : List Hyp} {P : Proc} {z a : Name} {C A B : Form}
    (w : (PJ.mk Γ Ξ P z C).names.Nodup) (h₁ : (a, A) ∈ Γ) (h₂ : (a, B) ∈ Ξ) : False := by
  simp only [PJ.names, List.nodup_append] at w
  exact w.1.2.2 a (List.mem_map.2 ⟨_, h₁, rfl⟩) a (List.mem_map.2 ⟨_, h₂, rfl⟩) rfl

theorem unr_ne_chan {Γ Ξ : List Hyp} {P : Proc} {z a : Name} {C A : Form}
    (w : (PJ.mk Γ Ξ P z C).names.Nodup) (h₁ : (a, A) ∈ Γ) : a ≠ z := by
  intro e; subst e
  simp only [PJ.names, List.nodup_append] at w
  exact w.2.2 a (List.mem_append_left _ (List.mem_map.2 ⟨_, h₁, rfl⟩)) a (by simp) rfl

theorem lin_ne_chan {Γ Ξ : List Hyp} {P : Proc} {z a : Name} {C A : Form}
    (w : (PJ.mk Γ Ξ P z C).names.Nodup) (h₁ : (a, A) ∈ Ξ) : a ≠ z := by
  intro e; subst e
  simp only [PJ.names, List.nodup_append] at w
  exact w.2.2 a (List.mem_append_right _ (List.mem_map.2 ⟨_, h₁, rfl⟩)) a (by simp) rfl

/-- A linear name has one type. -/
theorem lin_unique {Γ Ξ : List Hyp} {P : Proc} {z a : Name} {C A B : Form}
    (w : (PJ.mk Γ Ξ P z C).names.Nodup) (h₁ : (a, A) ∈ Ξ) (h₂ : (a, B) ∈ Ξ) : A = B := by
  simp only [PJ.names, List.nodup_append] at w
  have hn := w.1.2.1
  clear w
  induction Ξ with
  | nil => cases h₁
  | cons p Ξ ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h₁ with e₁ | e₁ <;> rcases List.mem_cons.1 h₂ with e₂ | e₂
    · subst e₁; cases e₂; rfl
    · subst e₁; exact absurd (List.mem_map.2 ⟨_, e₂, rfl⟩) hn.1
    · subst e₂; exact absurd (List.mem_map.2 ⟨_, e₁, rfl⟩) hn.1
    · exact ih e₁ e₂ hn.2

theorem unr_unique {Γ Ξ : List Hyp} {P : Proc} {z a : Name} {C A B : Form}
    (w : (PJ.mk Γ Ξ P z C).names.Nodup) (h₁ : (a, A) ∈ Γ) (h₂ : (a, B) ∈ Γ) : A = B := by
  simp only [PJ.names, List.nodup_append] at w
  have hn := w.1.1
  clear w
  induction Γ with
  | nil => cases h₁
  | cons p Γ ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h₁ with e₁ | e₁ <;> rcases List.mem_cons.1 h₂ with e₂ | e₂
    · subst e₁; cases e₂; rfl
    · subst e₁; exact absurd (List.mem_map.2 ⟨_, e₂, rfl⟩) hn.1
    · subst e₂; exact absurd (List.mem_map.2 ⟨_, e₁, rfl⟩) hn.1
    · exact ih e₁ e₂ hn.2

/-- Two heads of the same permutation with different names. -/
theorem perm_cons_cons_ne {α : Type} [DecidableEq α] {a b : α} {l₁ l₂ : List α}
    (h : (a :: l₁).Perm (b :: l₂)) (hab : a ≠ b) :
    ∃ l, l₁.Perm (b :: l) ∧ l₂.Perm (a :: l) := by
  have hb : b ∈ l₁ := by
    rcases List.mem_cons.1 (h.symm.subset (List.mem_cons_self ..)) with e | e
    · exact absurd e.symm hab
    · exact e
  have h1 := perm_cons_erase' hb
  refine ⟨l₁.erase b, h1, ?_⟩
  have h2 : (b :: l₂).Perm (b :: a :: l₁.erase b) :=
    h.symm.trans ((h1.cons a).trans (List.Perm.swap b a _))
  exact (List.perm_cons b).1 h2

/-! ## Permuting the linear zone -/

theorem names_perm_nodup {Γ Ξ Ξ' : List Hyp} {P P' : Proc} {z : Name} {C C' : Form}
    (hp : Ξ.Perm Ξ') (w : (PJ.mk Γ Ξ P z C).names.Nodup) : (PJ.mk Γ Ξ' P' z C').names.Nodup := by
  simp only [PJ.names] at w ⊢
  exact ((((hp.map (·.1)).append_left _).append_right _).nodup_iff).1 w

theorem names_perm_not_mem {Γ Ξ Ξ' : List Hyp} {P P' : Proc} {z y : Name} {C C' : Form}
    (hp : Ξ.Perm Ξ') (fr : y ∉ (PJ.mk Γ Ξ P z C).names) : y ∉ (PJ.mk Γ Ξ' P' z C').names := by
  simp only [PJ.names] at fr ⊢
  exact fun hm => fr ((((hp.map (·.1)).append_left _).append_right _).mem_iff.2 hm)

theorem perm_nil_eq' {α : Type} {l : List α} (h : l.Perm []) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => exact absurd h.length_eq (by simp)

/-- **The linear zone may be permuted.** -/
theorem Typ.perm_lin {j : PJ} (t : Typ j) :
    ∀ Ξ', j.lin.Perm Ξ' → Nonempty (Typ ⟨j.unr, Ξ', j.proc, j.chan, j.goal⟩) := by
  induction t with
  | oneL x Δ h w d _ =>
    intro Ξ' hp; exact ⟨.oneL x Δ (hp.symm.trans h) (names_perm_nodup hp w) d⟩
  | oneR w =>
    intro Ξ' hp; rw [perm_nil_eq' hp.symm]; exact ⟨.oneR w⟩
  | tensorL x y A B Δ h w d _ =>
    intro Ξ' hp; exact ⟨.tensorL x y A B Δ (hp.symm.trans h) (names_perm_nodup hp w) d⟩
  | tensorR Δ Δ' h w fr d₁ d₂ _ _ =>
    intro Ξ' hp
    exact ⟨.tensorR Δ Δ' (hp.symm.trans h) (names_perm_nodup hp w) (names_perm_not_mem hp fr) d₁ d₂⟩
  | lolliL x y A B Δ Δ' h w fr d₁ d₂ _ _ =>
    intro Ξ' hp
    exact ⟨.lolliL x y A B Δ Δ' (hp.symm.trans h) (names_perm_nodup hp w)
      (names_perm_not_mem hp fr) d₁ d₂⟩
  | lolliR w d ih =>
    intro Ξ' hp
    obtain ⟨d'⟩ := ih _ (hp.cons _)
    exact ⟨.lolliR (names_perm_nodup hp w) d'⟩
  | cut x A Δ Δ' h w fr d₁ d₂ _ _ =>
    intro Ξ' hp
    exact ⟨.cut x A Δ Δ' (hp.symm.trans h) (names_perm_nodup hp w) (names_perm_not_mem hp fr) d₁ d₂⟩
  | cutU u y A w fr d₁ d₂ _ ih₂ =>
    intro Ξ' hp
    obtain ⟨d₂'⟩ := ih₂ _ hp
    exact ⟨.cutU u y A (names_perm_nodup hp w) (names_perm_not_mem hp fr) d₁ d₂'⟩
  | copy u y A hΓ w fr d ih =>
    intro Ξ' hp
    obtain ⟨d'⟩ := ih _ (hp.cons _)
    exact ⟨.copy u y A hΓ (names_perm_nodup hp w) (names_perm_not_mem hp fr) d'⟩
  | bangL x u A Δ h hb hr w d _ =>
    intro Ξ' hp; exact ⟨.bangL x u A Δ (hp.symm.trans h) hb hr (names_perm_nodup hp w) d⟩
  | bangR w d =>
    intro Ξ' hp; rw [perm_nil_eq' hp.symm]; exact ⟨.bangR w d⟩
  | plusL x A B Δ h w d₁ d₂ _ _ =>
    intro Ξ' hp; exact ⟨.plusL x A B Δ (hp.symm.trans h) (names_perm_nodup hp w) d₁ d₂⟩
  | withL₂ x A B Δ h w d _ =>
    intro Ξ' hp; exact ⟨.withL₂ x A B Δ (hp.symm.trans h) (names_perm_nodup hp w) d⟩
  | withR w d₁ d₂ ih₁ ih₂ =>
    intro Ξ' hp
    obtain ⟨d₁'⟩ := ih₁ _ hp; obtain ⟨d₂'⟩ := ih₂ _ hp
    exact ⟨.withR (names_perm_nodup hp w) d₁' d₂'⟩
  | withL₁ x A B Δ h w d _ =>
    intro Ξ' hp; exact ⟨.withL₁ x A B Δ (hp.symm.trans h) (names_perm_nodup hp w) d⟩
  | plusR₁ w d ih =>
    intro Ξ' hp; obtain ⟨d'⟩ := ih _ hp; exact ⟨.plusR₁ (names_perm_nodup hp w) d'⟩
  | plusR₂ w d ih =>
    intro Ξ' hp; obtain ⟨d'⟩ := ih _ hp; exact ⟨.plusR₂ (names_perm_nodup hp w) d'⟩
  | equiv e d ih =>
    intro Ξ' hp; obtain ⟨d'⟩ := ih _ hp; exact ⟨.equiv e d'⟩

theorem Typ.perm_lin' {Γ Ξ Ξ' : List Hyp} {P : Proc} {z : Name} {C : Form}
    (t : Typ ⟨Γ, Ξ, P, z, C⟩) (hp : Ξ.Perm Ξ') : Nonempty (Typ ⟨Γ, Ξ', P, z, C⟩) :=
  t.perm_lin Ξ' hp

/-! ## Equivariance of the typing -/

/-- A hypothesis with its name transposed. -/
def hs (a b : Name) (p : Hyp) : Hyp := (tr a b p.1, p.2)

/-- A judgment with two names exchanged everywhere. -/
def PJ.swap (a b : Name) (j : PJ) : PJ :=
  ⟨j.unr.map (hs a b), j.lin.map (hs a b), j.proc.swap a b, tr a b j.chan, j.goal⟩

theorem map_fst_hs (a b : Name) (L : List Hyp) :
    (L.map (hs a b)).map (·.1) = (L.map (·.1)).map (tr a b) := by
  simp [List.map_map, Function.comp_def, hs]

theorem names_swap (a b : Name) (j : PJ) : (j.swap a b).names = j.names.map (tr a b) := by
  simp only [PJ.names, PJ.swap, List.map_append, map_fst_hs, List.map_cons, List.map_nil]

theorem nodup_map_tr {l : List Name} (h : l.Nodup) (a b : Name) : (l.map (tr a b)).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨fun hm => ?_, ih hl⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
    exact hx (tr_inj e ▸ hy)

theorem mem_map_tr {l : List Name} {a b n : Name} : n ∈ l.map (tr a b) ↔ tr a b n ∈ l := by
  constructor
  · intro hm; obtain ⟨y, hy, e⟩ := List.mem_map.1 hm; rw [← e, tr_tr]; exact hy
  · intro hm; exact List.mem_map.2 ⟨_, hm, tr_tr a b n⟩

theorem PJ.swap_nodup {j : PJ} (w : j.names.Nodup) (a b : Name) : (j.swap a b).names.Nodup := by
  rw [names_swap]; exact nodup_map_tr w a b

theorem PJ.swap_not_mem {j : PJ} {y : Name} (fr : y ∉ j.names) (a b : Name) :
    tr a b y ∉ (j.swap a b).names := by
  rw [names_swap, mem_map_tr, tr_tr]; exact fr

/-- **The master lemma**: a typing with two names exchanged everywhere. -/
theorem Typ.swap {j : PJ} (t : Typ j) (a b : Name) : Nonempty (Typ (j.swap a b)) := by
  induction t with
  | oneL x Δ h w d ih =>
    obtain ⟨d'⟩ := ih
    exact ⟨.oneL (tr a b x) (Δ.map (hs a b)) (h.map (hs a b)) (PJ.swap_nodup w a b) d'⟩
  | oneR w => exact ⟨.oneR (PJ.swap_nodup w a b)⟩
  | tensorL x y A B Δ h w d ih =>
    obtain ⟨d'⟩ := ih
    exact ⟨.tensorL (tr a b x) (tr a b y) A B (Δ.map (hs a b)) (h.map (hs a b))
      (PJ.swap_nodup w a b) d'⟩
  | tensorR Δ Δ' h w fr d₁ d₂ ih₁ ih₂ =>
    obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂
    exact ⟨.tensorR (Δ.map (hs a b)) (Δ'.map (hs a b))
      (by simpa only [List.map_append] using h.map (hs a b))
      (PJ.swap_nodup w a b) (PJ.swap_not_mem fr a b) d₁' d₂'⟩
  | lolliL x y A B Δ Δ' h w fr d₁ d₂ ih₁ ih₂ =>
    obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂
    exact ⟨.lolliL (tr a b x) (tr a b y) A B (Δ.map (hs a b)) (Δ'.map (hs a b))
      (by simpa only [List.map_append, List.map_cons, hs] using h.map (hs a b))
      (PJ.swap_nodup w a b) (PJ.swap_not_mem fr a b) d₁' d₂'⟩
  | lolliR w d ih =>
    obtain ⟨d'⟩ := ih
    exact ⟨.lolliR (PJ.swap_nodup w a b) d'⟩
  | cut x A Δ Δ' h w fr d₁ d₂ ih₁ ih₂ =>
    obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂
    exact ⟨.cut (tr a b x) A (Δ.map (hs a b)) (Δ'.map (hs a b))
      (by simpa only [List.map_append] using h.map (hs a b))
      (PJ.swap_nodup w a b) (PJ.swap_not_mem fr a b) d₁' d₂'⟩
  | cutU u y A w fr d₁ d₂ ih₁ ih₂ =>
    obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂
    exact ⟨.cutU (tr a b u) (tr a b y) A (PJ.swap_nodup w a b) (PJ.swap_not_mem fr a b) d₁' d₂'⟩
  | copy u y A hΓ w fr d ih =>
    obtain ⟨d'⟩ := ih
    exact ⟨.copy (tr a b u) (tr a b y) A (List.mem_map_of_mem (f := hs a b) hΓ)
      (PJ.swap_nodup w a b) (PJ.swap_not_mem fr a b) d'⟩
  | bangL x u A Δ h hb hr w d ih =>
    obtain ⟨d'⟩ := ih
    refine ⟨.bangL (tr a b x) (tr a b u) A (Δ.map (hs a b)) (h.map (hs a b)) ?_ ?_
      (PJ.swap_nodup w a b) d'⟩
    · rw [mem_bn_swap, tr_tr]; exact hb
    · show Proc.swap a b _ = _
      rw [hr, swap_rename]
  | bangR w d ih =>
    obtain ⟨d'⟩ := ih
    exact ⟨.bangR (PJ.swap_nodup w a b) d'⟩
  | plusL x A B Δ h w d₁ d₂ ih₁ ih₂ =>
    obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂
    exact ⟨.plusL (tr a b x) A B (Δ.map (hs a b)) (h.map (hs a b)) (PJ.swap_nodup w a b) d₁' d₂'⟩
  | withL₂ x A B Δ h w d ih =>
    obtain ⟨d'⟩ := ih
    exact ⟨.withL₂ (tr a b x) A B (Δ.map (hs a b)) (h.map (hs a b)) (PJ.swap_nodup w a b) d'⟩
  | withR w d₁ d₂ ih₁ ih₂ =>
    obtain ⟨d₁'⟩ := ih₁; obtain ⟨d₂'⟩ := ih₂
    exact ⟨.withR (PJ.swap_nodup w a b) d₁' d₂'⟩
  | withL₁ x A B Δ h w d ih =>
    obtain ⟨d'⟩ := ih
    exact ⟨.withL₁ (tr a b x) A B (Δ.map (hs a b)) (h.map (hs a b)) (PJ.swap_nodup w a b) d'⟩
  | plusR₁ w d ih =>
    obtain ⟨d'⟩ := ih
    exact ⟨.plusR₁ (PJ.swap_nodup w a b) d'⟩
  | plusR₂ w d ih =>
    obtain ⟨d'⟩ := ih
    exact ⟨.plusR₂ (PJ.swap_nodup w a b) d'⟩
  | equiv e d ih =>
    obtain ⟨d'⟩ := ih
    exact ⟨.equiv (e.swap a b) d'⟩

theorem map_hs_id {a b : Name} {L : List Hyp} (h : ∀ p ∈ L, p.1 ≠ a ∧ p.1 ≠ b) :
    L.map (hs a b) = L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.map_cons]
    have hp := h p (List.mem_cons_self ..)
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    simp [hs, tr_of_ne hp.1 hp.2]

/-- The names of a context not in a judgment's names. -/
theorem names_ne_of_not_mem {Γ Ξ : List Hyp} {P : Proc} {z a b : Name} {C : Form}
    (ha : a ∉ (PJ.mk Γ Ξ P z C).names) (hb : b ∉ (PJ.mk Γ Ξ P z C).names) :
    (∀ p ∈ Γ, p.1 ≠ a ∧ p.1 ≠ b) ∧ (∀ p ∈ Ξ, p.1 ≠ a ∧ p.1 ≠ b) ∧ z ≠ a ∧ z ≠ b := by
  refine ⟨fun p hp => ⟨fun e => ha ?_, fun e => hb ?_⟩, fun p hp => ⟨fun e => ha ?_, fun e => hb ?_⟩,
    fun e => ha ?_, fun e => hb ?_⟩
  all_goals first
    | (rw [← e]; exact mem_names_unr (A := p.2) hp)
    | (rw [← e]; exact mem_names_lin (A := p.2) hp)
    | (rw [← e]; exact mem_names_chan)

/-- A typing with two names exchanged that the judgment does not declare
(nor its process has free): the same judgment. -/
theorem Typ.swap_fresh_names {Γ Ξ : List Hyp} {P : Proc} {z a b : Name} {C : Form}
    (t : Typ ⟨Γ, Ξ, P, z, C⟩) (ha : a ∉ (PJ.mk Γ Ξ P z C).names)
    (hb : b ∉ (PJ.mk Γ Ξ P z C).names) : Nonempty (Typ ⟨Γ, Ξ, P.swap a b, z, C⟩) := by
  obtain ⟨d⟩ := t.swap a b
  obtain ⟨h1, h2, h3, h4⟩ := names_ne_of_not_mem ha hb
  have e : PJ.swap a b ⟨Γ, Ξ, P, z, C⟩ = ⟨Γ, Ξ, P.swap a b, z, C⟩ := by
    simp only [PJ.swap, map_hs_id h1, map_hs_id h2, tr_of_ne h3 h4]
  rw [e] at d; exact ⟨d⟩

/-! ## Weakening the unrestricted zone -/

theorem nodup_ext {Γ Γ' Ξ : List Hyp} {P P' : Proc} {z : Name} {C : Form} {S : List Name}
    (w : (PJ.mk Γ Ξ P z C).names.Nodup) (hS : ∀ n ∈ (PJ.mk Γ Ξ P z C).names, n ∈ S)
    (hnew : ∀ p ∈ Γ', p ∉ Γ → p.1 ∉ S) (hnd : (Γ'.map (·.1)).Nodup) :
    (PJ.mk Γ' Ξ P' z C).names.Nodup := by
  simp only [PJ.names, List.append_assoc] at w hS ⊢
  rw [List.nodup_append] at w ⊢
  refine ⟨hnd, w.2.1, ?_⟩
  intro a ha b hb e
  subst e
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
  by_cases hpΓ : p ∈ Γ
  · exact w.2.2 p.1 (List.mem_map.2 ⟨p, hpΓ, rfl⟩) p.1 hb rfl
  · exact hnew p hp hpΓ (hS _ (List.mem_append_right _ hb))

theorem fresh_ext {Γ Γ' Ξ : List Hyp} {P P' : Proc} {z y : Name} {C : Form} {S : List Name}
    (fr : y ∉ (PJ.mk Γ Ξ P z C).names) (hy : y ∈ S) (hnew : ∀ p ∈ Γ', p ∉ Γ → p.1 ∉ S) :
    y ∉ (PJ.mk Γ' Ξ P' z C).names := by
  intro hm
  simp only [PJ.names, List.mem_append, List.mem_map, List.mem_singleton] at hm fr
  rcases hm with (⟨p, hp, e⟩ | h) | h
  · by_cases hpΓ : p ∈ Γ
    · exact fr (.inl (.inl ⟨p, hpΓ, e⟩))
    · exact hnew p hp hpΓ (e ▸ hy)
  · exact fr (.inl (.inr h))
  · exact fr (.inr h)

theorem ext_cons {Γ Γ' : List Hyp} {u : Name} {A : Form} {S : List Name}
    (hsup : ∀ p ∈ Γ, p ∈ Γ') (hnew : ∀ p ∈ Γ', p ∉ Γ → p.1 ∉ S) (hnd : (Γ'.map (·.1)).Nodup)
    (hu : u ∈ S) (hu' : u ∉ Γ.map (·.1)) :
    (∀ p ∈ (u, A) :: Γ, p ∈ (u, A) :: Γ') ∧ (∀ p ∈ (u, A) :: Γ', p ∉ (u, A) :: Γ → p.1 ∉ S) ∧
      (((u, A) :: Γ').map (·.1)).Nodup := by
  refine ⟨fun p hp => ?_, fun p hp hp' => ?_, ?_⟩
  · rcases List.mem_cons.1 hp with e | e
    · exact e ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hsup p e)
  · rcases List.mem_cons.1 hp with e | e
    · exact absurd (e ▸ List.mem_cons_self ..) hp'
    · exact hnew p e (fun h => hp' (List.mem_cons_of_mem _ h))
  · simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, hnd⟩
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
    by_cases hpΓ : p ∈ Γ
    · exact hu' (List.mem_map.2 ⟨p, hpΓ, e⟩)
    · exact hnew p hp hpΓ (e ▸ hu)

theorem not_mem_names_of {Γ Δ : List Hyp} {P : Proc} {z y : Name} {C : Form}
    (hΓ : ∀ p ∈ Γ, p.1 ≠ y) (hΔ : ∀ p ∈ Δ, p.1 ≠ y) (hz : z ≠ y) :
    y ∉ (PJ.mk Γ Δ P z C).names := by
  intro hm
  simp only [PJ.names, List.mem_append, List.mem_map, List.mem_singleton] at hm
  rcases hm with (⟨p, hp, e⟩ | ⟨p, hp, e⟩) | e
  · exact hΓ p hp e
  · exact hΔ p hp e
  · exact hz e.symm

theorem unr_head_not_mem {Γ Ξ : List Hyp} {P P' : Proc} {u z : Name} {A C : Form}
    (w : (PJ.mk ((u, A) :: Γ) Ξ P z C).names.Nodup) : u ∉ (PJ.mk Γ Ξ P' z C).names :=
  (List.nodup_cons.1 w).1

theorem unr_nodup_of {Γ Ξ : List Hyp} {P : Proc} {z : Name} {C : Form}
    (w : (PJ.mk Γ Ξ P z C).names.Nodup) : (Γ.map (·.1)).Nodup := by
  simp only [PJ.names, List.nodup_append] at w; exact w.1.1

/-- **Weakening, and exchange, of the unrestricted zone**: a typing at any
unrestricted zone that contains this one, whose new names are outside a
list `S` that holds every name of the derivation. -/
theorem Typ.weak_aux {j : PJ} (t : Typ j) : ∃ S : List Name, (∀ n ∈ j.names, n ∈ S) ∧
    ∀ Γ' : List Hyp, (∀ p ∈ j.unr, p ∈ Γ') → (∀ p ∈ Γ', p ∉ j.unr → p.1 ∉ S) →
      (Γ'.map (·.1)).Nodup → Nonempty (Typ ⟨Γ', j.lin, j.proc, j.chan, j.goal⟩) := by
  induction t with
  | @oneL Γ Ξ P z C x Δ h w d ih =>
    obtain ⟨S₁, -, k₁⟩ := ih
    refine ⟨(PJ.mk Γ Ξ P z C).names ++ S₁, fun n hn => List.mem_append_left _ hn,
      fun Γ' hsup hnew hnd => ?_⟩
    obtain ⟨d'⟩ := k₁ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (List.mem_append_right _ hm)) hnd
    exact ⟨.oneL x Δ h (nodup_ext w (fun n hn => List.mem_append_left _ hn) hnew hnd) d'⟩
  | @oneR Γ x w =>
    refine ⟨(PJ.mk Γ [] .nil x 𝟏).names, fun n hn => hn, fun Γ' hsup hnew hnd => ?_⟩
    exact ⟨.oneR (nodup_ext w (fun n hn => hn) hnew hnd)⟩
  | @tensorL Γ Ξ P z C x y A B Δ h w d ih =>
    obtain ⟨S₁, -, k₁⟩ := ih
    refine ⟨(PJ.mk Γ Ξ (.inp x y P) z C).names ++ S₁, fun n hn => List.mem_append_left _ hn,
      fun Γ' hsup hnew hnd => ?_⟩
    obtain ⟨d'⟩ := k₁ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (List.mem_append_right _ hm)) hnd
    exact ⟨.tensorL x y A B Δ h (nodup_ext w (fun n hn => List.mem_append_left _ hn) hnew hnd) d'⟩
  | @tensorR Γ Ξ P Q x y A B Δ Δ' h w fr d₁ d₂ ih₁ ih₂ =>
    obtain ⟨S₁, hS₁, k₁⟩ := ih₁; obtain ⟨S₂, -, k₂⟩ := ih₂
    refine ⟨(PJ.mk Γ Ξ (.nu y (.out x y (P ∣ Q))) x (A ⊗ B)).names ++ S₁ ++ S₂,
      fun n hn => by simp [hn], fun Γ' hsup hnew hnd => ?_⟩
    obtain ⟨d₁'⟩ := k₁ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (by simp [hm])) hnd
    obtain ⟨d₂'⟩ := k₂ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (by simp [hm])) hnd
    exact ⟨.tensorR Δ Δ' h (nodup_ext w (fun n hn => by simp [hn]) hnew hnd)
      (fresh_ext fr (by simp [hS₁ y mem_names_chan]) hnew) d₁' d₂'⟩
  | @lolliL Γ Ξ P Q z C x y A B Δ Δ' h w fr d₁ d₂ ih₁ ih₂ =>
    obtain ⟨S₁, hS₁, k₁⟩ := ih₁; obtain ⟨S₂, -, k₂⟩ := ih₂
    refine ⟨(PJ.mk Γ Ξ (.nu y (.out x y (P ∣ Q))) z C).names ++ S₁ ++ S₂,
      fun n hn => by simp [hn], fun Γ' hsup hnew hnd => ?_⟩
    obtain ⟨d₁'⟩ := k₁ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (by simp [hm])) hnd
    obtain ⟨d₂'⟩ := k₂ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (by simp [hm])) hnd
    exact ⟨.lolliL x y A B Δ Δ' h (nodup_ext w (fun n hn => by simp [hn]) hnew hnd)
      (fresh_ext fr (by simp [hS₁ y mem_names_chan]) hnew) d₁' d₂'⟩
  | @lolliR Γ Ξ P x y A B w d ih =>
    obtain ⟨S₁, -, k₁⟩ := ih
    refine ⟨(PJ.mk Γ Ξ (.inp x y P) x (A ⊸ B)).names ++ S₁, fun n hn => List.mem_append_left _ hn,
      fun Γ' hsup hnew hnd => ?_⟩
    obtain ⟨d'⟩ := k₁ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (List.mem_append_right _ hm)) hnd
    exact ⟨.lolliR (nodup_ext w (fun n hn => List.mem_append_left _ hn) hnew hnd) d'⟩
  | @cut Γ Ξ P Q z C x A Δ Δ' h w fr d₁ d₂ ih₁ ih₂ =>
    obtain ⟨S₁, hS₁, k₁⟩ := ih₁; obtain ⟨S₂, -, k₂⟩ := ih₂
    refine ⟨(PJ.mk Γ Ξ (.nu x (P ∣ Q)) z C).names ++ S₁ ++ S₂,
      fun n hn => by simp [hn], fun Γ' hsup hnew hnd => ?_⟩
    obtain ⟨d₁'⟩ := k₁ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (by simp [hm])) hnd
    obtain ⟨d₂'⟩ := k₂ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (by simp [hm])) hnd
    exact ⟨.cut x A Δ Δ' h (nodup_ext w (fun n hn => by simp [hn]) hnew hnd)
      (fresh_ext fr (by simp [hS₁ x mem_names_chan]) hnew) d₁' d₂'⟩
  | @cutU Γ Ξ P Q z C u y A w fr d₁ d₂ ih₁ ih₂ =>
    obtain ⟨S₁, -, k₁⟩ := ih₁; obtain ⟨S₂, hS₂, k₂⟩ := ih₂
    refine ⟨(PJ.mk Γ Ξ (.nu u (.rep u y P ∣ Q)) z C).names ++ S₁ ++ S₂,
      fun n hn => by simp [hn], fun Γ' hsup hnew hnd => ?_⟩
    obtain ⟨d₁'⟩ := k₁ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (by simp [hm])) hnd
    have huS : u ∈ (PJ.mk Γ Ξ (.nu u (.rep u y P ∣ Q)) z C).names ++ S₁ ++ S₂ := by
      simp [hS₂ u (mem_names_unr (A := A) (List.mem_cons_self ..))]
    have hu' : u ∉ Γ.map (·.1) := by
      have := unr_nodup_of d₂.nodup
      simp only [List.map_cons, List.nodup_cons] at this; exact this.1
    obtain ⟨h1, h2, h3⟩ := ext_cons (A := A) hsup hnew hnd huS hu'
    obtain ⟨d₂'⟩ := k₂ ((u, A) :: Γ') h1
      (fun p hp hpΓ hm => h2 p hp hpΓ (by simp [hm])) h3
    exact ⟨.cutU u y A (nodup_ext w (fun n hn => by simp [hn]) hnew hnd)
      (fresh_ext fr huS hnew) d₁' d₂'⟩
  | @copy Γ Ξ P z C u y A hΓ w fr d ih =>
    obtain ⟨S₁, hS₁, k₁⟩ := ih
    refine ⟨(PJ.mk Γ Ξ (.nu y (.out u y P)) z C).names ++ S₁, fun n hn => List.mem_append_left _ hn,
      fun Γ' hsup hnew hnd => ?_⟩
    obtain ⟨d'⟩ := k₁ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (List.mem_append_right _ hm)) hnd
    exact ⟨.copy u y A (hsup _ hΓ) (nodup_ext w (fun n hn => List.mem_append_left _ hn) hnew hnd)
      (fresh_ext fr (List.mem_append_right _
        (hS₁ y (mem_names_lin (A := A) (List.mem_cons_self ..)))) hnew) d'⟩
  | @bangL Γ Ξ P P' z C x u A Δ h hb hr w d ih =>
    obtain ⟨S₁, hS₁, k₁⟩ := ih
    refine ⟨(PJ.mk Γ Ξ P' z C).names ++ S₁, fun n hn => List.mem_append_left _ hn,
      fun Γ' hsup hnew hnd => ?_⟩
    have huS : u ∈ (PJ.mk Γ Ξ P' z C).names ++ S₁ :=
      List.mem_append_right _ (hS₁ u (mem_names_unr (A := A) (List.mem_cons_self ..)))
    have hu' : u ∉ Γ.map (·.1) := by
      have := unr_nodup_of d.nodup
      simp only [List.map_cons, List.nodup_cons] at this; exact this.1
    obtain ⟨h1, h2, h3⟩ := ext_cons (A := A) hsup hnew hnd huS hu'
    obtain ⟨d'⟩ := k₁ ((u, A) :: Γ') h1
      (fun p hp hpΓ hm => h2 p hp hpΓ (List.mem_append_right _ hm)) h3
    exact ⟨.bangL x u A Δ h hb hr (nodup_ext w (fun n hn => List.mem_append_left _ hn) hnew hnd) d'⟩
  | @bangR Γ Q x y A w d ih =>
    obtain ⟨S₁, -, k₁⟩ := ih
    refine ⟨(PJ.mk Γ [] (.rep x y Q) x (!A)).names ++ S₁, fun n hn => List.mem_append_left _ hn,
      fun Γ' hsup hnew hnd => ?_⟩
    obtain ⟨d'⟩ := k₁ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (List.mem_append_right _ hm)) hnd
    exact ⟨.bangR (nodup_ext w (fun n hn => List.mem_append_left _ hn) hnew hnd) d'⟩
  | @plusL Γ Ξ P Q z C x A B Δ h w d₁ d₂ ih₁ ih₂ =>
    obtain ⟨S₁, -, k₁⟩ := ih₁; obtain ⟨S₂, -, k₂⟩ := ih₂
    refine ⟨(PJ.mk Γ Ξ (.case x P Q) z C).names ++ S₁ ++ S₂,
      fun n hn => by simp [hn], fun Γ' hsup hnew hnd => ?_⟩
    obtain ⟨d₁'⟩ := k₁ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (by simp [hm])) hnd
    obtain ⟨d₂'⟩ := k₂ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (by simp [hm])) hnd
    exact ⟨.plusL x A B Δ h (nodup_ext w (fun n hn => by simp [hn]) hnew hnd) d₁' d₂'⟩
  | @withL₂ Γ Ξ P z C x A B Δ h w d ih =>
    obtain ⟨S₁, -, k₁⟩ := ih
    refine ⟨(PJ.mk Γ Ξ (.inr x P) z C).names ++ S₁, fun n hn => List.mem_append_left _ hn,
      fun Γ' hsup hnew hnd => ?_⟩
    obtain ⟨d'⟩ := k₁ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (List.mem_append_right _ hm)) hnd
    exact ⟨.withL₂ x A B Δ h (nodup_ext w (fun n hn => List.mem_append_left _ hn) hnew hnd) d'⟩
  | @withR Γ Ξ P Q x A B w d₁ d₂ ih₁ ih₂ =>
    obtain ⟨S₁, -, k₁⟩ := ih₁; obtain ⟨S₂, -, k₂⟩ := ih₂
    refine ⟨(PJ.mk Γ Ξ (.case x P Q) x (A & B)).names ++ S₁ ++ S₂,
      fun n hn => by simp [hn], fun Γ' hsup hnew hnd => ?_⟩
    obtain ⟨d₁'⟩ := k₁ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (by simp [hm])) hnd
    obtain ⟨d₂'⟩ := k₂ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (by simp [hm])) hnd
    exact ⟨.withR (nodup_ext w (fun n hn => by simp [hn]) hnew hnd) d₁' d₂'⟩
  | @withL₁ Γ Ξ P z C x A B Δ h w d ih =>
    obtain ⟨S₁, -, k₁⟩ := ih
    refine ⟨(PJ.mk Γ Ξ (.inl x P) z C).names ++ S₁, fun n hn => List.mem_append_left _ hn,
      fun Γ' hsup hnew hnd => ?_⟩
    obtain ⟨d'⟩ := k₁ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (List.mem_append_right _ hm)) hnd
    exact ⟨.withL₁ x A B Δ h (nodup_ext w (fun n hn => List.mem_append_left _ hn) hnew hnd) d'⟩
  | @plusR₁ Γ Ξ P x A B w d ih =>
    obtain ⟨S₁, -, k₁⟩ := ih
    refine ⟨(PJ.mk Γ Ξ (.inl x P) x (A ⊕ B)).names ++ S₁, fun n hn => List.mem_append_left _ hn,
      fun Γ' hsup hnew hnd => ?_⟩
    obtain ⟨d'⟩ := k₁ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (List.mem_append_right _ hm)) hnd
    exact ⟨.plusR₁ (nodup_ext w (fun n hn => List.mem_append_left _ hn) hnew hnd) d'⟩
  | @plusR₂ Γ Ξ P x A B w d ih =>
    obtain ⟨S₁, -, k₁⟩ := ih
    refine ⟨(PJ.mk Γ Ξ (.inr x P) x (A ⊕ B)).names ++ S₁, fun n hn => List.mem_append_left _ hn,
      fun Γ' hsup hnew hnd => ?_⟩
    obtain ⟨d'⟩ := k₁ Γ' hsup (fun p hp hpΓ hm => hnew p hp hpΓ (List.mem_append_right _ hm)) hnd
    exact ⟨.plusR₂ (nodup_ext w (fun n hn => List.mem_append_left _ hn) hnew hnd) d'⟩
  | @equiv Γ Δ P Q z C e d ih =>
    obtain ⟨S₁, hS₁, k₁⟩ := ih
    refine ⟨S₁, fun n hn => hS₁ n hn, fun Γ' hsup hnew hnd => ?_⟩
    obtain ⟨d'⟩ := k₁ Γ' hsup hnew hnd
    exact ⟨.equiv e d'⟩

/-- **Weakening** by an unrestricted hypothesis whose name is new to the
judgment. -/
theorem Typ.weaken {Γ Δ : List Hyp} {P : Proc} {z : Name} {C : Form}
    (t : Typ ⟨Γ, Δ, P, z, C⟩) {u : Name} (hu : u ∉ (PJ.mk Γ Δ P z C).names) (A : Form) :
    Nonempty (Typ ⟨(u, A) :: Γ, Δ, P, z, C⟩) := by
  obtain ⟨S, hS, k⟩ := t.weak_aux
  obtain ⟨v, hv⟩ := fresh_for (S ++ u :: P.fn ++ (PJ.mk Γ Δ P z C).names)
  have hvS : v ∉ S := fun h => hv (by simp [h])
  have hvu : v ≠ u := fun h => hv (by simp [h])
  have hvP : v ∉ P.fn := fun h => hv (by simp [h])
  have hvn : v ∉ (PJ.mk Γ Δ P z C).names := fun h => hv (by simp [h])
  have hnd : (((v, A) :: Γ).map (·.1)).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => hvn (by simp only [PJ.names, List.mem_append]; exact .inl (.inl hm)),
      unr_nodup_of t.nodup⟩
  obtain ⟨d⟩ := k ((v, A) :: Γ) (fun p hp => List.mem_cons_of_mem _ hp)
    (fun p hp hpΓ => by
      rcases List.mem_cons.1 hp with e | e
      · subst e; exact hvS
      · exact absurd e hpΓ) hnd
  obtain ⟨d'⟩ := d.swap v u
  obtain ⟨h1, h2, h3, h4⟩ := names_ne_of_not_mem hvn hu
  have e : PJ.swap v u ⟨(v, A) :: Γ, Δ, P, z, C⟩ = ⟨(u, A) :: Γ, Δ, P.swap v u, z, C⟩ := by
    simp only [PJ.swap, List.map_cons, map_hs_id h1, map_hs_id h2, tr_of_ne h3 h4, hs, tr_left]
  rw [e] at d'
  have huP : u ∉ P.fn := fun hm => hu (t.fn_names hm)
  exact ⟨.equiv (.alpha (swap_fresh hvP huP)) d'⟩

/-- **Exchange** in the unrestricted zone. -/
theorem Typ.perm_unr {Γ Γ' Δ : List Hyp} {P : Proc} {z : Name} {C : Form}
    (t : Typ ⟨Γ, Δ, P, z, C⟩) (hp : Γ.Perm Γ') : Nonempty (Typ ⟨Γ', Δ, P, z, C⟩) := by
  obtain ⟨S, -, k⟩ := t.weak_aux
  exact k Γ' (fun p h => hp.subset h) (fun p h h' => absurd (hp.symm.subset h) h')
    ((hp.map (·.1)).nodup_iff.1 (unr_nodup_of t.nodup))

/-! ## T!L with a swap -/

/-- T!L, concluding the process with the two names swapped, without the
side condition on bound names (it is met by an α-variant). -/
theorem Typ.bangL_swap {Γ Δ Ξ : List Hyp} {P P' : Proc} {z u x : Name} {A C : Form}
    (t : Typ ⟨(u, A) :: Γ, Δ, P, z, C⟩) (h : Ξ.Perm ((x, !A) :: Δ))
    (w : (PJ.mk Γ Ξ P' z C).names.Nodup) : Nonempty (Typ ⟨Γ, Ξ, P.swap u x, z, C⟩) := by
  obtain ⟨P₀, hα, hb⟩ := alpha_avoid [x] P
  have t₀ : Typ ⟨(u, A) :: Γ, Δ, P₀, z, C⟩ := .equiv (.alpha hα) t
  have t₁ : Typ ⟨Γ, Ξ, P₀.rename x u, z, C⟩ := .bangL x u A Δ h (hb x (by simp)) rfl w t₀
  refine ⟨.equiv ?_ t₁⟩
  by_cases hxu : x = u
  · subst hxu; rw [rename_same, swap_self]; exact .alpha hα.symm
  · have hxP : x ∉ P₀.fn := by
      intro hm
      have hm' := t.fn_names ((fn_alpha hα x).2 hm)
      have hxΞ : (x, !A) ∈ Ξ := h.symm.subset (List.mem_cons_self ..)
      have hw := t.nodup
      simp only [PJ.names, List.map_cons, List.mem_append, List.mem_cons, List.mem_map,
        List.mem_singleton, List.not_mem_nil, or_false] at hm'
      rcases hm' with ((e | ⟨p, hp, e⟩) | ⟨p, hp, e⟩) | e
      · exact hxu e
      · exact unr_not_lin w (A := p.2) (e ▸ hp) hxΞ
      · have hpΞ : p ∈ Ξ := h.symm.subset (List.mem_cons_of_mem _ hp)
        have hn := w
        simp only [PJ.names, List.nodup_append] at hn
        have hl := (h.map (·.1)).nodup_iff.1 hn.1.2.1
        simp only [List.map_cons, List.nodup_cons] at hl
        exact hl.1 (List.mem_map.2 ⟨p, hp, e⟩)
      · exact lin_ne_chan w hxΞ e
    exact .trans (.alpha (rename_alpha_swap hxP (hb x (by simp)))) (.alpha (hα.symm.swap u x))

/-! ## Pulling a transition back through a renaming -/

theorem Label.swap_self (a : Name) (α : Label) : α.swap a a = α := by
  cases α <;> simp [Label.swap, tr_self]

theorem Trans.rename_pull {P R : Proc} {α : Label} {x u : Name} (t : Trans (P.rename x u) α R)
    (hf : x ∉ P.fn ∨ x = u) (hb : x ∉ P.bn) : Trans P (α.swap u x) (R.swap u x) := by
  by_cases hxu : x = u
  · subst hxu; rw [rename_same] at t; rw [Label.swap_self, swap_self]; exact t
  · have hf' : x ∉ P.fn := hf.resolve_right hxu
    have t1 : Trans (P.swap u x) α R := Trans.of_alpha (rename_alpha_swap hf' hb).symm t
    have := t1.swap u x
    rwa [swap_swap] at this

/-- The transitions of `(νy)x⟨y⟩.P`: a bound output on `x`. -/
theorem Trans.bout_prefix_inv {x y : Name} {P R : Proc} {α : Label}
    (t : Trans (.nu y (.out x y P)) α R) :
    ∃ w R₁, α = .bout x w ∧ Alpha P R₁ ∧ R = R₁.swap y w := by
  rcases t.nu_inv [] with ⟨v, R₁, -, hvα, hvy, -, t1, -⟩ | ⟨x', w, R₁, rfl, -, -, t1, rfl⟩
  · obtain ⟨e, -⟩ := t1.out_inv
    have e' := congrArg (Label.swap y v) e
    rw [Label.swap_swap] at e'
    subst e'
    exact absurd (by simp [Label.swap, Label.names, tr_left]) hvα
  · obtain ⟨e, h⟩ := t1.out_inv
    cases e
    exact ⟨w, R₁, rfl, h, rfl⟩

/-! ## Which labels a typed process can do (part of CPT Lemma A.1) -/

/-- **A typed process makes no free output, and on an unrestricted name
only a bound output** (CPT Lemma A.1, item 12, for `y ∈ Γ`). -/
theorem Typ.label {j : PJ} (t : Typ j) : ∀ {α : Label} {R : Proc}, Trans j.proc α R →
    (∀ a b, α ≠ .out a b) ∧ (∀ a A, α.subj = some a → (a, A) ∈ j.unr → ∃ b, α = .bout a b) := by
  induction t with
  | oneL x Δ h w d ih => exact ih
  | oneR w => intro α R t; exact t.nil_inv.elim
  | @tensorL Γ Ξ P z C x y A B Δ h w d _ =>
    intro α R t
    obtain ⟨v, rfl, -⟩ := t.inp_inv
    refine ⟨fun _ _ e => (by cases e), fun a A' hs hA => ?_⟩
    cases hs
    exact (unr_not_lin w hA (h.symm.subset (List.mem_cons_self ..))).elim
  | @tensorR Γ Ξ P Q x y A B Δ Δ' h w fr d₁ d₂ _ _ =>
    intro α R t
    obtain ⟨v, R₁, rfl, -, -⟩ := t.bout_prefix_inv
    refine ⟨fun _ _ e => (by cases e), fun a A' hs hA => ?_⟩
    cases hs
    exact (unr_ne_chan w hA rfl).elim
  | @lolliL Γ Ξ P Q z C x y A B Δ Δ' h w fr d₁ d₂ _ _ =>
    intro α R t
    obtain ⟨v, R₁, rfl, -, -⟩ := t.bout_prefix_inv
    refine ⟨fun _ _ e => (by cases e), fun a A' hs hA => ?_⟩
    cases hs
    exact (unr_not_lin w hA (h.symm.subset (List.mem_cons_self ..))).elim
  | @lolliR Γ Ξ P x y A B w d _ =>
    intro α R t
    obtain ⟨v, rfl, -⟩ := t.inp_inv
    refine ⟨fun _ _ e => (by cases e), fun a A' hs hA => ?_⟩
    cases hs
    exact (unr_ne_chan w hA rfl).elim
  | @cut Γ Ξ P Q z C x A Δ Δ' h w fr d₁ d₂ ih₁ ih₂ =>
    intro α R t
    have hxΓ : ∀ A', (x, A') ∉ Γ := fun A' hm => fr (mem_names_unr hm)
    rcases t.nu_inv [] with ⟨v, R₁, -, hvα, hvx, -, t1, -⟩ | ⟨a, w', R₁, rfl, -, -, t1, -⟩
    · rcases t1.par_inv with ⟨P', -, t2, -⟩ | ⟨-, Q', t2, -⟩ | ⟨_, _, _, _, e, -⟩ |
        ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
      · obtain ⟨k1, k2⟩ := ih₁ t2
        refine ⟨fun a b e => k1 (tr x v a) (tr x v b) (by subst e; rfl), fun a A' hs hA => ?_⟩
        have ha : a ≠ x := fun e => hxΓ A' (e ▸ hA)
        have hav : a ≠ v := by
          intro e; subst e; apply hvα
          cases α <;> simp_all [Label.subj, Label.names]
        obtain ⟨b, hb⟩ := k2 a A' (by cases α <;> simp_all [Label.subj, Label.swap, tr_of_ne ha hav]) hA
        refine ⟨tr x v b, ?_⟩
        have := congrArg (Label.swap x v) hb
        rw [Label.swap_swap] at this
        rw [this]; simp [Label.swap, tr_of_ne ha hav]
      · obtain ⟨k1, k2⟩ := ih₂ t2
        refine ⟨fun a b e => k1 (tr x v a) (tr x v b) (by subst e; rfl), fun a A' hs hA => ?_⟩
        have ha : a ≠ x := fun e => hxΓ A' (e ▸ hA)
        have hav : a ≠ v := by
          intro e; subst e; apply hvα
          cases α <;> simp_all [Label.subj, Label.names]
        obtain ⟨b, hb⟩ := k2 a A' (by cases α <;> simp_all [Label.subj, Label.swap, tr_of_ne ha hav]) hA
        refine ⟨tr x v b, ?_⟩
        have := congrArg (Label.swap x v) hb
        rw [Label.swap_swap] at this
        rw [this]; simp [Label.swap, tr_of_ne ha hav]
      all_goals
        have e' := congrArg (Label.swap x v) e
        rw [Label.swap_swap] at e'
        subst e'
        exact ⟨fun _ _ e => (by cases e), fun _ _ hs => by cases hs⟩
    · rcases t1.par_inv with ⟨P', -, t2, -⟩ | ⟨-, Q', t2, -⟩ | ⟨_, _, _, _, e, -⟩ |
        ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
      · exact absurd rfl ((ih₁ t2).1 a x)
      · exact absurd rfl ((ih₂ t2).1 a x)
      all_goals cases e
  | @cutU Γ Ξ P Q z C u y A w fr d₁ d₂ _ ih₂ =>
    intro α R t
    have huΓ : ∀ A', (u, A') ∉ Γ := fun A' hm => fr (mem_names_unr hm)
    rcases t.nu_inv [] with ⟨v, R₁, -, hvα, hvu, -, t1, -⟩ | ⟨a, w', R₁, rfl, -, -, t1, -⟩
    · rcases t1.par_inv with ⟨P', -, t2, -⟩ | ⟨-, Q', t2, -⟩ | ⟨_, _, _, _, e, -⟩ |
        ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
      · obtain ⟨b, e, -⟩ := t2.rep_inv
        exfalso; apply hvα
        have e' := congrArg (Label.swap u v) e
        rw [Label.swap_swap] at e'
        rw [e']; simp [Label.swap, Label.names, tr_left]
      · obtain ⟨k1, k2⟩ := ih₂ t2
        refine ⟨fun a b e => k1 (tr u v a) (tr u v b) (by subst e; rfl), fun a A' hs hA => ?_⟩
        have ha : a ≠ u := fun e => huΓ A' (e ▸ hA)
        have hav : a ≠ v := by
          intro e; subst e; apply hvα
          cases α <;> simp_all [Label.subj, Label.names]
        obtain ⟨b, hb⟩ := k2 a A' (by cases α <;> simp_all [Label.subj, Label.swap, tr_of_ne ha hav])
          (List.mem_cons_of_mem _ hA)
        refine ⟨tr u v b, ?_⟩
        have := congrArg (Label.swap u v) hb
        rw [Label.swap_swap] at this
        rw [this]; simp [Label.swap, tr_of_ne ha hav]
      all_goals
        have e' := congrArg (Label.swap u v) e
        rw [Label.swap_swap] at e'
        subst e'
        exact ⟨fun _ _ e => (by cases e), fun _ _ hs => by cases hs⟩
    · rcases t1.par_inv with ⟨P', -, t2, -⟩ | ⟨-, Q', t2, -⟩ | ⟨_, _, _, _, e, -⟩ |
        ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
      · obtain ⟨b, e, -⟩ := t2.rep_inv; cases e
      · exact absurd rfl ((ih₂ t2).1 a u)
      all_goals cases e
  | @copy Γ Ξ P z C u y A hΓ w fr d _ =>
    intro α R t
    obtain ⟨v, R₁, rfl, -, -⟩ := t.bout_prefix_inv
    exact ⟨fun _ _ e => (by cases e), fun a A' hs hA => by cases hs; exact ⟨v, rfl⟩⟩
  | @bangL Γ Ξ P P' z C x u A Δ h hb hr w d ih =>
    intro α R t
    subst hr
    have hxΞ : (x, !A) ∈ Ξ := h.symm.subset (List.mem_cons_self ..)
    have hf : x ∉ P.fn ∨ x = u := by
      by_cases hxu : x = u
      · exact .inr hxu
      · refine .inl fun hm => ?_
        have hm' := d.fn_names hm
        simp only [PJ.names, List.map_cons, List.mem_append, List.mem_cons, List.mem_map,
          List.mem_singleton, List.not_mem_nil, or_false] at hm'
        rcases hm' with ((e | ⟨p, hp, e⟩) | ⟨p, hp, e⟩) | e
        · exact hxu e
        · exact unr_not_lin w (A := p.2) (e ▸ hp) hxΞ
        · have hn := w
          simp only [PJ.names, List.nodup_append] at hn
          have hl := (h.map (·.1)).nodup_iff.1 hn.1.2.1
          simp only [List.map_cons, List.nodup_cons] at hl
          exact hl.1 (List.mem_map.2 ⟨p, hp, e⟩)
        · exact lin_ne_chan w hxΞ e
    have t1 := t.rename_pull hf hb
    obtain ⟨k1, k2⟩ := ih t1
    refine ⟨fun a b e => k1 (tr u x a) (tr u x b) (by subst e; rfl), fun a A' hs hA => ?_⟩
    have hax : a ≠ x := fun e => unr_not_lin w hA (e ▸ hxΞ)
    have hau : a ≠ u := by
      intro e; subst e
      have := unr_nodup_of d.nodup
      simp only [List.map_cons, List.nodup_cons] at this
      exact this.1 (List.mem_map.2 ⟨_, hA, rfl⟩)
    obtain ⟨b, hb'⟩ := k2 a A' (by cases α <;> simp_all [Label.subj, Label.swap, tr_of_ne hau hax])
      (List.mem_cons_of_mem _ hA)
    refine ⟨tr u x b, ?_⟩
    have := congrArg (Label.swap u x) hb'
    rw [Label.swap_swap] at this
    rw [this]; simp [Label.swap, tr_of_ne hau hax]
  | @bangR Γ Q x y A w d _ =>
    intro α R t
    obtain ⟨v, rfl, -⟩ := t.rep_inv
    refine ⟨fun _ _ e => (by cases e), fun a A' hs hA => ?_⟩
    cases hs
    exact (unr_ne_chan w hA rfl).elim
  | @plusL Γ Ξ P Q z C x A B Δ h w d₁ d₂ _ _ =>
    intro α R t
    rcases t.case_inv with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    · refine ⟨fun _ _ e => (by cases e), fun a A' hs hA => ?_⟩
      cases hs
      exact (unr_not_lin w hA (h.symm.subset (List.mem_cons_self ..))).elim
  | @withL₂ Γ Ξ P z C x A B Δ h w d _ =>
    intro α R t
    obtain ⟨rfl, -⟩ := t.inr_inv
    refine ⟨fun _ _ e => (by cases e), fun a A' hs hA => ?_⟩
    cases hs
    exact (unr_not_lin w hA (h.symm.subset (List.mem_cons_self ..))).elim
  | @withR Γ Ξ P Q x A B w d₁ d₂ _ _ =>
    intro α R t
    rcases t.case_inv with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    · refine ⟨fun _ _ e => (by cases e), fun a A' hs hA => ?_⟩
      cases hs
      exact (unr_ne_chan w hA rfl).elim
  | @withL₁ Γ Ξ P z C x A B Δ h w d _ =>
    intro α R t
    obtain ⟨rfl, -⟩ := t.inl_inv
    refine ⟨fun _ _ e => (by cases e), fun a A' hs hA => ?_⟩
    cases hs
    exact (unr_not_lin w hA (h.symm.subset (List.mem_cons_self ..))).elim
  | @plusR₁ Γ Ξ P x A B w d _ =>
    intro α R t
    obtain ⟨rfl, -⟩ := t.inl_inv
    refine ⟨fun _ _ e => (by cases e), fun a A' hs hA => ?_⟩
    cases hs
    exact (unr_ne_chan w hA rfl).elim
  | @plusR₂ Γ Ξ P x A B w d _ =>
    intro α R t
    obtain ⟨rfl, -⟩ := t.inr_inv
    refine ⟨fun _ _ e => (by cases e), fun a A' hs hA => ?_⟩
    cases hs
    exact (unr_ne_chan w hA rfl).elim
  | equiv e d ih =>
    intro α R t
    obtain ⟨R', t', -⟩ := Trans.of_scong e t
    exact ih t'

end PiDILL

#axioms_within_file [propext, Quot.sound]
