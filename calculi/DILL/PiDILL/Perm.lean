/-
Permutations of zones, by counting, without `Classical.choice`: the
lemmas of `DILL/Perm.lean` (`permB`, `sub`, `subAll`, `perm_cons_erase`
and the tactic `perm_count`), made generic over a type with
`DecidableEq`, for the zones of πDILL, lists of `Hyp = Name × Form`.

DILL's are stated over `List Form` and cannot be used for `List Hyp` as
they stand.  A second reason for a namespace of its own: on `Name × Form`
Lean finds two instances of `BEq`, the one of the product (`instBEqProd`)
and the one from `DecidableEq`; `List.erase` written at `List Hyp` takes
the first, and the lemmas below are about the second.  So the rules erase
with `Zone.erase`, whose `BEq` is the one from `DecidableEq`.

Theory file: it ends with its bound on axioms.
-/
import DILL.Perm

namespace PiDILL.Zone

variable {α : Type} [DecidableEq α]

/-! ## `erase` -/

/-- `l` with one occurrence of `a` taken out (the first), by the `BEq` of
`DecidableEq`. -/
def erase (l : List α) (a : α) : List α := l.erase a

theorem erase_cons (a b : α) (l : List α) :
    erase (b :: l) a = if b = a then l else b :: erase l a := by
  unfold erase
  rw [List.erase_cons]
  by_cases h : b = a
  · subst h; simp
  · have : (b == a) = false := by simpa using h
    simp [this, h]

/-- A list that has `a` is a permutation of `a` and the rest. -/
theorem perm_cons_erase {a : α} {l : List α} (h : a ∈ l) : l.Perm (a :: erase l a) := by
  induction l with
  | nil => cases h
  | cons c l ih =>
    rw [erase_cons]
    by_cases hc : c = a
    · subst hc
      simp only [if_true]
      exact List.Perm.refl _
    · simp only [hc, if_false]
      rcases List.mem_cons.1 h with h | h
      · exact absurd h.symm hc
      · exact ((ih h).cons c).trans (List.Perm.swap a c _)

/-! ## Counting -/

/-- One if the two are the same, zero if not. -/
def ind (b a : α) : Nat := if b = a then 1 else 0

theorem ind_self (a : α) : ind a a = 1 := by simp [ind]

theorem count_cons' (a b : α) (l : List α) : (b :: l).count a = l.count a + ind b a := by
  rw [List.count_cons]
  unfold ind
  by_cases h : b = a <;> simp [h]

/-- Two lists in which every member occurs the same number of times are
permutations of each other. -/
theorem perm_of_count {l₁ l₂ : List α} (h : ∀ a, l₁.count a = l₂.count a) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons b l₂ =>
      have := h b
      rw [count_cons', ind_self, List.count_nil] at this
      exact absurd this (Nat.succ_ne_zero _).symm
  | cons a l₁ ih =>
    have ha : a ∈ l₂ := by
      apply List.count_pos_iff.1
      have := h a
      rw [count_cons', ind_self] at this
      omega
    have hp := perm_cons_erase ha
    refine (List.Perm.cons a (ih fun b => ?_)).trans hp.symm
    have h1 := h b
    have h2 := hp.count_eq b
    rw [count_cons'] at h1 h2
    omega

open Lean in
/-- **A permutation, by counting.**  `zperm_count [h₁, …, hₙ]` closes a
goal `l₁.Perm l₂` where the `hᵢ` are proofs of permutations: it counts the
occurrences of a member `x` in every list, and leaves the arithmetic to
`omega`. -/
macro "zperm_count" "[" hs:term,* "]" : tactic => do
  let x := mkIdent `x
  let mut tac ← `(tactic| ((try simp only [count_cons', List.count_append, List.count_nil] at *)
    <;> omega))
  for h in hs.getElems.reverse do
    tac ← `(tactic| (have := List.Perm.count_eq $h $x; $tac))
  `(tactic| (refine perm_of_count (fun $x => ?_); $tac))

/-! ## Deciding a permutation -/

/-- The two lists have every member of either the same number of times. -/
def permB (l₁ l₂ : List α) : Bool := (l₁ ++ l₂).all fun a => l₁.count a == l₂.count a

theorem permB_iff {l₁ l₂ : List α} : permB l₁ l₂ = true ↔ l₁.Perm l₂ := by
  constructor
  · intro h
    refine perm_of_count fun a => ?_
    by_cases ha : a ∈ l₁ ++ l₂
    · have := List.all_eq_true.1 h a ha
      simpa using this
    · have h₁ : a ∉ l₁ := fun h' => ha (List.mem_append.2 (.inl h'))
      have h₂ : a ∉ l₂ := fun h' => ha (List.mem_append.2 (.inr h'))
      rw [List.count_eq_zero_of_not_mem h₁, List.count_eq_zero_of_not_mem h₂]
  · intro h
    refine List.all_eq_true.2 fun a _ => ?_
    simpa using h.count_eq a

/-! ## What the rules need of a permutation -/

omit [DecidableEq α] in
theorem perm_nil_eq {l : List α} (h : l.Perm []) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => exact absurd h.length_eq (by simp)

/-- What is left of `l` when one occurrence of each member of `Γ` is taken
out. -/
def sub (l Γ : List α) : List α := Γ.foldl erase l

theorem perm_erase_of_cons {a : α} {l l' : List α} (h : l.Perm (a :: l')) :
    (erase l a).Perm l' := by
  have ha : a ∈ l := h.mem_iff.2 (List.mem_cons_self ..)
  have hp := perm_cons_erase ha
  zperm_count [h, hp]

/-- Where `l` is `Γ` and `Δ` together, `sub l Γ` is `Δ`. -/
theorem sub_perm {l Γ Δ : List α} (h : l.Perm (Γ ++ Δ)) : (sub l Γ).Perm Δ := by
  induction Γ generalizing l with
  | nil => exact h
  | cons a Γ ih => exact ih (perm_erase_of_cons h)

/-! ## A part of a list, checked in one pass -/

/-- **`Γ` is a part of `l`**: each member of `Γ` in turn is in what is
left of `l`. -/
def subAll : List α → List α → Bool
  | _, [] => true
  | l, a :: Γ => decide (a ∈ l) && subAll (erase l a) Γ

/-- The one pass decides what the rules ask: `l` is `Γ` and what `sub`
leaves, together. -/
theorem subAll_iff {l Γ : List α} : subAll l Γ = true ↔ l.Perm (Γ ++ sub l Γ) := by
  induction Γ generalizing l with
  | nil => exact ⟨fun _ => .refl _, fun _ => rfl⟩
  | cons a Γ ih =>
    have hs : sub l (a :: Γ) = sub (erase l a) Γ := rfl
    constructor
    · intro h
      have h' : (decide (a ∈ l) && subAll (erase l a) Γ) = true := h
      have h₁ := (Bool.and_eq_true_iff.1 h').1
      have h₂ := (Bool.and_eq_true_iff.1 h').2
      have ha : a ∈ l := of_decide_eq_true h₁
      rw [hs]
      exact (perm_cons_erase ha).trans ((ih.1 h₂).cons a)
    · intro h
      rw [hs] at h
      have h : l.Perm (a :: (Γ ++ sub (erase l a) Γ)) := h
      have ha : a ∈ l := h.mem_iff.2 (List.mem_cons_self ..)
      have h₂ := ih.2 (perm_erase_of_cons h)
      show (decide (a ∈ l) && subAll (erase l a) Γ) = true
      exact Bool.and_eq_true_iff.2 ⟨decide_eq_true ha, h₂⟩

end PiDILL.Zone

#axioms_within_file [propext, Quot.sound]
