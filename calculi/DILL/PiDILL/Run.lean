/-
Running a process: a computable one-step function on processes, and the
theorem that every process it lists is a reduct (CPT Def. 2.3).

The function puts the process in a standard form, `(νn⃗)(G₁ ∣ … ∣ Gₖ)`
with each `Gᵢ` a prefixed or replicated process, pulling a restriction
out of a parallel composition only where (Sν∣) allows it as it stands,
with no renaming of bound names; where it does not, the function lists
nothing.  It then tries every ordered pair of threads against RC, R!, RL
and RR.  So it is sound (`reducts_sound`) and not complete: a process
whose restrictions must be renamed apart before they move has reductions
the function does not list (`not_reducts_complete`).

Theory file: it ends with its bound on axioms.
-/
import PiDILL.Statements

namespace PiDILL

open DILL Proc

/-! ## Parallel compositions of lists, and their congruences -/

/-- `P₁ ∣ (P₂ ∣ ( … ∣ 0))`. -/
def parL : List Proc → Proc
  | [] => .nil
  | P :: l => P ∣ parL l

theorem nus_append (ms ns : List Name) (P : Proc) : nus (ms ++ ns) P = nus ms (nus ns P) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [nus, ih]

theorem nus_cong (ns : List Name) {P Q : Proc} (h : P ≡ₛ Q) : nus ns P ≡ₛ nus ns Q := by
  induction ns with
  | nil => exact h
  | cons n ns ih => exact .nu n ih

theorem nus_red (ns : List Name) {P Q : Proc} (h : P ⟶ Q) : nus ns P ⟶ nus ns Q := by
  induction ns with
  | nil => exact h
  | cons n ns ih => exact .nu n ih

theorem par_cong_left {P P' : Proc} (Q : Proc) (h : P ≡ₛ P') : (P ∣ Q) ≡ₛ (P' ∣ Q) :=
  .par h (.refl Q)

theorem par_cong_right (P : Proc) {Q Q' : Proc} (h : Q ≡ₛ Q') : (P ∣ Q) ≡ₛ (P ∣ Q') :=
  .par (.refl P) h

/-- `(P ∣ Q) ∣ R ≡ P ∣ (Q ∣ R)`. -/
theorem par_assoc' (P Q R : Proc) : ((P ∣ Q) ∣ R) ≡ₛ (P ∣ (Q ∣ R)) :=
  .symm (.par_assoc P Q R)

/-- `0 ∣ P ≡ P`. -/
theorem nil_par (P : Proc) : (.nil ∣ P) ≡ₛ P :=
  .trans (.par_comm _ _) (.par_nil P)

theorem parL_append (l l' : List Proc) : parL (l ++ l') ≡ₛ (parL l ∣ parL l') := by
  induction l with
  | nil => exact .symm (nil_par _)
  | cons P l ih =>
    exact .trans (par_cong_right P ih) (.par_assoc _ _ _)

theorem parL_perm {l l' : List Proc} (h : l.Perm l') : parL l ≡ₛ parL l' := by
  induction h with
  | nil => exact .refl _
  | cons P _ ih => exact par_cong_right P ih
  | swap x y l =>
    -- `y ∣ (x ∣ R) ≡ x ∣ (y ∣ R)`
    exact .trans (.par_assoc _ _ _)
      (.trans (par_cong_left _ (.par_comm _ _)) (par_assoc' _ _ _))
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- (Sν∣) for a list of restrictions on the right. -/
theorem pull_right {P X : Proc} {ms : List Name} (h : ∀ m ∈ ms, m ∉ P.fn) :
    (P ∣ nus ms X) ≡ₛ nus ms (P ∣ X) := by
  induction ms with
  | nil => exact .refl _
  | cons m ms ih =>
    have hm : m ∉ P.fn := h m (List.mem_cons_self ..)
    have ih' := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    exact .trans (.nu_par m P _ hm) (.nu m ih')

/-- (Sν∣) for a list of restrictions on the left. -/
theorem pull_left {X Y : Proc} {ns : List Name} (h : ∀ n ∈ ns, n ∉ Y.fn) :
    (nus ns X ∣ Y) ≡ₛ nus ns (X ∣ Y) :=
  .trans (.par_comm _ _) (.trans (pull_right h) (nus_cong ns (.par_comm _ _)))

/-! ## The standard form -/

/-- **The standard form** `(νn⃗)(G₁ ∣ … ∣ Gₖ)`: the restrictions and the
threads, or nothing where a restriction cannot be pulled out of a
parallel composition without renaming. -/
def sf : Proc → Option (List Name × List Proc)
  | .nil => some ([], [])
  | .par P Q =>
    match sf P, sf Q with
    | some (ns, ps), some (ms, qs) =>
      if (ms.all fun m => !decide (m ∈ P.fn)) && (ns.all fun n => !decide (n ∈ (parL qs).fn))
      then some (ms ++ ns, ps ++ qs) else none
    | _, _ => none
  | .nu y P => (sf P).map fun r => (y :: r.1, r.2)
  | .out x y P => some ([], [.out x y P])
  | .inp x y P => some ([], [.inp x y P])
  | .rep x y P => some ([], [.rep x y P])
  | .inl x P => some ([], [.inl x P])
  | .inr x P => some ([], [.inr x P])
  | .case x P Q => some ([], [.case x P Q])

theorem guard_sf (G : Proc) : G ≡ₛ parL [G] := .symm (.par_nil G)

theorem sf_sound : ∀ {P : Proc} {ns : List Name} {ps : List Proc},
    sf P = some (ns, ps) → P ≡ₛ nus ns (parL ps)
  | .nil, _, _, h => by
    simp only [sf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .refl _
  | .par P Q, ns', ps', h => by
    simp only [sf] at h
    match hP : sf P, hQ : sf Q with
    | some (ns, ps), some (ms, qs) =>
      rw [hP, hQ] at h
      simp only at h
      split at h
      · next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hc
        have eP := sf_sound hP
        have eQ := sf_sound hQ
        rw [nus_append]
        refine .trans (par_cong_right P eQ) (.trans (pull_right hc.1) (nus_cong ms ?_))
        exact .trans (par_cong_left _ eP)
          (.trans (pull_left hc.2) (nus_cong ns (.symm (parL_append ps qs))))
      · cases h
    | none, _ => rw [hP] at h; cases h
    | some _, none => rw [hP, hQ] at h; cases h
  | .nu y P, ns', ps', h => by
    simp only [sf] at h
    match hP : sf P with
    | some (ns, ps) =>
      rw [hP] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .nu y (sf_sound hP)
    | none => rw [hP] at h; cases h
  | .out .., _, _, h | .inp .., _, _, h | .rep .., _, _, h | .inl .., _, _, h
  | .inr .., _, _, h | .case .., _, _, h => by
    simp only [sf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact guard_sf _

/-! ## The interactions of two threads -/

/-- **One interaction** of a sender or selector `G` with a receiver or
offer `H`, by RC, R!, RL or RR: the threads that replace them. -/
def contract : Proc → Proc → Option (List Proc)
  | .out x y Q, .inp x' z P =>
    if x = x' ∧ y ∉ P.bn then some [Q, P.rename y z] else none
  | .out x y Q, .rep x' z P =>
    if x = x' ∧ y ∉ P.bn then some [Q, P.rename y z, .rep x z P] else none
  | .inl x P, .case x' Q _ => if x = x' then some [P, Q] else none
  | .inr x P, .case x' _ R => if x = x' then some [P, R] else none
  | _, _ => none

theorem contract_sound {G H : Proc} {cs : List Proc} (h : contract G H = some cs) :
    (G ∣ H) ⟶ parL cs := by
  match G, H with
  | .out x y Q, .inp x' z P =>
    simp only [contract] at h
    split at h
    · next hc =>
      obtain ⟨rfl, hb⟩ := hc
      simp only [Option.some.injEq] at h
      subst h
      exact .cong (.refl _) (.comm x y z P Q hb) (par_cong_right _ (guard_sf _))
    · cases h
  | .out x y Q, .rep x' z P =>
    simp only [contract] at h
    split at h
    · next hc =>
      obtain ⟨rfl, hb⟩ := hc
      simp only [Option.some.injEq] at h
      subst h
      exact .cong (.refl _) (.repl x y z P Q hb)
        (par_cong_right _ (par_cong_right _ (guard_sf _)))
    · cases h
  | .inl x P, .case x' Q R =>
    simp only [contract] at h
    split at h
    · next hc =>
      subst hc
      simp only [Option.some.injEq] at h
      subst h
      exact .cong (.refl _) (.left x P Q R) (par_cong_right _ (guard_sf _))
    · cases h
  | .inr x P, .case x' Q R =>
    simp only [contract] at h
    split at h
    · next hc =>
      subst hc
      simp only [Option.some.injEq] at h
      subst h
      exact .cong (.refl _) (.right x P Q R) (par_cong_right _ (guard_sf _))
    · cases h
  | .nil, _ | .par .., _ | .nu .., _ | .inp .., _ | .rep .., _ | .case .., _ => cases h
  | .out .., .nil | .out .., .par .. | .out .., .nu .. | .out .., .out ..
  | .out .., .inl .. | .out .., .inr .. | .out .., .case .. => cases h
  | .inl .., .nil | .inl .., .par .. | .inl .., .nu .. | .inl .., .out .. | .inl .., .inp ..
  | .inl .., .rep .. | .inl .., .inl .. | .inl .., .inr .. => cases h
  | .inr .., .nil | .inr .., .par .. | .inr .., .nu .. | .inr .., .out .. | .inr .., .inp ..
  | .inr .., .rep .. | .inr .., .inl .. | .inr .., .inr .. => cases h

/-! ## The one-step function -/

/-- Each member of a list, with the rest. -/
def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: l => (a, l) :: (picks l).map fun p => (p.1, a :: p.2)

theorem picks_perm {α : Type} : ∀ {l : List α} {b : α} {r : List α},
    (b, r) ∈ picks l → l.Perm (b :: r)
  | [], _, _, h => by cases h
  | a :: l, b, r, h => by
    simp only [picks, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨⟨b', r'⟩, hm, he⟩
    · exact .refl _
    · obtain ⟨rfl, rfl⟩ := he
      exact ((picks_perm hm).cons a).trans (.swap _ _ _)

/-- Each ordered pair of members of a list, with the rest. -/
def pairs (l : List Proc) : List (Proc × Proc × List Proc) :=
  (picks l).flatMap fun p => (picks p.2).map fun q => (p.1, q.1, q.2)

theorem pairs_perm {l : List Proc} {a b : Proc} {r : List Proc}
    (h : (a, b, r) ∈ pairs l) : l.Perm (a :: b :: r) := by
  simp only [pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨⟨a', r₁⟩, h₁, ⟨b', r'⟩, h₂, rfl, rfl, rfl⟩ := h
  exact (picks_perm h₁).trans ((picks_perm h₂).cons _)

/-- **The reducts of a process** that the standard form shows: one for
each ordered pair of threads that interact. -/
def reducts (P : Proc) : List Proc :=
  match sf P with
  | none => []
  | some (ns, ps) =>
    (pairs ps).filterMap fun t => (contract t.1 t.2.1).map fun cs => nus ns (parL (cs ++ t.2.2))

/-- **Every process listed is a reduct** (CPT Def. 2.3). -/
theorem reducts_sound {P Q : Proc} (h : Q ∈ reducts P) : P ⟶ Q := by
  unfold reducts at h
  match hP : sf P with
  | none => rw [hP] at h; cases h
  | some (ns, ps) =>
    rw [hP] at h
    simp only [List.mem_filterMap, Option.map_eq_some_iff] at h
    obtain ⟨⟨a, b, rest⟩, hm, cs, hc, rfl⟩ := h
    have e₁ : P ≡ₛ nus ns ((a ∣ b) ∣ parL rest) :=
      .trans (sf_sound hP) (nus_cong ns (.trans (parL_perm (pairs_perm hm)) (.par_assoc _ _ _)))
    have r : ((a ∣ b) ∣ parL rest) ⟶ parL (cs ++ rest) :=
      .cong (.par_comm _ _) (.par _ (contract_sound hc))
        (.trans (.par_comm _ _) (.symm (parL_append cs rest)))
    exact .cong e₁ (nus_red ns r) (.refl _)

/-! ## Runs -/

/-- A run of at most `n` steps, each to the first reduct listed. -/
def run : Nat → Proc → List Proc
  | 0, P => [P]
  | n + 1, P =>
    match reducts P with
    | [] => [P]
    | Q :: _ => P :: run n Q

/-- Each process of a run reduces to the next. -/
inductive Steps : List Proc → Prop where
  | one (P : Proc) : Steps [P]
  | cons {P Q : Proc} {l : List Proc} (h : P ⟶ Q) (s : Steps (Q :: l)) : Steps (P :: Q :: l)

theorem run_head : ∀ (n : Nat) (P : Proc), ∃ l, run n P = P :: l
  | 0, P => ⟨[], rfl⟩
  | n + 1, P => by
    unfold run
    split
    · exact ⟨[], rfl⟩
    · exact ⟨_, rfl⟩

theorem run_steps : ∀ (n : Nat) (P : Proc), Steps (run n P)
  | 0, P => .one P
  | n + 1, P => by
    unfold run
    split
    · exact .one P
    · next Q _ hr =>
      obtain ⟨l, hl⟩ := run_head n Q
      have hq : Q ∈ reducts P := by rw [hr]; exact List.mem_cons_self ..
      have s := run_steps n Q
      rw [hl] at s ⊢
      exact .cons (reducts_sound hq) s

/-- **With subject reduction, every process of a run from a typed process
is typed** at the same judgment.  Conditional on G3, which is OPEN. -/
theorem run_typed (sr : SubjectReduction) {Γ Δ : List Hyp} {P : Proc} {z : Name} {C : Form}
    (t : Nonempty (Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C))) (n : Nat) :
    ∀ Q ∈ run n P, Nonempty (Typ (Γ ⨾ Δ ⊢ Q ∷ z ⦂ C)) := by
  have key : ∀ l : List Proc, Steps l → ∀ R, l.head? = some R →
      Nonempty (Typ (Γ ⨾ Δ ⊢ R ∷ z ⦂ C)) → ∀ Q ∈ l, Nonempty (Typ (Γ ⨾ Δ ⊢ Q ∷ z ⦂ C)) := by
    intro l s
    induction s with
    | one P' =>
      intro R hR tR Q hQ
      simp only [List.head?, Option.some.injEq] at hR
      simp only [List.mem_singleton] at hQ
      subst hR; subst hQ; exact tR
    | cons hred _ ih =>
      intro R hR tR Q hQ
      simp only [List.head?, Option.some.injEq] at hR
      subst hR
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact tR
      · exact ih _ rfl (sr _ _ _ _ _ _ tR hred) Q hQ
  obtain ⟨l, hl⟩ := run_head n P
  exact key _ (run_steps n P) P (by rw [hl]; rfl) t

/-! ## The limit: the function is not complete -/

/-- That every reduct is listed, up to `≡`. -/
def ReductsComplete : Prop := ∀ P Q : Proc, P ⟶ Q → ∃ Q' ∈ reducts P, Q' ≡ₛ Q

/-- **Not complete.** `(νa)x⟨a⟩.0 ∣ x(z).a⟨a⟩.0`, with `x = 0`, `a = 1`,
`z = 2`: the restriction on `a` must be renamed before it can move over
the receiver, in which `a` is free, so the standard form is refused and
nothing is listed; yet the process reduces, by renaming `a` to `3`. -/
def incompleteWitness : Proc := .nu 1 (.out 0 1 .nil) ∣ .inp 0 2 (.out 1 1 .nil)

/-- The function is not complete, at `incompleteWitness`. -/
theorem not_reducts_complete : ¬ ReductsComplete := by
  intro hc
  have hr : incompleteWitness ⟶ .nu 3 (.nil ∣ (Proc.out 1 1 .nil).rename 3 2) := by
    have ea : Alpha (.nu 1 (.out 0 1 .nil)) (.nu 3 (Proc.swap 1 3 (.out 0 1 .nil))) :=
      .nu_rn 1 3 _ (by decide)
    refine .cong (.trans (.par (.alpha ea) (.refl _))
      (.trans (.par_comm _ _) (.trans (.nu_par 3 _ _ (by decide)) (.nu 3 (.par_comm _ _)))))
      (.nu 3 (.comm 0 3 2 _ _ (by decide))) (.refl _)
  obtain ⟨Q', hQ', _⟩ := hc _ _ hr
  have : reducts incompleteWitness = [] := by decide +kernel
  rw [this] at hQ'
  cases hQ'

end PiDILL

#axioms_within_file [propext, Quot.sound]
