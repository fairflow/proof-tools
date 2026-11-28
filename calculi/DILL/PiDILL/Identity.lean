/-
G2′ refuted, G2 (identity) and G1b (extraction): the statements of
`PiDILL/Statements.lean`, proved.  Fresh names are chosen above every
name of the judgment (`bnd`), and every process built has its bound
names above that bound, which T!L's side condition `x ∉ P.bn` needs.
Theory file: it ends with its bound on axioms.
-/
import PiDILL.Basic

namespace PiDILL

open DILL Proc

/-! ## G2′ -/

/-- **G2′ is false**: no typing of `·; x:1 ⊢ P :: y:1` has `x` free in
`P` (by `fn_typed`: a free name is `y`, unrestricted, or linear of a type
other than `1`).  The instance: `x = 0`, `y = 1`. -/
theorem not_identityExactAtOne : ¬ IdentityExactAtOne := by
  intro h
  obtain ⟨P, ⟨t⟩, hx, _⟩ := h 0 1 (by decide)
  rcases fn_typed t 0 hx with e | e | ⟨A, hA, hA1⟩
  · simp at e
  · simp at e
  · simp only [List.mem_singleton, Prod.mk.injEq] at hA
    exact hA1 hA.2

/-! ## Fresh names -/

/-- `omega` on names: `Name` unfolded to `Nat` first. -/
local macro "nomega" : tactic => `(tactic|
  ((try simp only [Name] at *) <;> (repeat' apply And.intro) <;> omega))

/-- The largest of a list of names (`0` for none). -/
def maxN : List Name → Name
  | [] => 0
  | n :: ns => max n (maxN ns)

theorem le_maxN {n : Name} : {L : List Name} → n ∈ L → n ≤ maxN L
  | [], h => nomatch h
  | m :: L, h => by
    simp only [maxN]
    rcases List.mem_cons.mp h with e | h
    · subst e; exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxN h) (Nat.le_max_right _ _)

/-- A bound on the names of `Γ`, `x` and `y`. -/
def bnd (Γ : List Hyp) (x y : Name) : Name := maxN (Γ.map (·.1) ++ [x, y])

theorem le_bnd_mem {Γ : List Hyp} {x y n : Name} (h : n ∈ Γ.map (·.1)) : n ≤ bnd Γ x y :=
  le_maxN (List.mem_append_left _ h)

theorem le_bnd_x (Γ : List Hyp) (x y : Name) : x ≤ bnd Γ x y :=
  le_maxN (List.mem_append_right _ (List.mem_cons_self ..))

theorem le_bnd_y (Γ : List Hyp) (x y : Name) : y ≤ bnd Γ x y :=
  le_maxN (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem le_bnd_cons (Γ : List Hyp) (u x y : Name) (A : Form) : u ≤ bnd ((u, A) :: Γ) x y :=
  le_maxN (List.mem_append_left _ (List.mem_cons_self ..))

theorem not_mem_of_bnd {Γ : List Hyp} (x y : Name) {n : Name} (h : bnd Γ x y < n) :
    n ∉ Γ.map (·.1) := fun hm => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (le_bnd_mem hm))

theorem names_eq (Γ Δ : List Hyp) (P : Proc) (z : Name) (C : Form) :
    (PJ.mk Γ Δ P z C).names = Γ.map (·.1) ++ (Δ.map (·.1) ++ [z]) := List.append_assoc ..

/-- What the hypothesis of G2 says of the names. -/
theorem nd3 {Γ : List Hyp} {x y : Name} {A : Form} {P : Proc}
    (hn : (PJ.mk Γ [(x, A)] P y A).names.Nodup) :
    (Γ.map (·.1)).Nodup ∧ x ∉ Γ.map (·.1) ∧ y ∉ Γ.map (·.1) ∧ x ≠ y := by
  rw [names_eq, List.nodup_append] at hn
  obtain ⟨hG, hS, hd⟩ := hn
  refine ⟨hG, fun hx => hd x hx x (by simp) rfl, fun hy => hd y hy y (by simp) rfl, ?_⟩
  simpa using hS

theorem nd_app {G S : List Name} (hG : G.Nodup) (hS : S.Nodup) (hd : ∀ n ∈ S, n ∉ G) :
    (G ++ S).Nodup :=
  List.nodup_append.mpr ⟨hG, hS, fun _ ha b hb e => hd b hb (e ▸ ha)⟩

theorem not_mem_app {G S : List Name} {n : Name} (hG : n ∉ G) (hS : n ∉ S) : n ∉ G ++ S := by
  simp only [List.mem_append, not_or]; exact ⟨hG, hS⟩

theorem sess_l {A B : Form} (h : (isSession A && isSession B) = true) : isSession A = true :=
  ((Bool.and_eq_true _ _).mp h).1

theorem sess_r {A B : Form} (h : (isSession A && isSession B) = true) : isSession B = true :=
  ((Bool.and_eq_true _ _).mp h).2

/-! ## G2 -/

/-- What the identity construction returns: G2's process and typing,
with the bound names of the process above `bnd Γ x y`. -/
abbrev IdRes (Γ : List Hyp) (x y : Name) (A : Form) : Type :=
  (P : Proc) × { t : Typ (Γ ⨾ [(x, A)] ⊢ P ∷ y ⦂ A) //
      t.cutFree = true ∧ (∀ n ∈ P.fn, n = x ∨ n = y) ∧ ∀ n ∈ P.bn, bnd Γ x y < n }

/-- **The identity construction**, by recursion on the type (CPT
Prop. 3.1): one case for each of `1, ⊗, ⊸, &, ⊕, !`. -/
def idAux : (A : Form) → (Γ : List Hyp) → (x y : Name) → isSession A = true →
    (PJ.mk Γ [(x, A)] .nil y A).names.Nodup → IdRes Γ x y A
  | .atom _, _, _, _, hs, _ => absurd hs (by simp [isSession])
  | .top, _, _, _, hs, _ => absurd hs (by simp [isSession])
  | .zero, _, _, _, hs, _ => absurd hs (by simp [isSession])
  | .one, Γ, x, y, _, hn =>
    ⟨.nil, .oneL x [] (.refl _) hn (.oneR (by
        obtain ⟨hG, _, hy, _⟩ := nd3 hn
        rw [names_eq]; exact nd_app hG (by simp) (by simpa using hy))),
      rfl, by simp [fn], by simp [bn]⟩
  | .tensor A B, Γ, x, y, hs, hn =>
    match idAux A Γ (bnd Γ x y + 1) (bnd Γ x y + 2) (sess_l hs) (by
        obtain ⟨hG, _, _, _⟩ := nd3 hn
        rw [names_eq]
        exact nd_app hG (by simp)
          (by simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                List.forall_mem_cons]
              exact ⟨not_mem_of_bnd x y (by nomega), not_mem_of_bnd x y (by nomega), by simp⟩)),
      idAux B Γ x y (sess_r hs) hn with
    | ⟨P₁, t₁, c₁, f₁, b₁⟩, ⟨P₂, t₂, c₂, f₂, b₂⟩ =>
      ⟨.inp x (bnd Γ x y + 1) (.nu (bnd Γ x y + 2) (.out y (bnd Γ x y + 2) (P₁ ∣ P₂))),
        .tensorL x (bnd Γ x y + 1) A B [] (.refl _) hn
          (.tensorR [(bnd Γ x y + 1, A)] [(x, B)] (.refl _)
            (by
              obtain ⟨hG, hx, hy, hxy⟩ := nd3 hn
              have := le_bnd_x Γ x y; have := le_bnd_y Γ x y
              rw [names_eq]
              refine nd_app hG (by simp; nomega) ?_
              simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                List.forall_mem_cons]
              exact ⟨not_mem_of_bnd x y (by nomega), hx, hy, by simp⟩)
            (by
              obtain ⟨_, _, hy, _⟩ := nd3 hn
              have := le_bnd_x Γ x y; have := le_bnd_y Γ x y
              rw [names_eq]
              refine not_mem_app (not_mem_of_bnd x y (by nomega)) ?_
              simp; nomega)
            t₁ t₂),
        by simp [Typ.cutFree, c₁, c₂],
        by
          intro n hn'
          simp only [fn, List.mem_cons, List.mem_filter, List.mem_append, bne_iff_ne] at hn'
          rcases hn' with e | ⟨⟨e | e | h | h, h2⟩, h3⟩
          · exact .inl e
          · exact .inr e
          · exact absurd e h2
          · rcases f₁ n h with e | e
            · exact absurd e h3
            · exact absurd e h2
          · exact f₂ n h,
        by
          intro n hn'
          simp only [bn, List.mem_cons, List.mem_append] at hn'
          rcases hn' with e | e | h | h
          · nomega
          · nomega
          · have := b₁ n h
            have := le_bnd_x Γ (bnd Γ x y + 1) (bnd Γ x y + 2)
            nomega
          · exact b₂ n h⟩
  | .lolli A B, Γ, x, y, hs, hn =>
    match idAux A Γ (bnd Γ x y + 1) (bnd Γ x y + 2) (sess_l hs) (by
        obtain ⟨hG, _, _, _⟩ := nd3 hn
        rw [names_eq]
        exact nd_app hG (by simp)
          (by simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                List.forall_mem_cons]
              exact ⟨not_mem_of_bnd x y (by nomega), not_mem_of_bnd x y (by nomega), by simp⟩)),
      idAux B Γ x y (sess_r hs) hn with
    | ⟨P₁, t₁, c₁, f₁, b₁⟩, ⟨P₂, t₂, c₂, f₂, b₂⟩ =>
      ⟨.inp y (bnd Γ x y + 1) (.nu (bnd Γ x y + 2) (.out x (bnd Γ x y + 2) (P₁ ∣ P₂))),
        .lolliR hn
          (.lolliL x (bnd Γ x y + 2) A B [(bnd Γ x y + 1, A)] [] (.swap _ _ _)
            (by
              obtain ⟨hG, hx, hy, hxy⟩ := nd3 hn
              have := le_bnd_x Γ x y; have := le_bnd_y Γ x y
              rw [names_eq]
              refine nd_app hG (by simp; nomega) ?_
              simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                List.forall_mem_cons]
              exact ⟨not_mem_of_bnd x y (by nomega), hx, hy, by simp⟩)
            (by
              obtain ⟨_, _, hy, _⟩ := nd3 hn
              have := le_bnd_x Γ x y; have := le_bnd_y Γ x y
              rw [names_eq]
              refine not_mem_app (not_mem_of_bnd x y (by nomega)) ?_
              simp; nomega)
            t₁ t₂),
        by simp [Typ.cutFree, c₁, c₂],
        by
          intro n hn'
          simp only [fn, List.mem_cons, List.mem_filter, List.mem_append, bne_iff_ne] at hn'
          rcases hn' with e | ⟨⟨e | e | h | h, h2⟩, h3⟩
          · exact .inr e
          · exact .inl e
          · exact absurd e h2
          · rcases f₁ n h with e | e
            · exact absurd e h3
            · exact absurd e h2
          · exact f₂ n h,
        by
          intro n hn'
          simp only [bn, List.mem_cons, List.mem_append] at hn'
          rcases hn' with e | e | h | h
          · nomega
          · nomega
          · have := b₁ n h
            have := le_bnd_x Γ (bnd Γ x y + 1) (bnd Γ x y + 2)
            nomega
          · exact b₂ n h⟩
  | .wth A B, Γ, x, y, hs, hn =>
    match idAux A Γ x y (sess_l hs) hn, idAux B Γ x y (sess_r hs) hn with
    | ⟨P₁, t₁, c₁, f₁, b₁⟩, ⟨P₂, t₂, c₂, f₂, b₂⟩ =>
      ⟨.case y (.inl x P₁) (.inr x P₂),
        .withR hn (.withL₁ x A B [] (.refl _) hn t₁) (.withL₂ x A B [] (.refl _) hn t₂),
        by simp [Typ.cutFree, c₁, c₂],
        by
          intro n hn'
          simp only [fn, List.mem_cons, List.mem_append] at hn'
          rcases hn' with e | (e | h) | (e | h)
          · exact .inr e
          · exact .inl e
          · exact f₁ n h
          · exact .inl e
          · exact f₂ n h,
        by
          intro n hn'
          simp only [bn, List.mem_append] at hn'
          rcases hn' with h | h
          · exact b₁ n h
          · exact b₂ n h⟩
  | .plus A B, Γ, x, y, hs, hn =>
    match idAux A Γ x y (sess_l hs) hn, idAux B Γ x y (sess_r hs) hn with
    | ⟨P₁, t₁, c₁, f₁, b₁⟩, ⟨P₂, t₂, c₂, f₂, b₂⟩ =>
      ⟨.case x (.inl y P₁) (.inr y P₂),
        .plusL x A B [] (.refl _) hn (.plusR₁ hn t₁) (.plusR₂ hn t₂),
        by simp [Typ.cutFree, c₁, c₂],
        by
          intro n hn'
          simp only [fn, List.mem_cons, List.mem_append] at hn'
          rcases hn' with e | (e | h) | (e | h)
          · exact .inl e
          · exact .inr e
          · exact f₁ n h
          · exact .inr e
          · exact f₂ n h,
        by
          intro n hn'
          simp only [bn, List.mem_append] at hn'
          rcases hn' with h | h
          · exact b₁ n h
          · exact b₂ n h⟩
  | .bang A, Γ, x, y, hs, hn =>
    match idAux A ((bnd Γ x y + 1, A) :: Γ) (bnd Γ x y + 2) (bnd Γ x y + 3) hs (by
        obtain ⟨hG, _, _, _⟩ := nd3 hn
        rw [names_eq]
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        refine List.nodup_cons.mpr ⟨?_, ?_⟩
        · refine not_mem_app (not_mem_of_bnd x y (by nomega)) (by simp)
        · exact nd_app hG (by simp)
            (by simp only [List.forall_mem_cons]
                exact ⟨not_mem_of_bnd x y (by nomega), not_mem_of_bnd x y (by nomega), by simp⟩)) with
    | ⟨R, t, c, f, b⟩ =>
      ⟨(Proc.rep y (bnd Γ x y + 3) (.nu (bnd Γ x y + 2)
          (.out (bnd Γ x y + 1) (bnd Γ x y + 2) R))).rename x (bnd Γ x y + 1),
        .bangL x (bnd Γ x y + 1) A [] (.refl _)
          (by
            have := le_bnd_x Γ x y
            have := le_bnd_cons Γ (bnd Γ x y + 1) (bnd Γ x y + 2) (bnd Γ x y + 3) A
            simp only [bn, List.mem_cons, not_or]
            exact ⟨by nomega, by nomega, fun h => by have := b x h; nomega⟩)
          rfl hn
          (.bangR
            (by
              obtain ⟨hG, _, hy, _⟩ := nd3 hn
              have := le_bnd_y Γ x y
              rw [names_eq]
              simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
              refine List.nodup_cons.mpr ⟨?_, ?_⟩
              · refine not_mem_app (not_mem_of_bnd x y (by nomega)) (by simp; nomega)
              · exact nd_app hG (by simp) (by simpa using hy))
            (.copy (bnd Γ x y + 1) (bnd Γ x y + 2) A (List.mem_cons_self ..)
              (by
                obtain ⟨hG, _, _, _⟩ := nd3 hn
                rw [names_eq]
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
                refine List.nodup_cons.mpr ⟨?_, ?_⟩
                · refine not_mem_app (not_mem_of_bnd x y (by nomega)) (by simp)
                · exact nd_app hG (by simp) (by simpa using not_mem_of_bnd x y (by nomega)))
              (by
                rw [names_eq]
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                  List.mem_cons, not_or]
                exact ⟨by nomega, not_mem_app (not_mem_of_bnd x y (by nomega)) (by simp)⟩)
              t)),
        by simp [Typ.cutFree, c],
        by
          intro n hn'
          rcases mem_fn_rename hn' with e | ⟨h, hu⟩
          · exact .inl e
          simp only [fn, List.mem_cons, List.mem_filter, bne_iff_ne] at h
          rcases h with e | ⟨⟨e | e | h, h2⟩, h3⟩
          · exact .inr e
          · exact absurd e hu
          · exact absurd e h2
          · rcases f n h with e | e
            · exact absurd e h2
            · exact absurd e h3,
        by
          intro n hn'
          rw [bn_rename] at hn'
          simp only [bn, List.mem_cons] at hn'
          have := le_bnd_cons Γ (bnd Γ x y + 1) (bnd Γ x y + 2) (bnd Γ x y + 3) A
          rcases hn' with e | e | h
          · nomega
          · nomega
          · have := b n h; nomega⟩

/-- **G2**, identity (CPT Prop. 3.1, at any `Γ`). -/
def identity : Identity := fun Γ x y A hs hn =>
  match idAux A Γ x y hs hn with
  | ⟨P, t, c, f, _⟩ => ⟨P, t, c, f⟩

/-! ## G1b: naming a DILL derivation -/

/-! ### Names for a context of formulas -/

/-- `List.erase` at the instance `DILL.perm_cons_erase` is stated for. -/
def eraseD {α : Type} [DecidableEq α] (l : List α) (a : α) : List α := l.erase a

theorem perm_eraseD {α : Type} [DecidableEq α] {a : α} {l : List α} (h : a ∈ l) :
    l.Perm (a :: eraseD l a) := DILL.perm_cons_erase h

/-- The hypotheses of `L`, rearranged to carry the formulas `M` in order:
each formula takes the first hypothesis left in `L` of that type. -/
def pickL (L : List Hyp) : List Form → List Hyp
  | [] => []
  | A :: M => match L.find? (fun p => p.2 == A) with
    | some p => p :: pickL (eraseD L p) M
    | none => []

theorem pickL_spec : (M : List Form) → (L : List Hyp) → (tys L).Perm M →
    L.Perm (pickL L M) ∧ tys (pickL L M) = M
  | [], L, h => by
    have h0 : tys L = [] := DILL.perm_nil_eq h
    have hL : L = [] := List.map_eq_nil_iff.mp h0
    subst hL; exact ⟨.refl _, rfl⟩
  | A :: M, L, h => by
    unfold pickL
    split
    next p hf =>
      have hp : p ∈ L := List.mem_of_find?_eq_some hf
      have hpA : p.2 = A := by simpa using List.find?_some hf
      have h1 : L.Perm (p :: eraseD L p) := perm_eraseD hp
      have h2 : (tys (eraseD L p)).Perm M := by
        have h3 := (h1.map (·.2)).symm.trans h
        simp only [List.map_cons, hpA] at h3
        exact h3.cons_inv
      obtain ⟨ih1, ih2⟩ := pickL_spec M (eraseD L p) h2
      refine ⟨h1.trans (ih1.cons p), ?_⟩
      show p.2 :: tys (pickL (eraseD L p) M) = A :: M
      rw [hpA, ih2]
    next hf =>
      exfalso
      obtain ⟨q, hq, e⟩ := List.mem_map.mp (h.symm.subset (List.mem_cons_self ..))
      have := List.find?_eq_none.mp hf q hq
      simp [e] at this

/-- A name for the principal formula `X` and names for the rest `Δ`. -/
def pick1 (Ξ : List Hyp) (X : Form) (Δ : List Form) (h : (tys Ξ).Perm (X :: Δ)) :
    { r : Name × List Hyp // Ξ.Perm ((r.1, X) :: r.2) ∧ tys r.2 = Δ } :=
  match hL : pickL Ξ (X :: Δ) with
  | p :: rest => ⟨(p.1, rest), by
      obtain ⟨h1, h2⟩ := pickL_spec _ _ h
      rw [hL] at h1 h2
      simp only [tys, List.map_cons, List.cons.injEq] at h2
      obtain ⟨e, h2⟩ := h2
      refine ⟨?_, h2⟩
      rw [← e]; exact h1⟩
  | [] => absurd (pickL_spec _ _ h).2 (by rw [hL]; simp)

/-- A named context split as its formulas are. -/
def splitAt (rest : List Hyp) (Δ Δ' : List Form) (h : tys rest = Δ ++ Δ') :
    { r : List Hyp × List Hyp // rest = r.1 ++ r.2 ∧ tys r.1 = Δ ∧ tys r.2 = Δ' } :=
  ⟨(rest.take Δ.length, rest.drop Δ.length), (List.take_append_drop _ _).symm, by
      have h' : rest.map (·.2) = Δ ++ Δ' := h
      show (rest.take Δ.length).map (·.2) = Δ
      rw [List.map_take, h', List.take_left], by
      have h' : rest.map (·.2) = Δ ++ Δ' := h
      show (rest.drop Δ.length).map (·.2) = Δ'
      rw [List.map_drop, h', List.drop_left]⟩

/-- Names for the two parts `Δ`, `Δ′` of a split. -/
def pick2 (Ξ : List Hyp) (Δ Δ' : List Form) (h : (tys Ξ).Perm (Δ ++ Δ')) :
    { r : List Hyp × List Hyp // Ξ.Perm (r.1 ++ r.2) ∧ tys r.1 = Δ ∧ tys r.2 = Δ' } :=
  match splitAt (pickL Ξ (Δ ++ Δ')) Δ Δ' (pickL_spec _ _ h).2 with
  | ⟨r, hr⟩ => ⟨r, hr.1 ▸ (pickL_spec _ _ h).1, hr.2.1, hr.2.2⟩

/-- An unrestricted name of a type that `Γ` has. -/
def findU (Γ : List Hyp) (A : Form) (h : A ∈ tys Γ) : { u : Name // (u, A) ∈ Γ } :=
  match hf : Γ.find? (fun p => p.2 == A) with
  | some p => ⟨p.1, by
      have hp := List.mem_of_find?_eq_some hf
      have e : p.2 = A := by simpa using List.find?_some hf
      rw [← e]; exact hp⟩
  | none => absurd h (by
      intro hA
      obtain ⟨q, hq, e⟩ := List.mem_map.mp hA
      have := List.find?_eq_none.mp hf q hq
      simp [e] at this)

theorem permT {Ξn : List Hyp} {Ξ L : List Form} (hΞ : tys Ξn = Ξ) (h : Ξ.Perm L) :
    (tys Ξn).Perm L := hΞ ▸ h

/-! ### Distinct names under a bound -/

/-- The names of a judgment `Γ; Δ ⊢ − :: z`. -/
def nm (Γ Δ : List Hyp) (z : Name) : List Name := Γ.map (·.1) ++ Δ.map (·.1) ++ [z]

/-- The names of `Γ; Δ ⊢ − :: z` are distinct and at most `K`. -/
def Ok (K : Name) (Γ Δ : List Hyp) (z : Name) : Prop :=
  (nm Γ Δ z).Nodup ∧ ∀ n ∈ nm Γ Δ z, n ≤ K

theorem Ok.perm {K z : Name} {Γ Δ Δ' : List Hyp} (h : Δ.Perm Δ') (o : Ok K Γ Δ z) :
    Ok K Γ Δ' z :=
  have hp : (nm Γ Δ z).Perm (nm Γ Δ' z) := ((h.map _).append_left _).append_right _
  ⟨hp.nodup_iff.mp o.1, fun n hn => o.2 n (hp.symm.subset hn)⟩

theorem Ok.sub {K z : Name} {Γ Δ Δ' : List Hyp} (h : (Δ'.map (·.1)).Sublist (Δ.map (·.1)))
    (o : Ok K Γ Δ z) : Ok K Γ Δ' z :=
  have hs : (nm Γ Δ' z).Sublist (nm Γ Δ z) :=
    ((List.Sublist.refl _).append h).append (List.Sublist.refl _)
  ⟨o.1.sublist hs, fun n hn => o.2 n (hs.subset hn)⟩

theorem Ok.cons {K z : Name} {Γ Δ : List Hyp} {p : Hyp} (o : Ok K Γ (p :: Δ) z) :
    Ok K Γ Δ z := o.sub (List.sublist_cons_self _ _)

theorem Ok.appL {K z : Name} {Γ Δ Δ' : List Hyp} (o : Ok K Γ (Δ ++ Δ') z) : Ok K Γ Δ z :=
  o.sub (by rw [List.map_append]; exact List.sublist_append_left _ _)

theorem Ok.appR {K z : Name} {Γ Δ Δ' : List Hyp} (o : Ok K Γ (Δ ++ Δ') z) : Ok K Γ Δ' z :=
  o.sub (by rw [List.map_append]; exact List.sublist_append_right _ _)

theorem Ok.consAppR {K z : Name} {Γ Δ Δ' : List Hyp} {p : Hyp} (o : Ok K Γ (p :: (Δ ++ Δ')) z) :
    Ok K Γ (p :: Δ') z :=
  o.sub (by
    simp only [List.map_cons, List.map_append]
    exact (List.sublist_append_right _ _).cons_cons _)

theorem Ok.nil {K z : Name} {Γ Δ : List Hyp} (o : Ok K Γ Δ z) : Ok K Γ [] z :=
  o.sub (List.nil_sublist _)

theorem Ok.retype {K z x : Name} {Γ Δ : List Hyp} {X Y : Form} (o : Ok K Γ ((x, X) :: Δ) z) :
    Ok K Γ ((x, Y) :: Δ) z := o

theorem Ok.fresh {K z w : Name} {Γ Δ : List Hyp} (o : Ok K Γ Δ z) (hw : K < w) :
    w ∉ nm Γ Δ z := fun hm => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hw (o.2 w hm))

theorem Ok.lin {K z a : Name} {Γ Δ : List Hyp} {A : Form} (o : Ok K Γ Δ z) (ha : K < a) :
    Ok a Γ ((a, A) :: Δ) z := by
  have hp : (nm Γ ((a, A) :: Δ) z).Perm (a :: nm Γ Δ z) := by
    unfold nm; exact List.perm_middle.append_right [z]
  refine ⟨hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨o.fresh ha, o.1⟩), fun n hn => ?_⟩
  rcases List.mem_cons.mp (hp.subset hn) with e | h
  · exact Nat.le_of_eq e
  · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (o.2 n h) ha)

theorem Ok.unr {K z u : Name} {Γ Δ : List Hyp} {A : Form} (o : Ok K Γ Δ z) (hu : K < u) :
    Ok u ((u, A) :: Γ) Δ z := by
  change (u :: nm Γ Δ z).Nodup ∧ ∀ n ∈ u :: nm Γ Δ z, n ≤ u
  refine ⟨List.nodup_cons.mpr ⟨o.fresh hu, o.1⟩, fun n hn => ?_⟩
  rcases List.mem_cons.mp hn with e | h
  · exact Nat.le_of_eq e
  · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (o.2 n h) hu)

theorem Ok.chan {K z w : Name} {Γ Δ : List Hyp} (o : Ok K Γ Δ z) (hw : K < w) :
    Ok w Γ Δ w := by
  have h1 : (Γ.map (·.1) ++ Δ.map (·.1)).Nodup := o.1.sublist (List.sublist_append_left _ _)
  have h2 : ∀ n ∈ Γ.map (·.1) ++ Δ.map (·.1), n ≤ K :=
    fun n hn => o.2 n (List.mem_append_left _ hn)
  refine ⟨List.nodup_append.mpr ⟨h1, by simp, fun a ha b hb e => ?_⟩, fun n hn => ?_⟩
  · simp only [List.mem_singleton] at hb
    subst hb; subst e
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hw (h2 _ ha))
  · simp only [nm, List.mem_append, List.mem_singleton] at hn
    rcases hn with h | e
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (h2 n (List.mem_append.mpr h)) hw)
    · exact Nat.le_of_eq e

theorem Ok.le_lin {K z x : Name} {Γ Δ : List Hyp} {X : Form} (o : Ok K Γ Δ z)
    (h : (x, X) ∈ Δ) : x ≤ K :=
  o.2 x (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) h)))

theorem andL {a b : Bool} (h : (a && b) = true) : a = true := ((Bool.and_eq_true _ _).mp h).1
theorem andR {a b : Bool} (h : (a && b) = true) : b = true := ((Bool.and_eq_true _ _).mp h).2

/-! ### The construction -/

/-- What extraction returns: a process, a typing of it that erases to
the given derivation, and the bound names of the process above `K`. -/
abbrev ExtRes (Γ Δ : List Hyp) (z K : Name) {s : Seq} (d : Fam true s) : Type :=
  (P : Proc) × { t : Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ s.goal) // HEq t.erase d ∧ ∀ n ∈ P.bn, K < n }

/-- **Extraction** (CPT Fig. 3), by recursion on the DILL derivation, at
any naming of its contexts whose names are distinct and at most `K`;
fresh names are `K + 1`, `K + 2`. -/
def extAux : {s : Seq} → (d : Fam true s) → d.inPi = true → (Γ Δ : List Hyp) →
    (z K : Name) → tys Γ = s.unr → tys Δ = s.lin → Ok K Γ Δ z → ExtRes Γ Δ z K d
  | _, .init .., hd, _, _, _, _, _, _, _ => absurd hd (by simp [Fam.inPi])
  | _, .topR, hd, _, _, _, _, _, _, _ => absurd hd (by simp [Fam.inPi])
  | _, .zeroL .., hd, _, _, _, _, _, _, _ => absurd hd (by simp [Fam.inPi])
  | _, @Fam.copy _ Γf Ξ C A hA d', hd, Γn, Ξn, z, K, hΓ, hΞ, ok =>
    match findU Γn A (hΓ ▸ hA) with
    | ⟨u, hu⟩ =>
      match extAux d' hd Γn ((K + 1, A) :: Ξn) z (K + 1) hΓ (congrArg (A :: ·) hΞ)
          (ok.lin (Nat.lt_succ_self K)) with
      | ⟨P, t, hq⟩ =>
        have he := hq.1
        have hb := hq.2
        ⟨.nu (K + 1) (.out u (K + 1) P),
          .copy u (K + 1) A hu ok.1 (ok.fresh (Nat.lt_succ_self K)) t,
          by
            obtain rfl : tys Γn = Γf := hΓ
            obtain rfl : tys Ξn = Ξ := hΞ
            cases eq_of_heq he
            exact HEq.rfl,
          by
            intro n hn
            simp only [bn, List.mem_cons] at hn
            rcases hn with e | h
            · nomega
            · have := hb n h; nomega⟩
  | _, @Fam.tensorL _ Γf Ξ C A B Δ h d', hd, Γn, Ξn, z, K, hΓ, hΞ, ok =>
    match pick1 Ξn (A ⊗ B) Δ (permT hΞ h) with
    | ⟨(x, Δn), hp⟩ =>
      have h' := hp.1
      have hΔ := hp.2
      match extAux d' hd Γn ((K + 1, A) :: (x, B) :: Δn) z (K + 1) hΓ
          (congrArg (A :: B :: ·) hΔ) ((ok.perm h').retype.lin (Nat.lt_succ_self K)) with
      | ⟨P, t, hq⟩ =>
        have he := hq.1
        have hb := hq.2
        ⟨.inp x (K + 1) P, .tensorL x (K + 1) A B Δn h' ok.1 t,
          by
            obtain rfl : tys Γn = Γf := hΓ
            obtain rfl : tys Ξn = Ξ := hΞ
            obtain rfl : tys Δn = Δ := hΔ
            cases eq_of_heq he
            exact HEq.rfl,
          by
            intro n hn
            simp only [bn, List.mem_cons] at hn
            rcases hn with e | h
            · nomega
            · have := hb n h; nomega⟩
  | _, @Fam.tensorR _ Γf Ξ A B Δ Δ' h d₁ d₂, hd, Γn, Ξn, z, K, hΓ, hΞ, ok =>
    match pick2 Ξn Δ Δ' (permT hΞ h) with
    | ⟨(Δn, Δn'), hp⟩ =>
      have h' := hp.1
      have hΔ := hp.2.1
      have hΔ' := hp.2.2
      match extAux d₁ (andL hd) Γn Δn (K + 1) (K + 1) hΓ hΔ
          ((ok.perm h').appL.chan (Nat.lt_succ_self K)),
        extAux d₂ (andR hd) Γn Δn' z K hΓ hΔ' (ok.perm h').appR with
      | ⟨P, t₁, hq₁⟩, ⟨Q, t₂, hq₂⟩ =>
        have he₁ := hq₁.1
        have hb₁ := hq₁.2
        have he₂ := hq₂.1
        have hb₂ := hq₂.2
        ⟨.nu (K + 1) (.out z (K + 1) (P ∣ Q)),
          .tensorR Δn Δn' h' ok.1 (ok.fresh (Nat.lt_succ_self K)) t₁ t₂,
          by
            obtain rfl : tys Γn = Γf := hΓ
            obtain rfl : tys Ξn = Ξ := hΞ
            obtain rfl : tys Δn = Δ := hΔ
            obtain rfl : tys Δn' = Δ' := hΔ'
            cases eq_of_heq he₁
            cases eq_of_heq he₂
            exact HEq.rfl,
          by
            intro n hn
            simp only [bn, List.mem_cons, List.mem_append] at hn
            rcases hn with e | h | h
            · nomega
            · have := hb₁ n h; nomega
            · exact hb₂ n h⟩
  | _, @Fam.oneL _ Γf Ξ C Δ h d', hd, Γn, Ξn, z, K, hΓ, hΞ, ok =>
    match pick1 Ξn 𝟏 Δ (permT hΞ h) with
    | ⟨(x, Δn), hp⟩ =>
      have h' := hp.1
      have hΔ := hp.2
      match extAux d' hd Γn Δn z K hΓ hΔ (ok.perm h').cons with
      | ⟨P, t, hq⟩ =>
        have he := hq.1
        have hb := hq.2
        ⟨P, .oneL x Δn h' ok.1 t,
          by
            obtain rfl : tys Γn = Γf := hΓ
            obtain rfl : tys Ξn = Ξ := hΞ
            obtain rfl : tys Δn = Δ := hΔ
            cases eq_of_heq he
            exact HEq.rfl,
          hb⟩
  | _, @Fam.oneR _ Γf Ξ h, _, Γn, [], z, K, hΓ, hΞ, ok =>
    ⟨.nil, .oneR ok.1,
      by
        obtain rfl : tys Γn = Γf := hΓ
        obtain rfl : ([] : List Form) = Ξ := hΞ
        exact HEq.rfl,
      by simp [bn]⟩
  | _, @Fam.oneR _ Γf Ξ h, _, Γn, p :: Ξn, z, K, hΓ, hΞ, ok =>
    absurd h (by
      obtain rfl : tys (p :: Ξn) = Ξ := hΞ
      intro h; have := h.length_eq; simp at this)
  | _, @Fam.lolliL _ Γf Ξ C A B Δ Δ' h d₁ d₂, hd, Γn, Ξn, z, K, hΓ, hΞ, ok =>
    match pick1 Ξn (A ⊸ B) (Δ ++ Δ') (permT hΞ h) with
    | ⟨(x, rest), hp⟩ =>
      have h' := hp.1
      have hr := hp.2
      match splitAt rest Δ Δ' hr with
      | ⟨(Δn, Δn'), hp⟩ =>
        have hs := hp.1
        have hΔ := hp.2.1
        have hΔ' := hp.2.2
        have h'' : Ξn.Perm ((x, A ⊸ B) :: (Δn ++ Δn')) := hs ▸ h'
        match extAux d₁ (andL hd) Γn Δn (K + 1) (K + 1) hΓ hΔ
            ((ok.perm h'').cons.appL.chan (Nat.lt_succ_self K)),
          extAux d₂ (andR hd) Γn ((x, B) :: Δn') z K hΓ (congrArg (B :: ·) hΔ')
            (ok.perm h'').consAppR.retype with
        | ⟨P, t₁, hq₁⟩, ⟨Q, t₂, hq₂⟩ =>
          have he₁ := hq₁.1
          have hb₁ := hq₁.2
          have he₂ := hq₂.1
          have hb₂ := hq₂.2
          ⟨.nu (K + 1) (.out x (K + 1) (P ∣ Q)),
            .lolliL x (K + 1) A B Δn Δn' h'' ok.1 (ok.fresh (Nat.lt_succ_self K)) t₁ t₂,
            by
              obtain rfl : tys Γn = Γf := hΓ
              obtain rfl : tys Ξn = Ξ := hΞ
              obtain rfl : tys Δn = Δ := hΔ
              obtain rfl : tys Δn' = Δ' := hΔ'
              cases eq_of_heq he₁
              cases eq_of_heq he₂
              exact HEq.rfl,
            by
              intro n hn
              simp only [bn, List.mem_cons, List.mem_append] at hn
              rcases hn with e | h | h
              · nomega
              · have := hb₁ n h; nomega
              · exact hb₂ n h⟩
  | _, @Fam.lolliR _ Γf Ξ A B d', hd, Γn, Ξn, z, K, hΓ, hΞ, ok =>
    match extAux d' hd Γn ((K + 1, A) :: Ξn) z (K + 1) hΓ (congrArg (A :: ·) hΞ)
        (ok.lin (Nat.lt_succ_self K)) with
    | ⟨P, t, hq⟩ =>
      have he := hq.1
      have hb := hq.2
      ⟨.inp z (K + 1) P, .lolliR ok.1 t,
        by
          obtain rfl : tys Γn = Γf := hΓ
          obtain rfl : tys Ξn = Ξ := hΞ
          cases eq_of_heq he
          exact HEq.rfl,
        by
          intro n hn
          simp only [bn, List.mem_cons] at hn
          rcases hn with e | h
          · nomega
          · have := hb n h; nomega⟩
  | _, @Fam.withL₁ _ Γf Ξ C A B Δ h d', hd, Γn, Ξn, z, K, hΓ, hΞ, ok =>
    match pick1 Ξn (A & B) Δ (permT hΞ h) with
    | ⟨(x, Δn), hp⟩ =>
      have h' := hp.1
      have hΔ := hp.2
      match extAux d' hd Γn ((x, A) :: Δn) z K hΓ (congrArg (A :: ·) hΔ)
          (ok.perm h').retype with
      | ⟨P, t, hq⟩ =>
        have he := hq.1
        have hb := hq.2
        ⟨.inl x P, .withL₁ x A B Δn h' ok.1 t,
          by
            obtain rfl : tys Γn = Γf := hΓ
            obtain rfl : tys Ξn = Ξ := hΞ
            obtain rfl : tys Δn = Δ := hΔ
            cases eq_of_heq he
            exact HEq.rfl,
          hb⟩
  | _, @Fam.withL₂ _ Γf Ξ C A B Δ h d', hd, Γn, Ξn, z, K, hΓ, hΞ, ok =>
    match pick1 Ξn (A & B) Δ (permT hΞ h) with
    | ⟨(x, Δn), hp⟩ =>
      have h' := hp.1
      have hΔ := hp.2
      match extAux d' hd Γn ((x, B) :: Δn) z K hΓ (congrArg (B :: ·) hΔ)
          (ok.perm h').retype with
      | ⟨P, t, hq⟩ =>
        have he := hq.1
        have hb := hq.2
        ⟨.inr x P, .withL₂ x A B Δn h' ok.1 t,
          by
            obtain rfl : tys Γn = Γf := hΓ
            obtain rfl : tys Ξn = Ξ := hΞ
            obtain rfl : tys Δn = Δ := hΔ
            cases eq_of_heq he
            exact HEq.rfl,
          hb⟩
  | _, @Fam.withR _ Γf Ξ A B d₁ d₂, hd, Γn, Ξn, z, K, hΓ, hΞ, ok =>
    match extAux d₁ (andL hd) Γn Ξn z K hΓ hΞ ok, extAux d₂ (andR hd) Γn Ξn z K hΓ hΞ ok with
    | ⟨P, t₁, hq₁⟩, ⟨Q, t₂, hq₂⟩ =>
      have he₁ := hq₁.1
      have hb₁ := hq₁.2
      have he₂ := hq₂.1
      have hb₂ := hq₂.2
      ⟨.case z P Q, .withR ok.1 t₁ t₂,
        by
          obtain rfl : tys Γn = Γf := hΓ
          obtain rfl : tys Ξn = Ξ := hΞ
          cases eq_of_heq he₁
          cases eq_of_heq he₂
          exact HEq.rfl,
        by
          intro n hn
          simp only [bn, List.mem_append] at hn
          rcases hn with h | h
          · exact hb₁ n h
          · exact hb₂ n h⟩
  | _, @Fam.plusL _ Γf Ξ C A B Δ h d₁ d₂, hd, Γn, Ξn, z, K, hΓ, hΞ, ok =>
    match pick1 Ξn (A ⊕ B) Δ (permT hΞ h) with
    | ⟨(x, Δn), hp⟩ =>
      have h' := hp.1
      have hΔ := hp.2
      match extAux d₁ (andL hd) Γn ((x, A) :: Δn) z K hΓ (congrArg (A :: ·) hΔ)
          (ok.perm h').retype,
        extAux d₂ (andR hd) Γn ((x, B) :: Δn) z K hΓ (congrArg (B :: ·) hΔ)
          (ok.perm h').retype with
      | ⟨P, t₁, hq₁⟩, ⟨Q, t₂, hq₂⟩ =>
        have he₁ := hq₁.1
        have hb₁ := hq₁.2
        have he₂ := hq₂.1
        have hb₂ := hq₂.2
        ⟨.case x P Q, .plusL x A B Δn h' ok.1 t₁ t₂,
          by
            obtain rfl : tys Γn = Γf := hΓ
            obtain rfl : tys Ξn = Ξ := hΞ
            obtain rfl : tys Δn = Δ := hΔ
            cases eq_of_heq he₁
            cases eq_of_heq he₂
            exact HEq.rfl,
          by
            intro n hn
            simp only [bn, List.mem_append] at hn
            rcases hn with h | h
            · exact hb₁ n h
            · exact hb₂ n h⟩
  | _, @Fam.plusR₁ _ Γf Ξ A B d', hd, Γn, Ξn, z, K, hΓ, hΞ, ok =>
    match extAux d' hd Γn Ξn z K hΓ hΞ ok with
    | ⟨P, t, hq⟩ =>
      have he := hq.1
      have hb := hq.2
      ⟨.inl z P, .plusR₁ ok.1 t,
        by
          obtain rfl : tys Γn = Γf := hΓ
          obtain rfl : tys Ξn = Ξ := hΞ
          cases eq_of_heq he
          exact HEq.rfl,
        hb⟩
  | _, @Fam.plusR₂ _ Γf Ξ A B d', hd, Γn, Ξn, z, K, hΓ, hΞ, ok =>
    match extAux d' hd Γn Ξn z K hΓ hΞ ok with
    | ⟨P, t, hq⟩ =>
      have he := hq.1
      have hb := hq.2
      ⟨.inr z P, .plusR₂ ok.1 t,
        by
          obtain rfl : tys Γn = Γf := hΓ
          obtain rfl : tys Ξn = Ξ := hΞ
          cases eq_of_heq he
          exact HEq.rfl,
        hb⟩
  | _, @Fam.bangL _ Γf Ξ C A Δ h d', hd, Γn, Ξn, z, K, hΓ, hΞ, ok =>
    match pick1 Ξn (!A) Δ (permT hΞ h) with
    | ⟨(x, Δn), hp⟩ =>
      have h' := hp.1
      have hΔ := hp.2
      match extAux d' hd ((K + 1, A) :: Γn) Δn z (K + 1) (congrArg (A :: ·) hΓ) hΔ
          ((ok.perm h').cons.unr (Nat.lt_succ_self K)) with
      | ⟨P, t, hq⟩ =>
        have he := hq.1
        have hb := hq.2
        ⟨P.rename x (K + 1),
          .bangL x (K + 1) A Δn h'
            (by
              have := ok.le_lin (h'.symm.subset (List.mem_cons_self ..))
              exact fun hm => by have := hb x hm; nomega)
            rfl ok.1 t,
          by
            obtain rfl : tys Γn = Γf := hΓ
            obtain rfl : tys Ξn = Ξ := hΞ
            obtain rfl : tys Δn = Δ := hΔ
            cases eq_of_heq he
            exact HEq.rfl,
          by
            intro n hn
            rw [bn_rename] at hn
            have := hb n hn; nomega⟩
  | _, @Fam.bangR _ Γf Ξ A h d', hd, Γn, [], z, K, hΓ, hΞ, ok =>
    match extAux d' hd Γn [] (K + 1) (K + 1) hΓ rfl (ok.chan (Nat.lt_succ_self K)) with
    | ⟨Q, t, hq⟩ =>
      have he := hq.1
      have hb := hq.2
      ⟨.rep z (K + 1) Q, .bangR ok.1 t,
        by
          obtain rfl : tys Γn = Γf := hΓ
          obtain rfl : ([] : List Form) = Ξ := hΞ
          cases eq_of_heq he
          exact HEq.rfl,
        by
          intro n hn
          simp only [bn, List.mem_cons] at hn
          rcases hn with e | h
          · nomega
          · have := hb n h; nomega⟩
  | _, @Fam.bangR _ Γf Ξ A h d', _, Γn, p :: Ξn, z, K, hΓ, hΞ, ok =>
    absurd h (by
      obtain rfl : tys (p :: Ξn) = Ξ := hΞ
      intro h; have := h.length_eq; simp at this)
  | _, @Fam.cut _ Γf Ξ C hc A Δ Δ' h d₁ d₂, hd, Γn, Ξn, z, K, hΓ, hΞ, ok =>
    match pick2 Ξn Δ Δ' (permT hΞ h) with
    | ⟨(Δn, Δn'), hp⟩ =>
      have h' := hp.1
      have hΔ := hp.2.1
      have hΔ' := hp.2.2
      match extAux d₁ (andL hd) Γn Δn (K + 1) (K + 1) hΓ hΔ
          ((ok.perm h').appL.chan (Nat.lt_succ_self K)),
        extAux d₂ (andR hd) Γn ((K + 1, A) :: Δn') z (K + 1) hΓ (congrArg (A :: ·) hΔ')
          ((ok.perm h').appR.lin (Nat.lt_succ_self K)) with
      | ⟨P, t₁, hq₁⟩, ⟨Q, t₂, hq₂⟩ =>
        have he₁ := hq₁.1
        have hb₁ := hq₁.2
        have he₂ := hq₂.1
        have hb₂ := hq₂.2
        ⟨.nu (K + 1) (P ∣ Q),
          .cut (K + 1) A Δn Δn' h' ok.1 (ok.fresh (Nat.lt_succ_self K)) t₁ t₂,
          by
            obtain rfl : tys Γn = Γf := hΓ
            obtain rfl : tys Ξn = Ξ := hΞ
            obtain rfl : tys Δn = Δ := hΔ
            obtain rfl : tys Δn' = Δ' := hΔ'
            cases eq_of_heq he₁
            cases eq_of_heq he₂
            exact HEq.rfl,
          by
            intro n hn
            simp only [bn, List.mem_cons, List.mem_append] at hn
            rcases hn with e | h | h
            · nomega
            · have := hb₁ n h; nomega
            · have := hb₂ n h; nomega⟩
  | _, @Fam.cutU _ Γf Ξ C hc A d₁ d₂, hd, Γn, Ξn, z, K, hΓ, hΞ, ok =>
    match extAux d₁ (andL hd) Γn [] (K + 2) (K + 2) hΓ rfl
        (ok.nil.chan (Nat.lt_succ_of_lt (Nat.lt_succ_self K))),
      extAux d₂ (andR hd) ((K + 1, A) :: Γn) Ξn z (K + 1) (congrArg (A :: ·) hΓ) hΞ
        (ok.unr (Nat.lt_succ_self K)) with
    | ⟨P, t₁, hq₁⟩, ⟨Q, t₂, hq₂⟩ =>
      have he₁ := hq₁.1
      have hb₁ := hq₁.2
      have he₂ := hq₂.1
      have hb₂ := hq₂.2
      ⟨.nu (K + 1) (.rep (K + 1) (K + 2) P ∣ Q),
        .cutU (K + 1) (K + 2) A ok.1 (ok.fresh (Nat.lt_succ_self K)) t₁ t₂,
        by
          obtain rfl : tys Γn = Γf := hΓ
          obtain rfl : tys Ξn = Ξ := hΞ
          cases eq_of_heq he₁
          cases eq_of_heq he₂
          exact HEq.rfl,
        by
          intro n hn
          simp only [bn, List.mem_cons, List.mem_append] at hn
          rcases hn with e | (e | h) | h
          · nomega
          · nomega
          · have := hb₁ n h; nomega
          · have := hb₂ n h; nomega⟩

/-- **G1b**, extraction (CPT Fig. 3). -/
def extraction : Extraction := fun Γ Δ z _ hn d hd =>
  match extAux d hd Γ Δ z (maxN (nm Γ Δ z)) rfl rfl ⟨hn, fun _ h => le_maxN h⟩ with
  | ⟨P, t, hq⟩ => ⟨P, t, eq_of_heq hq.1⟩

end PiDILL

#axioms_within_file [propext, Quot.sound]
