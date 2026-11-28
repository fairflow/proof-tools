# πDILL: the statements

Each goal as a named Lean statement (`PiDILL/Statements.lean`), with its
source, its status, and its screening. Read back: not yet (a cold reader
is the next check, `SKILL.md` stage 2, step 3).

Status on 2026-11-28, 16:42 GMT: G1a PROVED; the rest OPEN. S0, G2′, G2 and G1b are with an agent (`brief-2-1.md`).

The definitions the statements use (`PiDILL/Statements.lean`):
`isSession` (no atom, `⊤`, `0`), `Typ.cutFree` (no Tcut, no Tcut!),
`Fam.inPi` (a DILL derivation with no init, ⊤R or 0L), `Proc.isGuard`
(an output, input, choice or case at the top), `nus`, `Live`.

### S0. Free names are declared (ours)

    ∀ j : PJ, Typ j → ∀ n ∈ j.proc.fn, n ∈ j.names

`FnDeclared`. No item of the source: the second transcription found
that T1L and T!R rely on it and the source states it nowhere. OPEN.
Screened: on the source's typings `client`, `system`, `sharedOne` the
free names (`[0, 0, 0]`, `[]`, `[]`) are among the declared ones.

### G1a. Soundness

    ∀ j : PJ, Nonempty (Typ j) → Valid j.seq

`Soundness`. CPT p. 13 (the rules are DILL's, erased); by `Typ.erase`
and DILL's S3. **PROVED**: `PiDILL.soundness` (`PiDILL/Results.lean`),
within `[propext, Quot.sound]`.

### G1b. Extraction

    (Γ Δ : List Hyp) → (z : Name) → (C : Form) → (Γ ⨾ Δ ⊢ 0 ∷ z ⦂ C).names.Nodup →
      (d : Fam true (tys Γ ⨾ tys Δ ⟹ C)) → d.inPi = true →
      (P : Proc) × { t : Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C) // t.erase = d }

`Extraction`. CPT Fig. 3. The process in the judgment of the hypothesis
is a placeholder: only its names are asked to be distinct. OPEN.

### G1c. Completeness for session types

    ∀ Γ Δ z C, (Γ ⨾ Δ ⊢ 0 ∷ z ⦂ C).names.Nodup → (every formula of C, Γ, Δ a session type) →
      Derivable (tys Γ ⨾ tys Δ ⟹ C) → ∃ P, Nonempty (Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C))

`Completeness`. Route: DILL's cut elimination (S8), init at atoms only
(S11; no atoms, so no init), the subformula property (S12; no `⊤`, `0`),
then G1b. OPEN.

### G2. Identity

    (Γ : List Hyp) → (x y : Name) → (A : Form) → isSession A = true →
      (Γ ⨾ [(x, A)] ⊢ 0 ∷ y ⦂ A).names.Nodup →
      (P : Proc) × { t : Typ (Γ ⨾ [(x, A)] ⊢ P ∷ y ⦂ A) // t.cutFree ∧ ∀ n ∈ P.fn, n = x ∨ n = y }

`Identity`. CPT Prop. 3.1, at any `Γ` (the source has `Γ = ·`; G1b's
route needs it at any `Γ`). The source says the process contains
*exactly* the free names `x, y`; this statement says *among*, because:

### G2′. "Exactly", at A = 1: expected REFUTED

    ∀ x y, x ≠ y → ∃ P, Nonempty (Typ ([] ⨾ [(x, 𝟏)] ⊢ P ∷ y ⦂ 𝟏)) ∧ x ∈ P.fn ∧ y ∈ P.fn

`IdentityExactAtOne`. Screened by hand: the only rules that consume
`x:1` and provide `y:1` are T1L and T1R, which put neither name into the
process, and `≡` keeps the free names; so every such `P` has no free
name. To be proved false (by S0's kind of induction). Not yet proved.

### G3. Subject reduction

    ∀ Γ Δ P Q z C, Nonempty (Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C)) → P ⟶ Q → Nonempty (Typ (Γ ⨾ Δ ⊢ Q ∷ z ⦂ C))

`SubjectReduction`. CPT Thm 4.4. `Nonempty`: a typing is data and a
reduction is a proposition, so the typing of `Q` is asserted to exist.
OPEN.

### G4. Progress

    ∀ P x, Nonempty (Typ ([] ⨾ [] ⊢ P ∷ x ⦂ 𝟏)) → Live P → ∃ Q, P ⟶ Q

`Progress`. CP10 Thm 5.8; CPT Thm 4.5, whose "terminated, or a
composition of replicated servers" is read as "not live" (CPT Lemma
A.11). OPEN. Screened: `Live` of the closed system of p. 9 needs the
sent name's restriction pulled out first, `(νs)(νtea)(SrvBody ∣ s⟨tea⟩.…)`;
the witness is `[s, tea]`, not `[s]`, which a first try got wrong.

### Not yet stated

G5 (Thm 4.1) and G6 (Thm 4.3): they need the conversions of CPT
Figs 4–6 as a relation on DILL derivations, a further transcription.
Normalisation (standing entry 4): its source is to be read first.
