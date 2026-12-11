/-
The examples of the explainer `docs/explainer/audit.md`, compiled.

Every snippet the explainer shows is here, and every output it quotes is
pinned by `#guard_msgs`.  Code for the reader: it proves nothing new.
-/
import GLS.Completeness
import ProofTools.Audit

namespace GLS.ExplainerAudit

open ProofTools GLS

/-! ## 1. The rules as figures -/

/--
info: GLS.Fam — 5 rules
idP
    ─────────────
    Fam (Γ ⇒ Δ)
    for  p : Nat
    if   Form.var p ∈ Γ
         Form.var p ∈ Δ

botL
    ─────────────
    Fam (Γ ⇒ Δ)
    if   ⊥ ∈ Γ

impR
    Fam (A :: Γ ⇒ B :: Δ.erase (A ⟶ B))
    ─────────────────────────────────────
    Fam (Γ ⇒ Δ)
    for  A : Form,  B : Form
    if   A ⟶ B ∈ Δ

impL
    Fam (Γ.erase (A ⟶ B) ⇒ A :: Δ)      Fam (B :: Γ.erase (A ⟶ B) ⇒ Δ)
    ────────────────────────────────────────────────────────────────────
    Fam (Γ ⇒ Δ)
    for  A : Form,  B : Form
    if   A ⟶ B ∈ Γ

glr
    Fam (xbox Γ ++ [□A] ⇒ [A])
    ────────────────────────────
    Fam (Γ ⇒ Δ)
    for  A : Form
    if   □A ∈ Δ
-/
#guard_msgs in
#rules GLS.Fam

/-! ## 2. Computed indices -/

/--
info: GLS.Fam — 1 indices, 5 constructors, 0 carrying green slime

  clean: idP, botL, impR, impL, glr
-/
#guard_msgs in
#slime GLS.Fam

/-! ## 3. A statement and its status -/

/--
info: theorem GLS.completeness : Completeness
  where GLS.Completeness :=
    ∀ (s : Seq), Valid s → Nonempty (Fam s)
PROVED · axioms: Quot.sound, propext
-/
#guard_msgs in
#statement GLS.completeness

/-! ## 4. Where an axiom enters -/

/-- A small fact about a string, proved by a decision procedure. -/
theorem twoChars : "ab".length = 2 := by decide

/--
info: 'GLS.ExplainerAudit.twoChars' reaches 'Classical.choice' by:
  0. twoChars    [«this file»]
  1. String.length    [Init.Data.String.Length]
  2. String.toList    [Init.Data.String.Basic]
  3. String.Internal.toArray    [Init.Data.String.Basic]
  4. String.Internal.toArray._proof_1    [Init.Data.String.Basic]
  5. ByteArray.isSome_utf8Decode?_iff    [Init.Data.String.Basic]
  6. ByteArray.isSome_utf8Decode?go_iff✝    [Init.Data.String.Basic]
  7. ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract    [Init.Data.String.Decode]
  8. ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract._proof_1_7✝    [Init.Data.String.Decode]
  9. Classical.propDecidable    [Init.Classical]
  10. Classical.choice    [Init.Prelude]

Read the modules: where they stop being yours is where the axiom enters from the library.
-/
#guard_msgs in
#choice_path twoChars

/-- Two bounds by `omega`: given as a conjunction, it negates the goal and
pushes the negation through `∧` classically. -/
theorem bothBounds (a : Nat) (h : a < 3) : a ≤ 5 ∧ a ≤ 4 := by omega

/--
error: 'GLS.ExplainerAudit.bothBounds' depends on Classical.choice, which the bound does not allow.
  declared: [propext, Quot.sound]
Locate the entry with:  #axiom_path Classical.choice GLS.ExplainerAudit.bothBounds
-/
#guard_msgs in
#axioms_within bothBounds [propext, Quot.sound]

/-- The same, split first: each bound alone stays within the two axioms. -/
theorem bothBounds' (a : Nat) (h : a < 3) : a ≤ 5 ∧ a ≤ 4 := ⟨by omega, by omega⟩

-- silent: the bound holds
#guard_msgs in
#axioms_within bothBounds' [propext, Quot.sound]

end GLS.ExplainerAudit
