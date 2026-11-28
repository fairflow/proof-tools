/-
The goals of Prove as named statements, before any proof.  Each is
entered in `campaign/statements.md`, displayed, screened and read back
before it is proved.  Theory file: it ends with its bound on axioms.
-/
import PiDILL.Erase
import PiDILL.Cong
import DILL.Semantics
import LeanCertify.Certifier

namespace PiDILL

open DILL Proc

/-! ## What the statements use -/

/-- A session type (CPT §3): a formula built from `1, ⊗, ⊸, &, ⊕, !`
alone, with no atom, `⊤` or `0`. -/
def isSession : Form → Bool
  | .one => true
  | .tensor A B | .lolli A B | .wth A B | .plus A B => isSession A && isSession B
  | .bang A => isSession A
  | .atom _ | .top | .zero => false

/-- A typing with no cut: neither Tcut nor Tcut! occurs in it. -/
def Typ.cutFree : {j : PJ} → Typ j → Bool
  | _, .oneL _ _ _ _ d => d.cutFree
  | _, .oneR _ => true
  | _, .tensorL _ _ _ _ _ _ _ d => d.cutFree
  | _, .tensorR _ _ _ _ _ d₁ d₂ => d₁.cutFree && d₂.cutFree
  | _, .lolliL _ _ _ _ _ _ _ _ _ d₁ d₂ => d₁.cutFree && d₂.cutFree
  | _, .lolliR _ d => d.cutFree
  | _, .cut .. => false
  | _, .cutU .. => false
  | _, .copy _ _ _ _ _ _ d => d.cutFree
  | _, .bangL _ _ _ _ _ _ _ _ d => d.cutFree
  | _, .bangR _ d => d.cutFree
  | _, .plusL _ _ _ _ _ _ d₁ d₂ => d₁.cutFree && d₂.cutFree
  | _, .withL₂ _ _ _ _ _ _ d => d.cutFree
  | _, .withR _ d₁ d₂ => d₁.cutFree && d₂.cutFree
  | _, .withL₁ _ _ _ _ _ _ d => d.cutFree
  | _, .plusR₁ _ d => d.cutFree
  | _, .plusR₂ _ d => d.cutFree
  | _, .equiv _ d => d.cutFree

/-- A DILL derivation in the image of the rules of Fig. 2: no init, no
⊤R, no 0L (πDILL has no rule for them). -/
def _root_.DILL.Fam.inPi {c : Bool} : {j : Seq} → Fam c j → Bool
  | _, .init .. => false
  | _, .topR => false
  | _, .zeroL .. => false
  | _, .copy _ _ d => d.inPi
  | _, .tensorL _ _ _ _ d => d.inPi
  | _, .tensorR _ _ _ d₁ d₂ => d₁.inPi && d₂.inPi
  | _, .oneL _ _ d => d.inPi
  | _, .oneR _ => true
  | _, .lolliL _ _ _ _ _ d₁ d₂ => d₁.inPi && d₂.inPi
  | _, .lolliR d => d.inPi
  | _, .withL₁ _ _ _ _ d => d.inPi
  | _, .withL₂ _ _ _ _ d => d.inPi
  | _, .withR d₁ d₂ => d₁.inPi && d₂.inPi
  | _, .plusL _ _ _ _ d₁ d₂ => d₁.inPi && d₂.inPi
  | _, .plusR₁ d => d.inPi
  | _, .plusR₂ d => d.inPi
  | _, .bangL _ _ _ d => d.inPi
  | _, .bangR _ d => d.inPi
  | _, .cut _ _ _ _ _ d₁ d₂ => d₁.inPi && d₂.inPi
  | _, .cutU _ _ d₁ d₂ => d₁.inPi && d₂.inPi

/-- A non-replicated guarded process `π.Q` (CPT p. 18): an output, an
input, a choice or a case offer at the top. -/
def Proc.isGuard : Proc → Bool
  | .out .. | .inp .. | .inl .. | .inr .. | .case .. => true
  | _ => false

/-- `(νn₁)…(νnₖ)P`. -/
def nus : List Name → Proc → Proc
  | [], P => P
  | n :: ns, P => .nu n (nus ns P)

/-- `live(P)` (CPT p. 18): `P ≡ (νn⃗)(π.Q ∣ R)` with `π.Q` a
non-replicated guarded process. -/
def Live (P : Proc) : Prop :=
  ∃ (ns : List Name) (G R : Proc), G.isGuard = true ∧ P ≡ₛ nus ns (G ∣ R)

/-! ## The statements -/

/-- **S0** (ours; the second transcription's remark): the free names of
a typed process are among the names its judgment declares. -/
def FnDeclared : Prop := ∀ j : PJ, Typ j → ∀ n ∈ j.proc.fn, n ∈ j.names

/-- **G1a**, soundness: what is typable is valid, as a DILL sequent, in
every phase model. -/
def Soundness : Prop := ∀ j : PJ, Nonempty (Typ j) → Valid j.seq

/-- **G1b**, extraction (CPT Fig. 3): a DILL derivation that uses only
the rules of Fig. 2, at a judgment whose names are distinct, is the
erasure of a typing of some process. -/
abbrev Extraction : Type :=
  (Γ Δ : List Hyp) → (z : Name) → (C : Form) →
    (PJ.mk Γ Δ .nil z C).names.Nodup →
    (d : Fam true (tys Γ ⨾ tys Δ ⟹ C)) → d.inPi = true →
    (P : Proc) × { t : Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C) // t.erase = d }

/-- **G1c**, completeness for the session types: a DILL sequent of
session types that is derivable is typable, at any distinct names. -/
def Completeness : Prop :=
  ∀ (Γ Δ : List Hyp) (z : Name) (C : Form),
    (PJ.mk Γ Δ .nil z C).names.Nodup →
    (∀ A ∈ C :: (tys Γ ++ tys Δ), isSession A = true) →
    Derivable (tys Γ ⨾ tys Δ ⟹ C) → ∃ P, Nonempty (Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C))

/-- **G2**, identity (CPT Prop. 3.1, with `Γ` arbitrary): for each session
type `A` and distinct names, a cut-free typing of a process with its
free names among `x, y`. -/
abbrev Identity : Type :=
  (Γ : List Hyp) → (x y : Name) → (A : Form) → isSession A = true →
    (PJ.mk Γ [(x, A)] .nil y A).names.Nodup →
    (P : Proc) × { t : Typ (Γ ⨾ [(x, A)] ⊢ P ∷ y ⦂ A) //
      t.cutFree = true ∧ ∀ n ∈ P.fn, n = x ∨ n = y }

/-- **G2′**, the source's "containing exactly the free names x, y", at
`A = 1`: expected REFUTED (no rule puts `x:1` or `y:1` into a process). -/
def IdentityExactAtOne : Prop :=
  ∀ (x y : Name), x ≠ y → ∃ P, Nonempty (Typ ([] ⨾ [(x, 𝟏)] ⊢ P ∷ y ⦂ 𝟏)) ∧
    x ∈ P.fn ∧ y ∈ P.fn

/-- **G3**, subject reduction (CPT Thm 4.4). -/
def SubjectReduction : Prop :=
  ∀ (Γ Δ : List Hyp) (P Q : Proc) (z : Name) (C : Form),
    Nonempty (Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C)) → P ⟶ Q → Nonempty (Typ (Γ ⨾ Δ ⊢ Q ∷ z ⦂ C))

/-- **G4**, progress (CP10 Thm 5.8; CPT Thm 4.5 with "terminated, or a
composition of replicated servers" read as "not live"). -/
def Progress : Prop :=
  ∀ (P : Proc) (x : Name), Nonempty (Typ ([] ⨾ [] ⊢ P ∷ x ⦂ 𝟏)) → Live P → ∃ Q, P ⟶ Q

/-- **G7**, termination (standing list 4; Pérez, Caires, Pfenning, Toninho,
ESOP 2012, Thm 4.17: "If Γ ; Δ ⊢ P :: T then P ⇓", where `P ⇓` is "there
is no infinite reduction path from P", p. 545): no typed process starts
an infinite sequence of reductions. -/
def Termination : Prop :=
  ∀ j : PJ, Nonempty (Typ j) →
    ¬ ∃ f : Nat → Proc, f 0 = j.proc ∧ ∀ n, f n ⟶ f (n + 1)

/-! ### G8 in the shape of lean-certify (the reviewer's word, 21:00 GMT)

A question is a pair of processes; what a certificate establishes is
that they are structurally congruent.  The certificates for it are `SCc`
terms (`PiDILL/Cong.lean`): a proof of `P ≡ₛ Q` written out as data,
one constructor for each clause of CPT Def. 2.2 and each renaming axiom
of `≡α`, applied at a position; `SCc.check` computes the pair a
certificate proves.  An untrusted producer finds them; only the
checker's soundness is trusted. -/

/-- A question: are the two processes structurally congruent? -/
abbrev SCongSpec : Type := Proc × Proc

/-- What a certificate for a question establishes. -/
def SCongHolds (s : SCongSpec) : Prop := s.1 ≡ₛ s.2

/-- **G8a**, the certifier for `≡`: a Boolean `check : SCongSpec → SCc →
Bool` with `sound : check s c = true → SCongHolds s`. -/
abbrev SCongCertifier : Type := Certify.Certifier SCongSpec SCc SCongHolds

/-- What G8a is measured by besides its type, which a checker that always
answers `false` inhabits: every true question has a certificate it
accepts.  (The certificate format is complete, `SCc.complete`; this is
not the completeness of a producer, which is G8c's `←`.) -/
def SCongCertifierComplete (K : SCongCertifier) : Prop :=
  ∀ s : SCongSpec, SCongHolds s → ∃ c : SCc, K.check s c = true

/-- **G8b**, a certifier against `≡`, over a type `R` of refutation
certificates (invariants of `≡ₛ` on which the two sides differ):
`sound : check s r = true → ¬ SCongHolds s`.  Expected incomplete unless
`R` is the normal form itself: what it does not settle is a flag. -/
abbrev SCongRefuter (R : Type) : Type :=
  Certify.Certifier SCongSpec R (fun s => ¬ SCongHolds s)

/-- **G8c**, structural congruence decided (the reviewer's word, 2026-11-28
20:40): a function on pairs of processes that answers `true` exactly when
they are structurally congruent (CPT Def. 2.2, with `≡α`).  Data: the
function is to run in the kernel (`decide +kernel` on instances). -/
abbrev SCongDecider : Type :=
  { f : Proc → Proc → Bool // ∀ P Q : Proc, f P Q = true ↔ P ≡ₛ Q }

end PiDILL

#axioms_within_file [propext, Quot.sound]
