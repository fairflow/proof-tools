/-
The type system πDILL: one inductive family, a constructor for each rule
of the figure, and one for the closure under structural congruence.

Source: CPT (Caires, Pfenning, Toninho, MSCS 2016, the authors' copy),
Fig. 2, p. 14, with the prose of pp. 6-13; the types are DILL's formulas,
of which πDILL uses `1, ⊗, ⊸, &, ⊕, !` (no rule mentions an atom, `⊤` or
`0`).  Theory file: it ends with its bound on axioms.

How a rule of the figure reads here (the divergences are in
`campaign/rule-table.md`).

* A judgment `Γ; Δ ⊢ P :: z:C` is `⟨Γ, Δ, P, z, C⟩ : PJ`; `Γ` and `Δ` are
  lists of `(name, type)`.
* The linear zone as in the Lean DILL: a rule that takes a hypothesis out
  of the linear zone of its conclusion concludes a zone `Ξ` that is a
  permutation of the zone the figure writes, with the hypothesis at the
  head; exchange has no constructor.  The unrestricted zone by membership:
  Tcopy asks `u:A ∈ Γ`; T!L and Tcut! put `u:A` at the head.
* Every rule asks that the names of its conclusion (those of `Γ`, of `Δ`,
  and `z`) be distinct: the prose's tacit assumption (p. 6), here a side
  condition of each rule, so of every judgment in a derivation.
* A rule whose process binds a name that is not a name of its conclusion
  (T⊗R, T⊸L, Tcopy: the sent `y`; Tcut, Tcut!: the cut name) asks that
  the name not be among its conclusion's names (U1).
* T!L's `P{x/u}` is `Proc.rename x u P`, with `x` not bound in `P` (U2);
  the conclusion's process is a variable `P'` with `P' = P.rename x u`, so
  that no index of a conclusion is computed (`#slime`, divergence D2).
* `equiv` is the prose's "typing is defined modulo structural congruence"
  (p. 6), which the figure leaves out.
-/
import PiDILL.Proc

namespace PiDILL

open DILL Proc

/-- A hypothesis `x : A`. -/
abbrev Hyp := Name × Form

/-- A judgment `Γ; Δ ⊢ P :: z:C` (CPT p. 6). -/
structure PJ where
  /-- `Γ`, the unrestricted hypotheses. -/
  unr : List Hyp
  /-- `Δ`, the linear hypotheses. -/
  lin : List Hyp
  /-- `P`, the process. -/
  proc : Proc
  /-- `z`, the channel provided. -/
  chan : Name
  /-- `C`, its type. -/
  goal : Form
  deriving DecidableEq, Repr, Lean.ToExpr

/-- `Γ ⨾ Δ ⊢ P ∷ z ⦂ C`, the source's `Γ; Δ ⊢ P :: z:C`. -/
scoped notation:25 Γ:26 " ⨾ " Δ:26 " ⊢ " P:26 " ∷ " z:26 " ⦂ " C:26 => PJ.mk Γ Δ P z C

/-- The names a judgment declares: those of `Γ`, of `Δ`, and `z`. -/
def PJ.names (j : PJ) : List Name := j.unr.map (·.1) ++ j.lin.map (·.1) ++ [j.chan]

/-- **The type system πDILL** (CPT Fig. 2, p. 14), with the closure under
`≡` (p. 6).  Into `Type`: a typing is data. -/
inductive Typ : PJ → Type where
  /-- (T1L) from `Γ; Δ ⊢ P :: T` to `Γ; Δ, x:1 ⊢ P :: T`. -/
  | oneL {Γ Ξ : List Hyp} {P : Proc} {z : Name} {C : Form} (x : Name) (Δ : List Hyp)
      (h : Ξ.Perm ((x, 𝟏) :: Δ)) (w : (PJ.mk Γ Ξ P z C).names.Nodup)
      (d : Typ ⟨Γ, Δ, P, z, C⟩) : Typ ⟨Γ, Ξ, P, z, C⟩
  /-- (T1R) `Γ; · ⊢ 0 :: x:1`. -/
  | oneR {Γ : List Hyp} {x : Name} (w : (PJ.mk Γ [] .nil x 𝟏).names.Nodup) :
      Typ ⟨Γ, [], .nil, x, 𝟏⟩
  /-- (T⊗L) from `Γ; Δ, y:A, x:B ⊢ P :: T` to `Γ; Δ, x:A⊗B ⊢ x(y).P :: T`. -/
  | tensorL {Γ Ξ : List Hyp} {P : Proc} {z : Name} {C : Form} (x y : Name) (A B : Form)
      (Δ : List Hyp) (h : Ξ.Perm ((x, A ⊗ B) :: Δ))
      (w : (PJ.mk Γ Ξ (.inp x y P) z C).names.Nodup)
      (d : Typ ⟨Γ, (y, A) :: (x, B) :: Δ, P, z, C⟩) : Typ ⟨Γ, Ξ, .inp x y P, z, C⟩
  /-- (T⊗R) from `Γ; Δ ⊢ P :: y:A` and `Γ; Δ′ ⊢ Q :: x:B` to
  `Γ; Δ, Δ′ ⊢ (νy)x⟨y⟩.(P ∣ Q) :: x:A⊗B`. -/
  | tensorR {Γ Ξ : List Hyp} {P Q : Proc} {x y : Name} {A B : Form} (Δ Δ' : List Hyp)
      (h : Ξ.Perm (Δ ++ Δ'))
      (w : (PJ.mk Γ Ξ (.nu y (.out x y (P ∣ Q))) x (A ⊗ B)).names.Nodup)
      (fr : y ∉ (PJ.mk Γ Ξ (.nu y (.out x y (P ∣ Q))) x (A ⊗ B)).names)
      (d₁ : Typ ⟨Γ, Δ, P, y, A⟩) (d₂ : Typ ⟨Γ, Δ', Q, x, B⟩) :
      Typ ⟨Γ, Ξ, .nu y (.out x y (P ∣ Q)), x, A ⊗ B⟩
  /-- (T⊸L) from `Γ; Δ ⊢ P :: y:A` and `Γ; Δ′, x:B ⊢ Q :: T` to
  `Γ; Δ, Δ′, x:A⊸B ⊢ (νy)x⟨y⟩.(P ∣ Q) :: T`. -/
  | lolliL {Γ Ξ : List Hyp} {P Q : Proc} {z : Name} {C : Form} (x y : Name) (A B : Form)
      (Δ Δ' : List Hyp) (h : Ξ.Perm ((x, A ⊸ B) :: (Δ ++ Δ')))
      (w : (PJ.mk Γ Ξ (.nu y (.out x y (P ∣ Q))) z C).names.Nodup)
      (fr : y ∉ (PJ.mk Γ Ξ (.nu y (.out x y (P ∣ Q))) z C).names)
      (d₁ : Typ ⟨Γ, Δ, P, y, A⟩) (d₂ : Typ ⟨Γ, (x, B) :: Δ', Q, z, C⟩) :
      Typ ⟨Γ, Ξ, .nu y (.out x y (P ∣ Q)), z, C⟩
  /-- (T⊸R) from `Γ; Δ, y:A ⊢ P :: x:B` to `Γ; Δ ⊢ x(y).P :: x:A⊸B`. -/
  | lolliR {Γ Ξ : List Hyp} {P : Proc} {x y : Name} {A B : Form}
      (w : (PJ.mk Γ Ξ (.inp x y P) x (A ⊸ B)).names.Nodup)
      (d : Typ ⟨Γ, (y, A) :: Ξ, P, x, B⟩) : Typ ⟨Γ, Ξ, .inp x y P, x, A ⊸ B⟩
  /-- (Tcut) from `Γ; Δ ⊢ P :: x:A` and `Γ; Δ′, x:A ⊢ Q :: T` to
  `Γ; Δ, Δ′ ⊢ (νx)(P ∣ Q) :: T`. -/
  | cut {Γ Ξ : List Hyp} {P Q : Proc} {z : Name} {C : Form} (x : Name) (A : Form)
      (Δ Δ' : List Hyp) (h : Ξ.Perm (Δ ++ Δ'))
      (w : (PJ.mk Γ Ξ (.nu x (P ∣ Q)) z C).names.Nodup)
      (fr : x ∉ (PJ.mk Γ Ξ (.nu x (P ∣ Q)) z C).names)
      (d₁ : Typ ⟨Γ, Δ, P, x, A⟩) (d₂ : Typ ⟨Γ, (x, A) :: Δ', Q, z, C⟩) :
      Typ ⟨Γ, Ξ, .nu x (P ∣ Q), z, C⟩
  /-- (Tcut!) from `Γ; · ⊢ P :: y:A` and `Γ, u:A; Δ ⊢ Q :: T` to
  `Γ; Δ ⊢ (νu)(!u(y).P ∣ Q) :: T`. -/
  | cutU {Γ Ξ : List Hyp} {P Q : Proc} {z : Name} {C : Form} (u y : Name) (A : Form)
      (w : (PJ.mk Γ Ξ (.nu u (.rep u y P ∣ Q)) z C).names.Nodup)
      (fr : u ∉ (PJ.mk Γ Ξ (.nu u (.rep u y P ∣ Q)) z C).names)
      (d₁ : Typ ⟨Γ, [], P, y, A⟩) (d₂ : Typ ⟨(u, A) :: Γ, Ξ, Q, z, C⟩) :
      Typ ⟨Γ, Ξ, .nu u (.rep u y P ∣ Q), z, C⟩
  /-- (Tcopy) from `Γ, u:A; Δ, y:A ⊢ P :: T` to
  `Γ, u:A; Δ ⊢ (νy)u⟨y⟩.P :: T`. -/
  | copy {Γ Ξ : List Hyp} {P : Proc} {z : Name} {C : Form} (u y : Name) (A : Form)
      (hΓ : (u, A) ∈ Γ) (w : (PJ.mk Γ Ξ (.nu y (.out u y P)) z C).names.Nodup)
      (fr : y ∉ (PJ.mk Γ Ξ (.nu y (.out u y P)) z C).names)
      (d : Typ ⟨Γ, (y, A) :: Ξ, P, z, C⟩) : Typ ⟨Γ, Ξ, .nu y (.out u y P), z, C⟩
  /-- (T!L) from `Γ, u:A; Δ ⊢ P :: T` to `Γ; Δ, x:!A ⊢ P{x/u} :: T`. -/
  | bangL {Γ Ξ : List Hyp} {P P' : Proc} {z : Name} {C : Form} (x u : Name) (A : Form)
      (Δ : List Hyp) (h : Ξ.Perm ((x, !A) :: Δ)) (hb : x ∉ P.bn) (hr : P' = P.rename x u)
      (w : (PJ.mk Γ Ξ P' z C).names.Nodup)
      (d : Typ ⟨(u, A) :: Γ, Δ, P, z, C⟩) : Typ ⟨Γ, Ξ, P', z, C⟩
  /-- (T!R) from `Γ; · ⊢ Q :: y:A` to `Γ; · ⊢ !x(y).Q :: x:!A`. -/
  | bangR {Γ : List Hyp} {Q : Proc} {x y : Name} {A : Form}
      (w : (PJ.mk Γ [] (.rep x y Q) x (!A)).names.Nodup)
      (d : Typ ⟨Γ, [], Q, y, A⟩) : Typ ⟨Γ, [], .rep x y Q, x, !A⟩
  /-- (T⊕L) from `Γ; Δ, x:A ⊢ P :: T` and `Γ; Δ, x:B ⊢ Q :: T` to
  `Γ; Δ, x:A⊕B ⊢ x.case(P, Q) :: T`. -/
  | plusL {Γ Ξ : List Hyp} {P Q : Proc} {z : Name} {C : Form} (x : Name) (A B : Form)
      (Δ : List Hyp) (h : Ξ.Perm ((x, A ⊕ B) :: Δ))
      (w : (PJ.mk Γ Ξ (.case x P Q) z C).names.Nodup)
      (d₁ : Typ ⟨Γ, (x, A) :: Δ, P, z, C⟩) (d₂ : Typ ⟨Γ, (x, B) :: Δ, Q, z, C⟩) :
      Typ ⟨Γ, Ξ, .case x P Q, z, C⟩
  /-- (T&L2) from `Γ; Δ, x:B ⊢ P :: T` to `Γ; Δ, x:A&B ⊢ x.inr; P :: T`. -/
  | withL₂ {Γ Ξ : List Hyp} {P : Proc} {z : Name} {C : Form} (x : Name) (A B : Form)
      (Δ : List Hyp) (h : Ξ.Perm ((x, A & B) :: Δ))
      (w : (PJ.mk Γ Ξ (.inr x P) z C).names.Nodup)
      (d : Typ ⟨Γ, (x, B) :: Δ, P, z, C⟩) : Typ ⟨Γ, Ξ, .inr x P, z, C⟩
  /-- (T&R) from `Γ; Δ ⊢ P :: x:A` and `Γ; Δ ⊢ Q :: x:B` to
  `Γ; Δ ⊢ x.case(P, Q) :: x:A&B`. -/
  | withR {Γ Ξ : List Hyp} {P Q : Proc} {x : Name} {A B : Form}
      (w : (PJ.mk Γ Ξ (.case x P Q) x (A & B)).names.Nodup)
      (d₁ : Typ ⟨Γ, Ξ, P, x, A⟩) (d₂ : Typ ⟨Γ, Ξ, Q, x, B⟩) :
      Typ ⟨Γ, Ξ, .case x P Q, x, A & B⟩
  /-- (T&L1) from `Γ; Δ, x:A ⊢ P :: T` to `Γ; Δ, x:A&B ⊢ x.inl; P :: T`. -/
  | withL₁ {Γ Ξ : List Hyp} {P : Proc} {z : Name} {C : Form} (x : Name) (A B : Form)
      (Δ : List Hyp) (h : Ξ.Perm ((x, A & B) :: Δ))
      (w : (PJ.mk Γ Ξ (.inl x P) z C).names.Nodup)
      (d : Typ ⟨Γ, (x, A) :: Δ, P, z, C⟩) : Typ ⟨Γ, Ξ, .inl x P, z, C⟩
  /-- (T⊕R1) from `Γ; Δ ⊢ P :: x:A` to `Γ; Δ ⊢ x.inl; P :: x:A⊕B`. -/
  | plusR₁ {Γ Ξ : List Hyp} {P : Proc} {x : Name} {A B : Form}
      (w : (PJ.mk Γ Ξ (.inl x P) x (A ⊕ B)).names.Nodup)
      (d : Typ ⟨Γ, Ξ, P, x, A⟩) : Typ ⟨Γ, Ξ, .inl x P, x, A ⊕ B⟩
  /-- (T⊕R2) from `Γ; Δ ⊢ P :: x:B` to `Γ; Δ ⊢ x.inr; P :: x:A⊕B`. -/
  | plusR₂ {Γ Ξ : List Hyp} {P : Proc} {x : Name} {A B : Form}
      (w : (PJ.mk Γ Ξ (.inr x P) x (A ⊕ B)).names.Nodup)
      (d : Typ ⟨Γ, Ξ, P, x, B⟩) : Typ ⟨Γ, Ξ, .inr x P, x, A ⊕ B⟩
  /-- Typing modulo structural congruence (CPT p. 6): from
  `Γ; Δ ⊢ Q :: T` and `Q ≡ P` to `Γ; Δ ⊢ P :: T`. -/
  | equiv {Γ Δ : List Hyp} {P Q : Proc} {z : Name} {C : Form} (e : Q ≡ₛ P)
      (d : Typ ⟨Γ, Δ, Q, z, C⟩) : Typ ⟨Γ, Δ, P, z, C⟩

end PiDILL

#axioms_within_file [propext, Quot.sound]
