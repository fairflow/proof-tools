/-
# `Play/PiDILL.lean`: πDILL, session types for the π-calculus, a move at a time

A file for a person who wants to try the type system: the exercises of
the tutorial page `PiDILL/tutorial.md`, graded.  Prepared 2026-11-28 by
an agent of the campaign; every exercise is run in the tests, with the
moves offered at its first step pinned and a solution built
(`PiDILL/TutorialTest.lean`, section 21; those of p. 9 to p. 13 also in
`PiDILL/MoveTest.lean`, section 10).  It is in no library: no `lake build`
builds it and nothing imports it.  Build the instance first
(`lake build PiDILL.Tactic` in `calculi/DILL/`), then open this file in
the editor and type.

`pimove` is `apply_move` of proof-tools, fixed to πDILL (declared in
`PiDILL/Tactic.lean`).  A goal is an attempt `Att S true j`, shown as
`Att S   Γ; Δ ⊢ P :: z:C`: a typing judgment of Caires, Pfenning and
Toninho, *Linear logic propositions as session types* (MSCS 2016, Fig. 2,
p. 14): the process `P` provides the session `C` on the channel `z`,
using the linear sessions `Δ` (each exactly once) and the shared ones `Γ`
(as often as it likes).  An empty zone is `·`.  The names of a judgment
are distinct.

**Names.**  A name is a number; it is shown, and the lines offered write
it, as a letter: `a` is 0, `b` is 1, …, `z` is 25 (then `n26`, …).  The
letters are declared in `PiDILL.Letters`, opened below.

**How to type a judgment.**  `(Γ ⨾ Δ ⊢ P ∷ z ⦂ C)`, with a list of pairs
`(x, A)` for each zone: `([] ⨾ [(a, 𝟏 ⊗ 𝟏)] ⊢ .inp a d .nil ∷ j ⦂ 𝟏)` is
`·; a:1 ⊗ 1 ⊢ a(d).0 :: j:1`.  `⨾` is U+2A3E, `∷` U+2237, `⦂` U+2982
(copy them from here).  The processes: `.nil` (`0`), `.par P Q`
(`P ∣ Q`), `.nu y P` (`(νy)P`), `.out x y P` (`x⟨y⟩.P`), `.inp x y P`
(`x(y).P`), `.rep x y P` (`!x(y).P`), `.inl x P`, `.inr x P`,
`.case x P Q`.  `P ∣ Q` may be typed with `∣` (U+2223), but core Lean's
"divides" is the same sign: write `.par` where two of them meet.  The
types are DILL's: `𝟏`, `A ⊗ B`, `A ⊸ B`, `A & B`, `A ⊕ B`, `!A`; write
`(!A)` where an operator follows, and as a move's argument.

**How to type a line.**

    pimove                 the moves that apply at goal 0; none is made
    pimove te              those whose names begin with `te`
    pimove tensorL         `tensorL` with its arguments left out: made if
                           only one move of that form applies, else each
                           is offered
    pimove lolliL a _ _ [] `_` or `?_` for any argument
    pimove … at 1          the same at goal 1
    pimove where           the attempt so far, drawn, with goal 0 marked
                           `>`; no move is made

Click an offered line to write it in place of yours.  A line that offers
makes no move.  A line that nothing completes is an error, and so is a
query where no move applies.  Put a comment on a line of its own, never
after a move.

**The rules.**  The process says which rule to use: its first constructor,
and whether its subject is the channel provided or a hypothesis.  The
names a process binds are read off it.  The conclusion is on the left,
what the move leaves on the right.

    oneL x            Γ; Δ, x:1 ⊢ P :: T                       Γ; Δ ⊢ P :: T
    oneR              Γ; · ⊢ 0 :: z:1                          no premise
    tensorL x A B     Γ; Δ, x:A⊗B ⊢ x(y).P :: T                Γ; y:A, x:B, Δ ⊢ P :: T
    tensorR A B [Δ]   Γ; Δ, Δ′ ⊢ (νy)z⟨y⟩.(P ∣ Q) :: z:A⊗B    Γ; Δ ⊢ P :: y:A   and   Γ; Δ′ ⊢ Q :: z:B
    lolliL x A B [Δ]  Γ; Δ, Δ′, x:A⊸B ⊢ (νy)x⟨y⟩.(P ∣ Q) :: T Γ; Δ ⊢ P :: y:A   and   Γ; x:B, Δ′ ⊢ Q :: T
    lolliR A B        Γ; Δ ⊢ z(y).P :: z:A⊸B                   Γ; y:A, Δ ⊢ P :: z:B
    cut A [Δ]         Γ; Δ, Δ′ ⊢ (νx)(P ∣ Q) :: T              Γ; Δ ⊢ P :: x:A   and   Γ; x:A, Δ′ ⊢ Q :: T
    cutU A            Γ; Δ ⊢ (νu)(!u(y).P ∣ Q) :: T            Γ; · ⊢ P :: y:A   and   Γ, u:A; Δ ⊢ Q :: T
    copy A            Γ, u:A; Δ ⊢ (νy)u⟨y⟩.P :: T              Γ, u:A; y:A, Δ ⊢ P :: T
    bangL x u A       Γ; Δ, x:!A ⊢ P{x/u} :: T                 Γ, u:A; Δ ⊢ P :: T   (u = x keeps P)
    bangR A           Γ; · ⊢ !z(y).Q :: z:!A                   Γ; · ⊢ Q :: y:A
    plusL x A B       Γ; Δ, x:A⊕B ⊢ x.case(P, Q) :: T          Γ; x:A, Δ ⊢ P :: T   and   Γ; x:B, Δ ⊢ Q :: T
    withL₁ x A B      Γ; Δ, x:A&B ⊢ x.inl; P :: T              Γ; x:A, Δ ⊢ P :: T
    withL₂ x A B      Γ; Δ, x:A&B ⊢ x.inr; P :: T              Γ; x:B, Δ ⊢ P :: T
    withR A B         Γ; Δ ⊢ z.case(P, Q) :: z:A&B             Γ; Δ ⊢ P :: z:A   and   Γ; Δ ⊢ Q :: z:B
    plusR₁ A B        Γ; Δ ⊢ z.inl; P :: z:A⊕B                 Γ; Δ ⊢ P :: z:A
    plusR₂ A B        Γ; Δ ⊢ z.inr; P :: z:A⊕B                 Γ; Δ ⊢ P :: z:B
    equiv Q c         Γ; Δ ⊢ P :: T                            Γ; Δ ⊢ Q :: T,   c a certificate of Q ≡ P

A sent name `y` and a cut name `x` must be fresh: not a name of the
conclusion.  `tensorR`, `lolliL` and `cut` divide the linear zone: you
name `Δ`, what goes to the first premise, and the rest goes to the second;
a query offers the divisions the free names of `P` and `Q` allow.  No cut
is offered: you choose its type.

**Structural congruence.**  The source writes `(νy)x⟨y⟩.Q` where the rules
build `(νy)x⟨y⟩.(0 ∣ Q)`: the two are the same process up to `≡`
(`P ∣ 0 ≡ P`, `P ∣ Q ≡ Q ∣ P`).  The move `equiv Q c` types `P` by a
typing of `Q`, with `c` a certificate of `Q ≡ P` that the kernel checks
(its constructors are the clauses of `≡`, `SCc` in `PiDILL/Cong.lean`).
A query offers three: `0 ∣` put under an output, the two sides of a cut
exchanged, and a restriction moved over a process that does not have its
name.  Others you write; exercise 4 needs two, defined below.

`all_goals leave_open` at the end of an exercise leaves what is not yet
typed open, without an error.  When a typing is done, delete that line
and change `Att S true` to `Der S`: a derivation, which `famOfDer` carries
to a typing of the source's system (`Typ`, `PiDILL/Typing.lean`).

**The grades.**

| grade | what it asks |
|---|---|
| ★ | a move or two; reading a rule |
| ★★ | a typing of a few lines, perhaps one `≡` |
| ★★★ | a typing that wants an idea |
| ★★★★ | a proof in Lean, from the theorems |

The exercises of grade ★★★★ are statements with `sorry`: the file then
elaborates with a warning for each, and none is an error.  Delete the
`sorry` and write the proof.

Solutions: `PiDILL/TutorialTest.lean`, section 21.  They are not in this
file on purpose.
-/
import PiDILL.Tactic
import PiDILL.Source
import PiDILL.SCTactic
import PiDILL.TypedRun
import PiDILL.Progress

open ProofTools ProofTools.Explore DILL PiDILL PiDILL.Letters

open PiDILL.SCP

/-! ## The source's processes (CPT pp. 9-13), with `N = I = 1`

`Source.lean` has those of p. 9.  The names are those of the source:
`s = a`, `tea = b`, `cc = c`, `r = d`, `pn = e`, `cn = f`, `rc = g`,
`c = h`, `pr = i`, `− = j` (the anonymous channel), `cof = k`. -/

/-- `ServerProto ≜ N ⊸ I ⊸ (N ⊗ 1)` (p. 9). -/
abbrev ServerProto : Form := Source.ServerProto

/-- `BClntBody_s ≜ (νtea)s⟨tea⟩.(νcc)s⟨cc⟩.s(r).0` (p. 9). -/
abbrev BClntBody : Proc := Source.BClntBody

/-- `SrvBody_s ≜ s(pn).s(cn).(νrc)s⟨rc⟩.0` (p. 9). -/
abbrev SrvBody : Proc := Source.SrvBody

/-- `ServerProto2 ≜ (N ⊸ I ⊸ (N ⊗ 1)) & (N ⊸ (I ⊗ 1))` (p. 11). -/
def ServerProto2 : Form := (𝟏 ⊸ (𝟏 ⊸ (𝟏 ⊗ 𝟏))) & (𝟏 ⊸ (𝟏 ⊗ 𝟏))

/-- `BClntBody2_s ≜ s.inl; (νtea)s⟨tea⟩.(νcc)s⟨cc⟩.s(r).0` (p. 11). -/
def BClntBody2 : Proc := .inl a BClntBody

/-- `SrvBody2_s ≜ s.case(s(pn).s(cn).(νrc)s⟨rc⟩.0, s(pn).(νpr)s⟨pr⟩.0)`
(p. 11). -/
def SrvBody2 : Proc := .case a SrvBody (.inp a e (.nu i (.out a i .nil)))

/-- `QClntBody_s ≜ s.inr; (νcof)s⟨cof⟩.s(pr).0` (p. 12). -/
def QClntBody : Proc := .inr a (.nu k (.out a k (.inp a i .nil)))

/-- `QSimple ≜ (νs)(SrvBody2_s ∣ QClntBody_s)` (p. 12). -/
def QSimple : Proc := .nu a (.par SrvBody2 QClntBody)

/-- `Server ≜ !c(s).SrvBody2_s` (p. 13). -/
def Server : Proc := .rep h a SrvBody2

/-- `BClient ≜ (νs)c⟨s⟩.BClntBody2_s` (p. 13). -/
def BClient : Proc := .nu a (.out h a BClntBody2)

/-- `QClient ≜ (νs)c⟨s⟩.QClntBody_s` (p. 13). -/
def QClient : Proc := .nu a (.out h a QClntBody)

/-- `SharSys ≜ (νc)(Server ∣ BClient ∣ QClient)` (p. 13), `∣` to the left. -/
def SharSys : Proc := .nu h (.par (.par Server BClient) QClient)


/-! # Part A (★): one rule at a time -/

/-! ## A1. `·; a:1 ⊢ 0 :: j:1`

`0` provides `j:1` (T1R) only with an empty linear zone; the hypothesis
`a:1` is used up by T1L, which leaves the process as it is. -/

example : Att S true ([] ⨾ [(a, 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

/-! ## A2. Receiving: `·; · ⊢ a(b).0 :: a:1 ⊸ 1`

The process receives `b` on the channel it provides (T⊸R): the received
name becomes a linear hypothesis. -/

example : Att S true ([] ⨾ [] ⊢ .inp a b .nil ∷ a ⦂ 𝟏 ⊸ 𝟏) := by
  pimove
  all_goals leave_open

/-! ## A3. Sending: `·; · ⊢ (νb)a⟨b⟩.(0 ∣ 0) :: a:1 ⊗ 1`

T⊗R: a fresh `b` is sent on `a`; the first `0` provides `b:1`, the second
the rest of the session on `a`. -/

example : Att S true ([] ⨾ [] ⊢ .nu b (.out a b (.nil ∣ .nil)) ∷ a ⦂ 𝟏 ⊗ 𝟏) := by
  pimove
  all_goals leave_open

/-! ## A4. Not typable: `·; a:1 ⊗ 1 ⊢ 0 :: j:1`

`0` uses no session, and a linear session must be used.  No move applies
to the judgment as it stands, so a query there is an error and the file
has none: type `pimove` yourself on a line before `all_goals`; the
message will be "pimove: no move applies at goal 0".  Then type
`pimove tensorL a 𝟏 𝟏`: "the move does not apply to goal 0: T⊗L: the
process is not an input x(y).P on the move's name x". -/

example : Att S true ([] ⨾ [(a, 𝟏 ⊗ 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏) := by
  all_goals leave_open

/-! # Part B (★★): short typings -/

/-! ## B1. Offering a choice: `·; · ⊢ a.case(0, a(b).0) :: a:1 & (1 ⊸ 1)`

T&R: the provider offers two branches, one for each component of `&`. -/

example : Att S true ([] ⨾ [] ⊢ .case a .nil (.inp a b .nil) ∷ a ⦂ 𝟏 & (𝟏 ⊸ 𝟏)) := by
  pimove
  all_goals leave_open

/-! ## B2. Making a choice: `·; a:1 & (1 ⊸ 1) ⊢ a.inr; (νb)a⟨b⟩.0 :: j:1`

The user of B1's session picks the second branch (T&L2), then sends a
name.  T⊸L wants `(νb)a⟨b⟩.(P ∣ Q)`: the query offers the `≡` that
puts `0 ∣` in. -/

example : Att S true ([] ⨾ [(a, 𝟏 & (𝟏 ⊸ 𝟏))] ⊢ .inr a (.nu b (.out a b .nil)) ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

/-! ## B3. One client, one server (CPT p. 9)

The client first: its process is the source's, so the first move is the
`≡` that puts `0 ∣` under the first output (the sent name `tea` has type
`1`, and `0` provides it).  Then T⊸L, and again at the second output.  The
server is T⊸R twice, T1L twice, and T⊗R after one `≡`.  The system is a
cut on `s:ServerProto`: type `pimove cut ServerProto []`, then the two
premises are the server and the client.  (The page walks through all
three, sections 13, 14 and 17.) -/

example : Att S true ([] ⨾ [(a, ServerProto)] ⊢ BClntBody ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

example : Att S true ([] ⨾ [] ⊢ SrvBody ∷ a ⦂ ServerProto) := by
  pimove
  all_goals leave_open

example : Att S true ([] ⨾ [] ⊢ .nu a (.par SrvBody BClntBody) ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

/-! ## B4. With a choice: `ServerProto2` (CPT p. 11)

The server offers two operations (T&R); the client picks the first (T&L1),
and is then the client of B3. -/

example : Att S true ([] ⨾ [] ⊢ SrvBody2 ∷ a ⦂ ServerProto2) := by
  pimove
  all_goals leave_open

example : Att S true ([] ⨾ [(a, ServerProto2)] ⊢ BClntBody2 ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

example : Att S true ([] ⨾ [] ⊢ .nu a (.par SrvBody2 BClntBody2) ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

/-! ## B5. The other operation: `QClntBody`, `QSimple` (CPT p. 12) -/

example : Att S true ([] ⨾ [(a, ServerProto2)] ⊢ QClntBody ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

example : Att S true ([] ⨾ [] ⊢ QSimple ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

/-! ## B6. Two sessions at once (CPT p. 9)

`x:A⊸1, y:A⊗1 ⊢ y(w).(νk)x⟨k⟩.0 :: −:1`, at `A = 1` (at another `A` the
sent `k` needs an identity process: divergence W5).  T⊗L, then `≡` and
T⊸L: which of `w:1`, `y:1` go to the premise that provides `k`?  Any
division works; T1L uses up what each premise is given. -/

example : Att S true ([] ⨾ [(x, 𝟏 ⊸ 𝟏), (y, 𝟏 ⊗ 𝟏)] ⊢ .inp y w (.nu k (.out x k .nil)) ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

/-! # Part C (★★★): typings that want an idea -/

/-! ## C1. A shared server (CPT p. 13)

The server is replicated (T!R); each client copies its session from the
shared `c:ServerProto2` (Tcopy).  The whole system is not typed "by T!L
and Tcut" alone, as the source says: no rule types `BClient ∣ QClient`
(divergence W4 of `campaign/rule-table.md`).  A route: `≡` to
`(νc)(Server ∣ (BClient ∣ QClient))` (certificate `assocCert`), a cut on
`c:!ServerProto2`, T!L at `c`, then `≡` to `(νl)(BClient ∣ QClient)` with
a fresh `l` (certificate `nuFreshPar l BClient QClient`), and a cut on
`l:1`: `BClient` provides `l`, and `QClient` uses it by T1L. -/

/-- `(νn)Q ≡ Q` where `n` is not free in `Q`, by S0, Sν0 and Sν∣: the
certificate of `Q ≡ (νn)Q`, turned round. -/
def nuFresh (n : Name) (Q : Proc) : SCc :=
  .symm (.trans (.trans (.trans (.symm (.par_nil Q)) (.par (.refl Q) (.symm (.nu_nil n))))
    (.nu_par n Q .nil)) (.nu n (.par_nil Q)))

/-- `(νn)(P ∣ Q) ≡ P ∣ Q` where `n` is free in neither. -/
def nuFreshPar (n : Name) (P Q : Proc) : SCc :=
  .trans (.symm (.nu_par n P Q)) (.par (.refl P) (nuFresh n Q))

/-- `(νc)(Server ∣ (BClient ∣ QClient)) ≡ (νc)((Server ∣ BClient) ∣ QClient)`. -/
def assocCert : SCc := .nu h (.par_assoc Server BClient QClient)

example : Att S true ([] ⨾ [] ⊢ Server ∷ h ⦂ (!ServerProto2)) := by
  pimove
  all_goals leave_open

example : Att S true ([(h, ServerProto2)] ⨾ [] ⊢ BClient ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

example : Att S true ([(h, ServerProto2)] ⨾ [] ⊢ QClient ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

-- The query offers only the exchange of the two sides of `(νc)(…)`, which
-- does not help: start with
-- `pimove equiv (.nu h (.par Server (.par BClient QClient))) assocCert`.
example : Att S true ([] ⨾ [] ⊢ SharSys ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

/-! ## C2. A forwarder: `·; x:1 ⊗ 1 ⊢ x(w).(νv)y⟨v⟩.(0 ∣ 0) :: y:1 ⊗ 1`

It receives on `x` and sends on `y`: the session `1 ⊗ 1` passed on, the
identity process of G2 at that type.  After T⊗L the linear zone has `w:1`
and `x:1`; T⊗R divides it: which goes where? -/

example : Att S true ([] ⨾ [(x, 𝟏 ⊗ 𝟏)] ⊢ .inp x w (.nu v (.out y v (.nil ∣ .nil))) ∷ y ⦂ 𝟏 ⊗ 𝟏) := by
  pimove
  all_goals leave_open

/-! ## C3. Deciding `≡`

Which of these pairs are structurally congruent?  Predict first, then ask
the decider (`#eval scongB P Q`, the first line below), then prove the
congruent ones with the tactic `scong` (or `decide +kernel`) and the
others false with `decide +kernel`.

1. `(νb)(νc)(a⟨b⟩.0 ∣ c⟨d⟩.0)` and `(νc)c⟨d⟩.0 ∣ (νb)a⟨b⟩.0`;
2. `(νb)a⟨b⟩.0` and `(νc)a⟨c⟩.0`;
3. `a(b).b⟨b⟩.0` and `a(b).a⟨b⟩.0`. -/

#eval scongB (.nu b (.nu c (.out a b .nil ∣ .out c d .nil))) (.nu c (.out c d .nil) ∣ .nu b (.out a b .nil))

/-! # Part D (★★★★): proofs in Lean, from the theorems -/

/-! ## D1. A run of `QSimple` stays typed

Subject reduction (G3), through `typedRun`: from a typing of `QSimple`
(B5), every process of its run is typed.  First move:
`exact typedRun ⟨_⟩ 10`, with the typing of B5 (`famOfDer` of it) in the
hole. -/

example : ∀ Q ∈ run 10 QSimple, Nonempty (Typ ([] ⨾ [] ⊢ Q ∷ j ⦂ 𝟏)) := by
  sorry

/-! ## D2. The system of p. 11 is not stuck

Progress (G4): a closed system typed at `j:1` that is live (has a guard
at the top, up to `≡` and restrictions) reduces.  First move:
`refine progress _ j ⟨_⟩ ⟨[a], SrvBody2, BClntBody2, ?_, ?_⟩`, with the
typing of B4 in the hole. -/

example : ∃ Q, Proc.nu a (.par SrvBody2 BClntBody2) ⟶ Q := by
  sorry

/-! ## To look at a typing that is built

Name one and walk it.  With `#walk`, a click on an offered motion writes
it.  In a block whose goal is `Walk d`, each line is a motion (`down i`,
`up`, `left`, `right`, `top`, `goal k`) and the goal shows the view
there. -/

def d1 : Der S ([] ⨾ [(a, 𝟏 ⊗ 𝟏)] ⊢ .inp a d .nil ∷ j ⦂ 𝟏) := by
  pimove tensorL a 𝟏 𝟏
  pimove oneL d
  pimove oneL a
  pimove oneR

#walk d1
#walk d1 down 0

example : Walk d1 := by
  down 0
