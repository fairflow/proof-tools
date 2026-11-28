/-
# The Two-Buyer protocol in πDILL: types, processes, statements (G9)

Brief 2-4.  Statements first: this file holds the session types, the
processes and the statements, and no proof; the proofs are in
`PiDILL/TwoBuyerProofs.lean`, the runs pinned in `PiDILL/TwoBuyerTest.lean`,
the `≡` facts found by `pidillcong` in `PiDILL/TwoBuyerFacts.lean`.

## The source

K. Honda, N. Yoshida, M. Carbone, *Multiparty asynchronous session
types*, POPL 2008, §2.3 (p. 275, the processes `Buyer1`, `Buyer2`,
`Seller`) and §3.2 (p. 277, the global type), cited as HYC.  The global
type, HYC p. 277, with `B1, B2, S` the participants:

    1  B1 → S  : ⟨string⟩         the title
    2  S  → B1 : ⟨int⟩            the quote
    3  S  → B2 : ⟨int⟩            the quote
    4  B1 → B2 : ⟨int⟩            the contribution (`quote div 2`)
    5  B2 → S  : {ok : B2 → S : ⟨string⟩.  S → B2 : ⟨date⟩. end,
                  quit : end}

Buyer2 (HYC p. 275) answers `ok` and sends its address if
`quote − contrib ≤ 99`, else `quit`.

The binary rendering follows L. Caires, J. A. Pérez, *Multiparty session
types within a canonical binary theory, and beyond*, FORTE 2016 (HAL
hal-01432929), cited as CP: Def. 7 (p. 8), the **medium** `M⟦G⟧` of a
global type, a process that takes part in every exchange of `G` and talks
to each participant `p` on one channel `c_p`; Example 2 (p. 8), the medium
of their variant of the Two-Buyer protocol; Thm. 4 (p. 9), a well-formed
global type has a medium typed `Γ; c_p₁:⟨⟨G↾p₁⟩⟩, …, c_pₙ:⟨⟨G↾pₙ⟩⟩ ⊢ M⟦G⟧`.

## Divergences from the source's protocol, and the choices made

* **No data.**  πDILL's session types carry channels and choices, not
  values.  The title, each quote, the address and the date are each a
  fresh channel of type `1` (as CPT does for its base types, p. 9:
  `N = I = 1`).  So the seller's quote is no number, and Buyer2's test
  `quote − contrib ≤ 99` cannot be computed.  The contribution is
  modelled by a finite choice, made by Buyer1: `inl`, "my share covers
  half" (HYC's Buyer1, `quote div 2`), or `inr`, "my share covers less".
  Buyer2 answers `ok` to `inl` and `quit` to `inr`: the outcome of the
  test is carried by the choice, so that the decision is a branch of the
  protocol, and Buyer1's choice is the parameter `half` of the system.
* **No recursion**: the protocol has none.
* **No asynchrony.**  HYC's calculus is asynchronous, with queues; πDILL
  is synchronous.  The exchanges 3 and 4 have different senders and are
  unordered in HYC (p. 277); the medium makes them in the order of the
  global type.
* **A tree of sessions: the mediator.**  πDILL composes processes only by
  a cut on one channel, so the sessions between the parties form a tree.
  The three pairwise sessions of HYC (Seller–Buyer1, Seller–Buyer2,
  Buyer1–Buyer2) are a cycle; that system, written out below as
  `cyclicSystem`, is the statement `TwoBuyerCyclicUntypable`, OPEN.
  Of the two tree-shaped renderings the brief names, the one taken is
  CP's **medium**: a fourth process `Medium` holds one session with each
  party (a star, so a tree) and passes each message on.  Why: (1) it is
  the published binary rendering, with a theorem behind it (CP Thm. 4);
  (2) every exchange of the global type keeps its sender, its receiver and
  its place in the order, and each party's type is the binary form of its
  local type (CP Def. 9: a send is `⊕`/`⊗`, a receipt `&`/`⊸`); (3) the
  other rendering, Buyer1 **delegating** its session with Seller to
  Buyer2, needs a free output of a name already held, which πDILL does
  not have (every output is the bound output `(νy)x⟨y⟩` of T⊗R and T⊸L),
  nor CPT's forwarder `[x↔y]`: Buyer1 would have to provide the delegated
  channel by an η-expanded copy-cat process and so stay in the
  conversation as a relay, a medium in all but name.  What the medium
  changes: no party talks to another directly; each message makes two
  communications (sender to medium, medium to receiver); and the medium,
  not Buyer2, passes Buyer2's decision on to Seller.  CP's medium also
  forwards each value with `[u↔v]`; at type `1` the forwarder is `0`,
  here the first premise of T⊸L.
* CP's variant has single labels on each exchange (`send`, `rep`,
  `shr`); a choice of one branch is no connective of πDILL, so they are
  left out; the two choices of the protocol (the share, and `ok`/`quit`)
  are kept.  CP's variant ends after `ok`; HYC's, kept here, goes on with
  the address and the date.

Theory file: it ends with its bound on axioms.
-/
import PiDILL.Run

namespace PiDILL.TwoBuyer

open DILL Proc

/-! ## Names

The three channels of the medium, the channel the system provides, and
one name for each hop of each message: `t` the title, `q` the quote to
Buyer1, `r` the quote to Buyer2, `a` the address, `d` the date; `…1` is
the hop from the sender to the medium, `…2` from the medium to the
receiver.  The medium's input binds the name its sender sends, so that a
run renames nothing. -/

/-- Buyer1's session with the medium. -/
abbrev b1 : Name := 0
/-- Buyer2's session with the medium. -/
abbrev b2 : Name := 1
/-- Seller's session with the medium. -/
abbrev sl : Name := 2
/-- The channel the whole system provides, at type `1`. -/
abbrev z : Name := 3
abbrev t1 : Name := 4
abbrev t2 : Name := 5
abbrev q1 : Name := 6
abbrev q2 : Name := 7
abbrev r1 : Name := 8
abbrev r2 : Name := 9
abbrev a1 : Name := 10
abbrev a2 : Name := 11
abbrev d1 : Name := 12
abbrev d2 : Name := 13

/-! ## Session types (CP Def. 9: the binary form of each local type) -/

/-- Seller, after the quotes: `ok` (offered by `&`, left) — receive the
address, send the date, end; or `quit` (right) — end. -/
abbrev SellerDecision : Form := (𝟏 ⊸ (𝟏 ⊗ 𝟏)) & 𝟏

/-- **Seller**, on `sl`: receive the title; send the quote (for Buyer1);
send the quote (for Buyer2); then Buyer2's decision. -/
abbrev SellerT : Form := 𝟏 ⊸ (𝟏 ⊗ (𝟏 ⊗ SellerDecision))

/-- **Buyer1**, on `b1`: send the title; receive the quote; choose the
share: left (`⊕`), "half", or right, "less"; end. -/
abbrev Buyer1T : Form := 𝟏 ⊗ (𝟏 ⊸ (𝟏 ⊕ 𝟏))

/-- Buyer2's answer: `ok` (chosen by `⊕`, left) — send the address,
receive the date, end; or `quit` (right) — end. -/
abbrev Answer : Form := (𝟏 ⊗ (𝟏 ⊸ 𝟏)) ⊕ 𝟏

/-- **Buyer2**, on `b2`: receive the quote; receive Buyer1's share,
offered by `&` ("half" left, "less" right); in either case, answer. -/
abbrev Buyer2T : Form := 𝟏 ⊸ (Answer & Answer)

/-! ## The parties

Each is written as the source writes processes, `(νy)x⟨y⟩.P` for a bound
output; the rules' own process, `(νy)x⟨y⟩.(0 ∣ P)`, is `tb_rules P`, and
`tb_cert P` is a certificate of `tb_rules P ≡ P`. -/

/-- `x.inl; P` for `true`, `x.inr; P` for `false`. -/
def tb_sel : Bool → Name → Proc → Proc
  | true, x, P => .inl x P
  | false, x, P => .inr x P

/-- **Seller** (HYC p. 275, through the medium):
`sl(t2).(νq1)sl⟨q1⟩.(νr1)sl⟨r1⟩.sl.case(sl(a2).(νd1)sl⟨d1⟩.0, 0)`. -/
def Seller : Proc :=
  .inp sl t2 (.nu q1 (.out sl q1 (.nu r1 (.out sl r1
    (.case sl (.inp sl a2 (.nu d1 (.out sl d1 .nil))) .nil)))))

/-- **Buyer1**, with its share (`half`):
`(νt1)b1⟨t1⟩.b1(q2).b1.inl; 0` (half) or `… b1.inr; 0` (less). -/
def Buyer1 (half : Bool) : Proc :=
  .nu t1 (.out b1 t1 (.inp b1 q2 (tb_sel half b1 .nil)))

/-- **Buyer2**: `b2(r2).b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0)`:
on "half", `ok`, the address, the date; on "less", `quit`. -/
def Buyer2 : Proc :=
  .inp b2 r2 (.case b2 (.inl b2 (.nu a1 (.out b2 a1 (.inp b2 d2 .nil)))) (.inr b2 .nil))

/-- The medium after the share: Buyer2's answer passed on to Seller,
then, on `ok`, the address and the date. -/
def MediumDecision : Proc :=
  .case b2 (.inl sl (.inp b2 a1 (.nu a2 (.out sl a2 (.inp sl d1 (.nu d2 (.out b2 d2 .nil)))))))
    (.inr sl .nil)

/-- **The medium** (CP Def. 7, Example 2), exchange by exchange of the
global type: the title from Buyer1 to Seller; the quote from Seller to
Buyer1; the quote from Seller to Buyer2; the share from Buyer1 to Buyer2;
then `MediumDecision`. -/
def Medium : Proc :=
  .inp b1 t1 (.nu t2 (.out sl t2 (.inp sl q1 (.nu q2 (.out b1 q2 (.inp sl r1 (.nu r2 (.out b2 r2
    (.case b1 (.inl b2 MediumDecision) (.inr b2 MediumDecision))))))))))

/-- **The system**: the medium cut against each party in turn,
`(νsl)(Seller ∣ (νb2)(Buyer2 ∣ (νb1)(Buyer1 ∣ Medium)))`. -/
def system (half : Bool) : Proc :=
  .nu sl (Seller ∣ .nu b2 (Buyer2 ∣ .nu b1 (Buyer1 half ∣ Medium)))

/-- The system as CP write a system: the four processes in parallel under
the restrictions of the three channels,
`(νb1)(νb2)(νsl)(Buyer1 ∣ Buyer2 ∣ Seller ∣ Medium)`. -/
def systemFlat (half : Bool) : Proc :=
  .nu b1 (.nu b2 (.nu sl (Buyer1 half ∣ (Buyer2 ∣ (Seller ∣ Medium)))))

/-! ## The rules' processes, and certificates of `≡` -/

/-- The process the rules build: `(νy)x⟨y⟩.(0 ∣ P)` for each bound output
`(νy)x⟨y⟩.P`, the sent name provided by `0` (its type is `1`). -/
def tb_rules : Proc → Proc
  | .nil => .nil
  | .par P Q => .par (tb_rules P) (tb_rules Q)
  | .nu y (.out x y' P) =>
      if y = y' then .nu y (.out x y (.par .nil (tb_rules P))) else .nu y (.out x y' (tb_rules P))
  | .nu y P => .nu y (tb_rules P)
  | .out x y P => .out x y (tb_rules P)
  | .inp x y P => .inp x y (tb_rules P)
  | .rep x y P => .rep x y (tb_rules P)
  | .inl x P => .inl x (tb_rules P)
  | .inr x P => .inr x (tb_rules P)
  | .case x P Q => .case x (tb_rules P) (tb_rules Q)

/-- A certificate of `tb_rules P ≡ P`: (S∣C) and (S0) under each bound
output. -/
def tb_cert : Proc → SCc
  | .nil => .refl .nil
  | .par P Q => .par (tb_cert P) (tb_cert Q)
  | .nu y (.out x y' P) =>
      if y = y' then
        .nu y (.out x y (.trans (.trans (.par_comm .nil (tb_rules P)) (.par_nil (tb_rules P)))
          (tb_cert P)))
      else .nu y (.out x y' (tb_cert P))
  | .nu y P => .nu y (tb_cert P)
  | .out x y P => .out x y (tb_cert P)
  | .inp x y P => .inp x y (tb_cert P)
  | .rep x y P => .rep x y (tb_cert P)
  | .inl x P => .inl x (tb_cert P)
  | .inr x P => .inr x (tb_cert P)
  | .case x P Q => .case x (tb_cert P) (tb_cert Q)

/-! ## The cyclic system: HYC's three pairwise sessions

The same protocol with no medium: Seller and Buyer1 share `s1`, Seller
and Buyer2 share `s2`, Buyer1 and Buyer2 share `bb`.  It runs the
protocol (pinned in `TwoBuyerTest.lean`), but its sessions form a cycle. -/

abbrev s1 : Name := 14
abbrev s2 : Name := 15
abbrev bb : Name := 16

/-- Seller, on `s1` with Buyer1 and `s2` with Buyer2. -/
def SellerP : Proc :=
  .inp s1 t1 (.nu q1 (.out s1 q1 (.nu r1 (.out s2 r1
    (.case s2 (.inp s2 a1 (.nu d1 (.out s2 d1 .nil))) .nil)))))

/-- Buyer1, on `s1` with Seller and `bb` with Buyer2. -/
def Buyer1P (half : Bool) : Proc :=
  .nu t1 (.out s1 t1 (.inp s1 q1 (tb_sel half bb .nil)))

/-- Buyer2, on `s2` with Seller and `bb` with Buyer1. -/
def Buyer2P : Proc :=
  .inp s2 r1 (.case bb (.inl s2 (.nu a1 (.out s2 a1 (.inp s2 d1 .nil)))) (.inr s2 .nil))

/-- The three parties, pairwise connected. -/
def cyclicSystem (half : Bool) : Proc :=
  .nu s1 (.nu s2 (.nu bb (SellerP ∣ (Buyer1P half ∣ Buyer2P))))

/-! ## Statements -/

/-- Reduction, any number of steps. -/
inductive tb_Reds : Proc → Proc → Prop where
  | refl (P : Proc) : tb_Reds P P
  | step {P Q R : Proc} : P ⟶ Q → tb_Reds Q R → tb_Reds P R

/-- The medium's judgment: a client of each party's session, providing
`z:1`. -/
abbrev MediumJ : PJ := [] ⨾ [(b1, Buyer1T), (b2, Buyer2T), (sl, SellerT)] ⊢ Medium ∷ z ⦂ 𝟏

/-- **Each party is typed**: Seller provides `sl:SellerT`, Buyer1 (with
either share) `b1:Buyer1T`, Buyer2 `b2:Buyer2T`, each from no
hypothesis; the medium is typed at `MediumJ`. -/
def PartiesTyped : Prop :=
  Nonempty (Typ ([] ⨾ [] ⊢ Seller ∷ sl ⦂ SellerT)) ∧
  (∀ half, Nonempty (Typ ([] ⨾ [] ⊢ Buyer1 half ∷ b1 ⦂ Buyer1T))) ∧
  Nonempty (Typ ([] ⨾ [] ⊢ Buyer2 ∷ b2 ⦂ Buyer2T)) ∧
  Nonempty (Typ MediumJ)

/-- **The system is typed** at G4's judgment `·; · ⊢ P :: z:1`, with
either share. -/
def TwoBuyerTyped : Prop := ∀ half, Nonempty (Typ ([] ⨾ [] ⊢ system half ∷ z ⦂ 𝟏))

/-- **Session fidelity**, as the campaign's theorems give it: every
process the system reduces to, in any number of steps, is typed at the
same judgment, so each party's session is still described by its type
(by `subjectReduction`). -/
def TwoBuyerFidelity : Prop :=
  ∀ half Q, tb_Reds (system half) Q → Nonempty (Typ ([] ⨾ [] ⊢ Q ∷ z ⦂ 𝟏))

/-- **Deadlock freedom**: every process the system reduces to that is
live (CPT p. 18: a non-replicated guarded thread, up to `≡`) reduces (by
`progress`). -/
def TwoBuyerDeadlockFree : Prop :=
  ∀ half Q, tb_Reds (system half) Q → Live Q → ∃ R, Q ⟶ R

/-- Every process of the system's run is typed (by `typedRun`). -/
def TwoBuyerRunTyped : Prop :=
  ∀ half, ∀ Q ∈ run 20 (system half), Nonempty (Typ ([] ⨾ [] ⊢ Q ∷ z ⦂ 𝟏))

/-- The last process of a run of the system. -/
def tb_final (half : Bool) : Option Proc := (run 20 (system half)).getLast?

/-- The messages of the `ok` branch: the address and the date, both hops. -/
def tb_okNames : List Name := [a1, a2, d1, d2]

/-- **The accept branch** (Buyer1 covers half): the run makes 14
reductions (two for each of the seven exchanges: title, quote, quote,
share, `ok`, address, date) and stops at a process with no reduct, no
thread left, and the names of the address and the date among the names
it restricts.  (A run keeps the restriction of every name sent, so the
names the last process restricts are the channels and the messages
exchanged.) -/
def TwoBuyerAcceptRun : Prop :=
  (run 20 (system true)).length = 15 ∧
  ∃ P ns, tb_final true = some P ∧ reducts P = [] ∧ sf P = some (ns, []) ∧
    ∀ n ∈ tb_okNames, n ∈ ns

/-- **The quit branch** (Buyer1 covers less): 10 reductions (title,
quote, quote, share, `quit`), then a process with no reduct and no thread
left, and neither the address nor the date among the names it
restricts. -/
def TwoBuyerQuitRun : Prop :=
  (run 20 (system false)).length = 11 ∧
  ∃ P ns, tb_final false = some P ∧ reducts P = [] ∧ sf P = some (ns, []) ∧
    ∀ n ∈ tb_okNames, n ∉ ns

/-- **Each run ends in inaction**: its last process is `≡ 0`. -/
def TwoBuyerEndsInNil : Prop := ∀ half, ∃ P, tb_final half = some P ∧ P ≡ₛ .nil

/-- **The system is CP's flat system**, up to `≡`: the nested cuts are
the four processes in parallel under the three restrictions. -/
def TwoBuyerFlat : Prop := ∀ half, system half ≡ₛ systemFlat half

/-- **The two shares give different systems**, not congruent: Buyer1's
choice is no matter of `≡`. -/
def TwoBuyerSharesDiffer : Prop := ¬ (system true ≡ₛ system false)

/-- **The cyclic system is not typable** at any judgment `·; · ⊢ − :: x:C`:
HYC's three pairwise sessions are no tree of cuts.  Expected true, OPEN
(see `TwoBuyerProofs.lean` for the argument). -/
def TwoBuyerCyclicUntypable : Prop :=
  ∀ (half : Bool) (x : Name) (C : Form), ¬ Nonempty (Typ ([] ⨾ [] ⊢ cyclicSystem half ∷ x ⦂ C))

/-- **Deadlock freedom, applied to the protocol's own states**: every
process of the system's run but the last is live (CPT p. 18), so
`TwoBuyerDeadlockFree` applies to it (the directing session's reading of
15d6ad0). -/
def TwoBuyerRunLive : Prop :=
  ∀ half, ∀ Q ∈ (run 20 (system half)).dropLast, Live Q

/-- **The runs end by reduction, not only by the step function**: the
last process of each run has no reduction at all (`reducts` is known
incomplete, R4). -/
def TwoBuyerEndStuck : Prop :=
  ∀ half, ∃ P, tb_final half = some P ∧ ¬ ∃ R, P ⟶ R

end PiDILL.TwoBuyer

#axioms_within_file [propext, Quot.sound]
