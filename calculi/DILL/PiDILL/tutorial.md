# πDILL: a tutorial

<!-- lean-pins: module PiDILL.TutorialPins; import PiDILL.Tactic PiDILL.Run PiDILL.Results PiDILL.Identity; open PiDILL -->

πDILL is the type system of L. Caires, F. Pfenning and B. Toninho,
*Linear logic propositions as session types*, Math. Struct. in Comp.
Science (2016), Fig. 2, p. 14, cited below as CPT. Its judgments are
those of dual intuitionistic linear logic (DILL) with a process of the
synchronous π-calculus attached: a derivation of the judgment is a
derivation of the sequent, and the process says, at each step, which rule
was used. This page is for a reader who knows linear logic and DILL, and
not this library. It shows how a judgment is written, how the server and
the client of CPT p. 9 are typed a move at a time, what the structural
congruence `≡` asks of a typing, what a refused move says, how a typing is
looked at, carried out of the explorer, erased to DILL, and run. It ends
with an exercise.

The Lean development is `calculi/DILL/PiDILL/` of
[fairflow/proof-tools](https://github.com/fairflow/proof-tools/tree/main/calculi/DILL/PiDILL).
The sequent calculus it rests on is `calculi/DILL/DILL/`, whose own
tutorial is [`calculi/DILL/tutorial.md`](https://github.com/fairflow/proof-tools/blob/main/calculi/DILL/tutorial.md).

**What is checked.** Every goal, message, derivation and run quoted on
this page is pinned in
[`PiDILL/TutorialTest.lean`](https://github.com/fairflow/proof-tools/blob/main/calculi/DILL/PiDILL/TutorialTest.lean),
which the build compiles: each was pasted from Lean's output. Every
displayed statement with a line *Lean:* under it is printed by Lean from
the declaration it names, not typed; the status on that line, PROVED or
OPEN, and the axioms are computed by Lean, and
[`PiDILL/TutorialPins.lean`](https://github.com/fairflow/proof-tools/blob/main/calculi/DILL/PiDILL/TutorialPins.lean)
fails the build if the page and the library ever differ. Names linked
into the source are checked to exist. The prose that describes how a
proof goes is a reading of the Lean files, and is not itself checked.

One statement on this page is REFUTED (section 9). The script that
writes the captions knows only PROVED and OPEN, so under it the caption
names the theorem that is its negation, *in paraphrase*, and the PROVED
there is of the negation.

## 0. Before you start

    (cd ~/Lean/Sources/proof-tools && git pull --ff-only)
    (cd ~/Lean/Sources/proof-tools/calculi/DILL && lake build PiDILL.Tactic PiDILL.Run)

The exercises are in
[`Play/PiDILL.lean`](https://github.com/fairflow/proof-tools/blob/main/calculi/DILL/Play/PiDILL.lean)
(in no library: open it in the editor, with the infoview). A file of
your own that types a judgment starts

    import PiDILL.Tactic
    import PiDILL.Source
    open ProofTools ProofTools.Explore DILL PiDILL PiDILL.Letters

## 1. The judgment

A judgment of πDILL is

    Γ; Δ ⊢ P :: z:C

with `Γ` the shared (unrestricted) channels, `Δ` the linear ones, each a
list of `x:A`, and `P` a process that provides the session `C` on the
channel `z`, using each channel of `Δ` exactly once and those of `Γ` as
often as it likes. The types are DILL's formulas (`1, ⊗, ⊸, &, ⊕, !`;
no rule of the figure has an atom, `⊤` or `0`). The processes are those of
CPT Def. 2.1: `0`, `P ∣ Q`, `(νy)P`, `x⟨y⟩.P` (send `y` on `x`), `x(y).P`
(receive `y` on `x`), `!x(y).P`, `x.inl; P`, `x.inr; P`, `x.case(P, Q)`.
The names of a judgment (those of `Γ`, of `Δ`, and `z`) are distinct:
the source assumes it (p. 6), and here every rule asks it.

In Lean a judgment is a [`PJ`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Typing.lean#L41-L53 "PiDILL.PJ"), typed
`Γ ⨾ Δ ⊢ P ∷ z ⦂ C` (`⨾` is U+2A3E, `∷` U+2237, `⦂` U+2982), and a typing
is a term of the family [`Typ`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Typing.lean#L61-L160 "PiDILL.Typ"), with one constructor
for each rule of the figure and one more, `equiv`, for the prose's
"typing is defined modulo structural congruence" (p. 6). Names are
numbers; the tactic shows them, and writes them in the lines it offers,
as the letters `a` to `z` of `PiDILL.Letters`. The names of the source's
example are then `s = a`, `tea = b`, `cc = c`, `r = d`, `pn = e`,
`cn = f`, `rc = g`, `c = h`, `pr = i`, `cof = k`, and `j` for the
anonymous channel `−`. With `N = I = 1`, as the source sets them, the
client's judgment of p. 9 and the server's are

    ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0 :: j:1
    ·; · ⊢ a(e).a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊸ (1 ⊗ 1))

that is, `·; s:ServerProto ⊢ BClntBody_s :: −:1` and
`·; · ⊢ SrvBody_s :: s:ServerProto`, with
`ServerProto ≜ N ⊸ I ⊸ (N ⊗ 1)`: the server receives a product name and a
card number on `s`, and sends a receipt; the client does the other half.

## 2. The rules, as moves

A move names a rule by what the judgment cannot give: the hypothesis it
acts on, the type, and for the three rules that divide the linear zone
the part that goes to the first premise. The names a process binds (the
`y` of `x(y).P`, the sent name, the cut name) are read off the process. A
move whose process has the wrong form is refused.

| move | conclusion | premises |
|---|---|---|
| `oneL x` | `Γ; Δ, x:1 ⊢ P :: T` | `Γ; Δ ⊢ P :: T` |
| `oneR` | `Γ; · ⊢ 0 :: z:1` | none |
| `tensorL x A B` | `Γ; Δ, x:A⊗B ⊢ x(y).P :: T` | `Γ; y:A, x:B, Δ ⊢ P :: T` |
| `tensorR A B [Δ]` | `Γ; Δ, Δ′ ⊢ (νy)z⟨y⟩.(P ∣ Q) :: z:A⊗B` | `Γ; Δ ⊢ P :: y:A` and `Γ; Δ′ ⊢ Q :: z:B` |
| `lolliL x A B [Δ]` | `Γ; Δ, Δ′, x:A⊸B ⊢ (νy)x⟨y⟩.(P ∣ Q) :: T` | `Γ; Δ ⊢ P :: y:A` and `Γ; x:B, Δ′ ⊢ Q :: T` |
| `lolliR A B` | `Γ; Δ ⊢ z(y).P :: z:A⊸B` | `Γ; y:A, Δ ⊢ P :: z:B` |
| `cut A [Δ]` | `Γ; Δ, Δ′ ⊢ (νx)(P ∣ Q) :: T` | `Γ; Δ ⊢ P :: x:A` and `Γ; x:A, Δ′ ⊢ Q :: T` |
| `cutU A` | `Γ; Δ ⊢ (νu)(!u(y).P ∣ Q) :: T` | `Γ; · ⊢ P :: y:A` and `Γ, u:A; Δ ⊢ Q :: T` |
| `copy A` | `Γ, u:A; Δ ⊢ (νy)u⟨y⟩.P :: T` | `Γ, u:A; y:A, Δ ⊢ P :: T` |
| `bangL x u A` | `Γ; Δ, x:!A ⊢ P{x/u} :: T` | `Γ, u:A; Δ ⊢ P :: T` |
| `bangR A` | `Γ; · ⊢ !z(y).Q :: z:!A` | `Γ; · ⊢ Q :: y:A` |
| `plusL x A B` | `Γ; Δ, x:A⊕B ⊢ x.case(P, Q) :: T` | `Γ; x:A, Δ ⊢ P :: T` and `Γ; x:B, Δ ⊢ Q :: T` |
| `withL₁ x A B`, `withL₂ x A B` | `Γ; Δ, x:A&B ⊢ x.inl; P :: T`, `… x.inr; P …` | `Γ; x:A, Δ ⊢ P :: T`, `Γ; x:B, Δ ⊢ P :: T` |
| `withR A B` | `Γ; Δ ⊢ z.case(P, Q) :: z:A&B` | `Γ; Δ ⊢ P :: z:A` and `Γ; Δ ⊢ Q :: z:B` |
| `plusR₁ A B`, `plusR₂ A B` | `Γ; Δ ⊢ z.inl; P :: z:A⊕B`, `… z.inr; P …` | `Γ; Δ ⊢ P :: z:A`, `Γ; Δ ⊢ P :: z:B` |
| `equiv Q c` | `Γ; Δ ⊢ P :: T` | `Γ; Δ ⊢ Q :: T`, with `c` a certificate of `Q ≡ P` (section 5) |

The sent name `y` of T⊗R, T⊸L and Tcopy, and the cut name of the two
cuts, must be fresh: not a name of the conclusion. The function
[`step`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Move.lean#L294-L297 "PiDILL.step") gives a move's premises at a judgment, or the
reason it does not apply. Two theorems tie it to the family. The first:
each move that applies is the rule of the figure, applied to typings of
its premises.

<!-- lean: PiDILL.step_sound -->

    def PiDILL.step_sound : S.SoundT Typ
      where ProofTools.Explore.ProofSystem.SoundT :=
        fun (S : ProofTools.Explore.ProofSystem) (T : S.Judg → Sort u) =>
          (m : S.Move) → (j : S.Judg) → (ps : List S.Judg) → S.step m j = Except.ok ps → ProofTools.Explore.Each T ps → T j

*Lean:* [`PiDILL.step_sound`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Move.lean#L327-L447) · PROVED · axioms: `Quot.sound`, `propext`

The second: every typing, at every judgment, is a derivation of the
explorer, so `step` refuses no instance of any rule.

<!-- lean: PiDILL.famToDer -->

    theorem PiDILL.famToDer : FamToDer
      where PiDILL.FamToDer :=
        ∀ (j : PJ) (a : Typ j), Nonempty (ProofTools.Explore.Der S j)

*Lean:* [`PiDILL.famToDer`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Move.lean#L760-L761) · PROVED · axioms: `Quot.sound`, `propext`

## 3. The server, a move at a time

The tactic `pimove` makes a move at the first goal: the premises of the
rule are the new goals. `pimove` alone is a query: it lists the moves that
apply and makes none. A goal is shown as `Att S   Γ; Δ ⊢ P :: z:C`.

At the server's judgment the process is an input on the channel provided,
`a(e).…`, so T⊸R is the only move:

    pimove: at goal 0, 1 move applies; no move is made. Try these:
      [apply] pimove lolliR 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏))

A click on `[apply]` writes the line. After T⊸R twice the received names
`e` and `f` are linear hypotheses of type `1`, and the process is the
output `(νg)a⟨g⟩.0`. A query there:

    pimove: at goal 0, 3 moves apply; no move is made. Try these:
      [apply] pimove oneL f
      [apply] pimove oneL e
      [apply] pimove equiv (Proc.nu g (Proc.out a g (Proc.par Proc.nil Proc.nil))) (SCc.nu g (SCc.out a g (SCc.trans (SCc.par_comm Proc.nil Proc.nil) (SCc.par_nil Proc.nil))))

T1L uses up `f:1` and `e:1` (the process does not change). T⊗R itself is
not offered: the rule types `(νy)z⟨y⟩.(P ∣ Q)`, an output whose
continuation is the provider `P` of the sent name in parallel with the
rest `Q`, and the source writes `(νrc)s⟨rc⟩.0`. The gap is closed by `≡`
(section 5). After the two T1L the attempt is, as `pimove where` draws
it, with the open goal marked `>` and `?`:

      ·; · ⊢ a(e).a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊸ (1 ⊗ 1))   by T⊸R 1 ⊸ (1 ⊸ (1 ⊗ 1))
        ·; e:1 ⊢ a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊗ 1)   by T⊸R 1 ⊸ (1 ⊗ 1)
          ·; f:1, e:1 ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1   by T1L f:1
            ·; e:1 ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1   by T1L e:1
    >         ? ·; · ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1
      at 0.0.0.0: open goal 0; 1 open in all

The whole typing is eight lines:

    def server : Der S serverJ := by
      pimove lolliR 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏))
      pimove lolliR 𝟏 (𝟏 ⊗ 𝟏)
      pimove oneL f
      pimove oneL e
      pimove equiv (.nu g (.out a g (.nil ∣ .nil))) rcCert
      pimove tensorR 𝟏 𝟏 []
      pimove oneR
      pimove oneR

with `serverJ` the judgment above and `rcCert` the certificate
`.nu g (.out a g (.par_nil .nil))` of `(νg)a⟨g⟩.(0 ∣ 0) ≡ (νg)a⟨g⟩.0`.
`tensorR 𝟏 𝟏 []` gives the first premise, the provider of `g:1`, nothing
of the (now empty) linear zone. Drawn (`#eval IO.println server.render`):

    ·; · ⊢ a(e).a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊸ (1 ⊗ 1))   by T⊸R 1 ⊸ (1 ⊸ (1 ⊗ 1))
      ·; e:1 ⊢ a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊗ 1)   by T⊸R 1 ⊸ (1 ⊗ 1)
        ·; f:1, e:1 ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1   by T1L f:1
          ·; e:1 ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1   by T1L e:1
            ·; · ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1   by ≡ from (νg)a⟨g⟩.(0 ∣ 0)
              ·; · ⊢ (νg)a⟨g⟩.(0 ∣ 0) :: a:1 ⊗ 1   by T⊗R 1 ⊗ 1 []
                ·; · ⊢ 0 :: g:1   by T1R
                ·; · ⊢ 0 :: a:1   by T1R

## 4. The client, and its first refusal

The client's process begins with an output on its linear hypothesis
`a:1 ⊸ (1 ⊸ (1 ⊗ 1))`, so the rule is T⊸L. Made at once, it is refused:

    error: the move does not apply to goal 0: T⊸L: the process is not (νy)x⟨y⟩.(P ∣ Q) on the move's name x

The source writes `(νtea)s⟨tea⟩.(νcc)s⟨cc⟩.s(r).0`; the rule wants the
sent name's provider in parallel with the continuation. A query offers
the one move that applies, the `≡` that puts `0 ∣` there:

    pimove: at goal 0, 1 move applies; no move is made. Try these:
      [apply] pimove equiv (Proc.nu b (Proc.out a b (Proc.par Proc.nil (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))))) (SCc.nu b (SCc.out a b (SCc.trans (SCc.par_comm Proc.nil (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))) (SCc.par_nil (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))))))

One may take it, and a second one at the second output. Or one `≡` at the
root does both places at once, to the process the rules build,
`(νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.(0 ∣ a(d).0))` (`Source.BClntBodyRules`), with
the certificate `clientCert` of
[`TutorialTest.lean`](https://github.com/fairflow/proof-tools/blob/main/calculi/DILL/PiDILL/TutorialTest.lean),
section 4. Then T⊸L twice, each time `[]` to the premise that provides
the sent name of type `1` (by `0`, T1R), and T⊗L to receive the receipt:

    ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0 :: j:1   by ≡ from (νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.(0 ∣ a(d).0))
      ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.(0 ∣ a(d).0)) :: j:1   by T⊸L a:1 ⊸ (1 ⊸ (1 ⊗ 1)) []
        ·; · ⊢ 0 :: b:1   by T1R
        ·; a:1 ⊸ (1 ⊗ 1) ⊢ (νc)a⟨c⟩.(0 ∣ a(d).0) :: j:1   by T⊸L a:1 ⊸ (1 ⊗ 1) []
          ·; · ⊢ 0 :: c:1   by T1R
          ·; a:1 ⊗ 1 ⊢ a(d).0 :: j:1   by T⊗L a:1 ⊗ 1
            ·; d:1, a:1 ⊢ 0 :: j:1   by T1L d:1
              ·; a:1 ⊢ 0 :: j:1   by T1L a:1
                ·; · ⊢ 0 :: j:1   by T1R

Note how the linear hypothesis `a` changes type: after T⊸L the session
on `a` is the rest of the protocol, `1 ⊸ (1 ⊗ 1)`, then `1 ⊗ 1`, then
(after T⊗L receives `d`) `1`.

## 5. The `equiv` move and its certificates

Structural congruence `≡ₛ` ([`SCong`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Proc.lean#L134-L164 "PiDILL.SCong"), CPT Def. 2.2)
is not decided here. The move `equiv Q c` carries a proof of `Q ≡ₛ P` as
data: a certificate [`SCc`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Cong.lean#L25-L67 "PiDILL.SCc"), with a constructor for each
clause of `≡` (`P ∣ 0 ≡ P`, commutativity, associativity, `(νx)0 ≡ 0`,
scope extrusion `P ∣ (νx)Q ≡ (νx)(P ∣ Q)` where `x ∉ fn(P)`, the exchange
of two restrictions, the three α-renamings) and for reflexivity,
symmetry, transitivity and each constructor of processes.
[`SCc.check`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Cong.lean#L82-L112 "PiDILL.SCc.check") computes the pair `(Q, P)` that a
certificate proves, deciding the side conditions where it meets them, or
nothing; the move applies when the pair is `(Q, the judgment's process)`.
The kernel evaluates the check. Two theorems say that the certificates
are exactly the proofs of `≡ₛ`:

<!-- lean: PiDILL.SCc.check_sound PiDILL.SCc.complete -->

    theorem PiDILL.SCc.check_sound {c : SCc} {P Q : Proc} : c.check = some (P, Q) → P ≡ₛ Q

    theorem PiDILL.SCc.complete {P Q : Proc} (h : P ≡ₛ Q) : ∃ (c : SCc), c.check = some (P, Q)

*Lean:* [`PiDILL.SCc.check_sound`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Cong.lean#L132-L221) · PROVED · axioms: `Quot.sound`, `propext`; [`PiDILL.SCc.complete`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Cong.lean#L253-L277) · PROVED · axioms: `Quot.sound`, `propext`

The two certificates used above, and what they prove:

    (νg)a⟨g⟩.(0 ∣ 0)  ≡  (νg)a⟨g⟩.0
    (νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.(0 ∣ a(d).0))  ≡  (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0

A certificate whose side condition fails proves nothing: scope extrusion
`.nu_par a (.out a b .nil) .nil`, where `a` is free in `a⟨b⟩.0`, checks
to `nothing`.

The tactic's queries offer three certificates, for the gaps between a
process as the source writes it and as the rules build it: `0 ∣` under an
output (not where the subject is a shared channel, since Tcopy wants the
output as it is); the two sides of a cut exchanged; and a restriction
moved over a process that does not have its name free. Any other you
write; exercise 4 of `Play/PiDILL.lean` needs two, which that file
defines.

## 6. What a refusal says

A refused move says which rule refused and which of its conditions
failed, in this order: the form of the process, the type provided, the
hypothesis, the division of the zone, the fresh name, the distinct names.
Four more, each from the tests:

    error: the move does not apply to goal 0: T⊗R: the zone named for the first premise is not part of the linear zone
    error: the move does not apply to goal 0: T⊗R: the name sent is not fresh
    error: the move does not apply to goal 0: T1R: the names of the judgment are not distinct
    error: pimove: no move applies at goal 0

The first is T⊗R at `·; e:1 ⊢ (νg)a⟨g⟩.(0 ∣ 0) :: a:1 ⊗ 1` with `[(f, 𝟏)]`
named for the first premise; the second is T⊗R where the sent name is
`e`, a name of the conclusion; the third is T1R at `a:1; · ⊢ 0 :: a:1`;
the last is a query at `·; a:1 ⊗ 1 ⊢ 0 :: j:1`, which is not typable:
`0` uses no session, and a linear session must be used.

## 7. The system, and a walk

The client and the server compose by Tcut on `s`: `(νs)(SrvBody_s ∣
BClntBody_s)`, the server providing `s:ServerProto` and the client using
it.

    def system : Der S ([] ⨾ [] ⊢ .nu a (Source.SrvBody ∣ Source.BClntBody) ∷ j ⦂ 𝟏) := by
      pimove cut Source.ServerProto []
      · exact server
      · exact client

No cut is offered by a query: its type is yours to choose. `#walk system`
shows the root and its premises:

    > ·; · ⊢ (νa)(a(e).a(f).(νg)a⟨g⟩.0 ∣ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0) :: j:1   by Tcut (1 ⊸ (1 ⊸ (1 ⊗ 1))) []
        0: ·; · ⊢ a(e).a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊸ (1 ⊗ 1))   by T⊸R 1 ⊸ (1 ⊸ (1 ⊗ 1))   [closed]
        1: ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0 :: j:1   by ≡ from (νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.(0 ∣ a(d).0))   [closed]
      at the root: 2 premises; no open goals

and `#walk system down 1` goes to the client, and offers the motions that
can be made from there (a click writes one):

      ·; · ⊢ (νa)(a(e).a(f).(νg)a⟨g⟩.0 ∣ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0) :: j:1   by Tcut (1 ⊸ (1 ⊸ (1 ⊗ 1))) []
    >   ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0 :: j:1   by ≡ from (νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.(0 ∣ a(d).0))
          0: ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.(0 ∣ a(d).0)) :: j:1   by T⊸L a:1 ⊸ (1 ⊸ (1 ⊗ 1)) []   [closed]
      at 1: 1 premise; no open goals

    Motions from here:
      [apply] down 0
      [apply] up
      [apply] left
      [apply] top

In a block whose goal is `Walk system`, each line is a motion and the
goal shows the view there.

## 8. Out of the explorer: the typing, and DILL

[`famOfDer`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Move.lean#L449-L450 "PiDILL.famOfDer") carries a derivation of the explorer to
a typing, a term of `Typ`: it is `step_sound` applied at each node. For
the three derivations above it gives, by `rfl`, the terms written with the
constructors of `Typ` in
[`PiDILL/Source.lean`](https://github.com/fairflow/proof-tools/blob/main/calculi/DILL/PiDILL/Source.lean):
`famOfDer server = Source.server`, and so for `client` and `system`.

A typing erases to a DILL derivation: drop the process and the names,
keep the types, and each rule of Fig. 2 becomes the rule of DILL it
decorates (`equiv` becomes nothing).

<!-- lean: PiDILL.Typ.erase -->

    def PiDILL.Typ.erase {j : PJ} : Typ j → DILL.Fam true j.seq

*Lean:* [`PiDILL.Typ.erase`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Erase.lean#L21-L46) · PROVED · axioms: `Quot.sound`, `propext`

The judgment's sequent is [`PJ.seq`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Erase.lean#L17-L19 "PiDILL.PJ.seq"). For the server
and the client:

    · ; · ⟹ 1 ⊸ (1 ⊸ (1 ⊗ 1))
    · ; 1 ⊸ (1 ⊸ (1 ⊗ 1)) ⟹ 1

and the erasure of `system`, rule by rule from the root, is a derivation
of `· ; · ⟹ 1` of height 7 with one cut:

    cut(⊸R(⊸R(1L(1L(⊗R(1R, 1R))))), ⊸L(1R, ⊸L(1R, ⊗L(1L(1L(1R))))))

So what is typable is valid in DILL's phase semantics, by DILL's
soundness:

<!-- lean: PiDILL.soundness -->

    theorem PiDILL.soundness : Soundness
      where PiDILL.Soundness :=
        ∀ (j : PJ), Nonempty (Typ j) → DILL.Valid j.seq

*Lean:* [`PiDILL.soundness`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Results.lean#L12-L14) · PROVED · axioms: `Quot.sound`, `propext`

The converse direction, from a DILL derivation that uses only the rules
of Fig. 2 to a typing, is [`extraction`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Identity.lean#L883-L886 "PiDILL.extraction")
(CPT Fig. 3).

## 9. Running the system

[`reducts`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Run.lean#L242-L248 "PiDILL.reducts") lists reducts of a process (CPT
Def. 2.3): it brings the process to a standard form
`(νn⃗)(G₁ ∣ … ∣ Gₖ)` and tries every ordered pair of threads against the
four reduction rules. [`run`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Run.lean#L268-L274 "PiDILL.run") `n P` follows the first
reduct listed, at most `n` steps. The system of section 7, run:

    (νa)(a(e).a(f).(νg)a⟨g⟩.0 ∣ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0)
    (νa)(νb)((νc)a⟨c⟩.a(d).0 ∣ (a(f).(νg)a⟨g⟩.0 ∣ 0))
    (νa)(νb)(νc)(a(d).0 ∣ ((νg)a⟨g⟩.0 ∣ 0))
    (νa)(νb)(νc)(νg)(0 ∣ (0 ∣ 0))

three communications on `s`: the product name, the card, the receipt;
then nothing. Every process listed is a reduct:

<!-- lean: PiDILL.reducts_sound -->

    theorem PiDILL.reducts_sound {P Q : Proc} (h : Q ∈ reducts P) : P ⟶ Q

*Lean:* [`PiDILL.reducts_sound`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Run.lean#L250-L264) · PROVED · axioms: `Quot.sound`, `propext`

The function is not complete. It moves a restriction out of a parallel
composition only where scope extrusion allows it as the process stands,
with no renaming of bound names, and lists nothing where it does not. At
[`incompleteWitness`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Run.lean#L331-L335 "PiDILL.incompleteWitness"),

    (νb)a⟨b⟩.0 ∣ a(c).b⟨b⟩.0

the restriction on `b` must be renamed before it can move over the
receiver, in which `b` is free; the process reduces, but `reducts` lists
nothing (`reducts incompleteWitness = []`, by `decide +kernel`).

Completeness would be the statement below; it is REFUTED.

<!-- lean: PiDILL.not_reducts_complete paraphrase -->

    for every reduction P ⟶ Q, some Q′ in reducts P has Q′ ≡ Q        REFUTED

*Lean, in paraphrase:* [`PiDILL.not_reducts_complete`](https://github.com/fairflow/proof-tools/blob/e621fe5/calculi/DILL/PiDILL/Run.lean#L337-L349) · PROVED · axioms: `Quot.sound`, `propext`

The PROVED in that caption is of the negation, `¬ ReductsComplete`, at
the instance `incompleteWitness` above.

## 10. An exercise

Exercise 3 of
[`Play/PiDILL.lean`](https://github.com/fairflow/proof-tools/blob/main/calculi/DILL/Play/PiDILL.lean):
the client that asks for a quote (CPT p. 12),

    ·; s:ServerProto2 ⊢ QClntBody_s :: −:1

with `ServerProto2 ≜ (N ⊸ I ⊸ (N ⊗ 1)) & (N ⊸ (I ⊗ 1))` and
`QClntBody_s ≜ s.inr; (νcof)s⟨cof⟩.s(pr).0`. In the file:

    example : Att S true ([] ⨾ [(a, ServerProto2)] ⊢ QClntBody ∷ j ⦂ 𝟏) := by
      pimove
      all_goals leave_open

The first query answers

    pimove: at goal 0, 1 move applies; no move is made. Try these:
      [apply] pimove withL₂ a (𝟏 ⊸ (𝟏 ⊸ (𝟏 ⊗ 𝟏))) (𝟏 ⊸ (𝟏 ⊗ 𝟏))

The selection `inr` picks the second operation of the server's offer.
Go on from there; section 4 is the model. A typing in eight moves is the
solution in `PiDILL/TutorialTest.lean`, section 10.
