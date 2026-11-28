# πDILL: session types as linear logic, a tutorial

<!-- lean-pins: module PiDILL.TutorialPins; import PiDILL.Tactic PiDILL.Run PiDILL.Results PiDILL.Identity PiDILL.Completeness PiDILL.Continuation PiDILL.Progress PiDILL.TypedRun PiDILL.CongDecide PiDILL.SCCertifier PiDILL.SCTactic; open PiDILL -->

This page is for a reader meeting the π-calculus, linear logic and
session types for the first time: a second-year MSc student, say, who
knows propositional logic and has seen a sequent calculus. Part I explains
the ideas without any Lean. Part II says at a high level how they are
formalised in Lean, what has been proved, and how it is tested and
explored. Part III is hands-on: a protocol typed a move at a time in the
editor. Part IV is a protocol of the literature, in progress. Part V
points to graded exercises.

**What is checked.** Every goal, message, derivation and run quoted on
this page is pinned in
[`PiDILL/TutorialTest.lean`](https://github.com/fairflow/proof-tools/blob/main/calculi/DILL/PiDILL/TutorialTest.lean),
which the build compiles: each was pasted from Lean's output. Every
displayed statement with a line *Lean:* under it is printed by Lean from
the declaration it names, not typed; the status on that line, PROVED or
OPEN, and the axioms are computed by Lean, and
[`PiDILL/TutorialPins.lean`](https://github.com/fairflow/proof-tools/blob/main/calculi/DILL/PiDILL/TutorialPins.lean)
fails the build if the page and the library ever differ. A line *Lean,
in paraphrase:* marks a statement written in the usual notation: its
declarations and their status are checked, its wording is not. Names
linked into the source are checked to exist. The explanations, Part I
in particular, are a reading of the sources and of the Lean files, and
are not themselves checked.

Two statements on this page are REFUTED (G2′ and R4, in Part II). The
script that writes the captions knows only PROVED and OPEN, so under a
refuted statement the caption names the theorem that is its negation,
*in paraphrase*, and the PROVED there is of the negation.

**Sources.** The type system is that of

* [CPT] L. Caires, F. Pfenning, B. Toninho, *Linear logic propositions as
  session types*, Math. Struct. in Comp. Science 26(3), 2016, Fig. 2
  (p. 14 of the authors' copy), the journal version of
* [CP10] L. Caires, F. Pfenning, *Session types as intuitionistic linear
  propositions*, CONCUR 2010, LNCS 6269.

Also cited: [PCPT12] J. A. Pérez, L. Caires, F. Pfenning, B. Toninho,
*Linear logical relations for session-based concurrency*, ESOP 2012,
LNCS 7211 (termination); [HYC08] K. Honda, N. Yoshida, M. Carbone,
*Multiparty asynchronous session types*, POPL 2008 (the Two-Buyer
protocol); [MPW92] R. Milner, J. Parrow, D. Walker, *A calculus of
mobile processes*, Information and Computation 100(1), 1992;
[Gir87] J.-Y. Girard, *Linear logic*, Theoretical Computer Science
50(1), 1987; [Bar96] A. Barber, *Dual intuitionistic linear logic*,
report ECS-LFCS-96-347, Edinburgh 1996; [Hon93] K. Honda, *Types for
dyadic interaction*, CONCUR 1993; [HVK98] K. Honda, V. T. Vasconcelos,
M. Kubo, *Language primitives and type discipline for structured
communication-based programming*, ESOP 1998.

The Lean development is `calculi/DILL/PiDILL/` of
[fairflow/proof-tools](https://github.com/fairflow/proof-tools/tree/main/calculi/DILL/PiDILL);
the sequent calculus it rests on is `calculi/DILL/DILL/`, with its own
tutorial, [`calculi/DILL/tutorial.md`](https://github.com/fairflow/proof-tools/blob/main/calculi/DILL/tutorial.md).

# Part I. The ideas

## 1. The π-calculus

The π-calculus [MPW92] is a calculus of processes that run in parallel
and communicate over named channels. Its one unusual feature, which gives
it its power, is that what is sent over a channel is itself a channel
name: a process can pass a connection to another process, and the
pattern of who can talk to whom changes as the system runs (*mobility*).

The processes used here (CPT Def. 2.1) are built from names
`a, b, c, …` by

| process | reading |
|---|---|
| `0` | the process that does nothing (*inaction*) |
| `P ∣ Q` | `P` and `Q` running in parallel |
| `(νy)P` | a new name `y`, private to `P` (*restriction*) |
| `x⟨y⟩.P` | send the name `y` on the channel `x`, then go on as `P` |
| `x(y).P` | receive a name on `x`, call it `y` in `P`, go on as `P` |
| `!x(y).P` | a *replicated* input: a server that answers every request on `x` with a fresh copy of `P` |
| `x.inl; P`, `x.inr; P` | select the left or the right branch of an offer on `x` |
| `x.case(P, Q)` | offer two branches on `x`: `P` if the left is selected, `Q` if the right |

In `(νy)P`, `x(y).P` and `!x(y).P` the name `y` is *bound*: a local
name, as a variable bound by `∀` is local in logic. The other names of a
process are *free*. A bound name can be renamed without changing the
process: `(νb)a⟨b⟩.0` and `(νc)a⟨c⟩.0` are the same process, as
`∀x. φ(x)` and `∀y. φ(y)` are the same formula (*α-equivalence*).

A process computes by *reduction* `P ⟶ Q` (CPT Def. 2.3). The basic
step is a communication: a sender and a receiver on the same channel,
side by side, meet; the receiver's bound name is replaced by the name
sent:

    x⟨y⟩.Q ∣ x(z).P   ⟶   Q ∣ P{y/z}

For example, a process that sends `b` on `a`, beside one that receives
on `a` and then sends `d` on whatever it received:

    a⟨b⟩.0 ∣ a(c).c⟨d⟩.0

reduces in one step to

    0 ∣ (b⟨d⟩.0 ∣ 0)

(the trailing `0 ∣ … ∣ 0` is how the function of section 8 writes its
answer; it is the same process up to the congruence of section 5). The
receiver now sends on `b`, a channel it did not know before. The other
reductions are a selection meeting an offer (`x.inl; P ∣ x.case(Q, R) ⟶
P ∣ Q`), and a request meeting a replicated server, which stays.

## 2. Linear logic in one page

In ordinary logic a hypothesis may be used as often as one likes, or not
at all. In *linear logic* [Gir87] a hypothesis is a resource: it is used
exactly once. "From `A` and `A ⊸ B`, `B`" consumes both. The
connectives then split into finer ones:

| connective | name | as a resource |
|---|---|---|
| `A ⊗ B` | tensor | both `A` and `B` |
| `A ⊸ B` | linear implication | given an `A`, a `B` |
| `A & B` | with | either one, *my* choice (the user's) |
| `A ⊕ B` | plus | either one, *your* choice (the provider's) |
| `1` | one | nothing at all |
| `!A` | of course | as many `A`s as wanted |

Dual intuitionistic linear logic (DILL) [Bar96] writes a sequent with two
zones of hypotheses, `Γ ; Δ ⟹ C`: `Γ` the ones that may be used any number
of times (those that were under a `!`), `Δ` the ones used exactly once.
There is no weakening (a linear hypothesis cannot be ignored) and no
contraction (it cannot be used twice). The rules of DILL are those of
CPT's figure with the processes taken out; the DILL tutorial has them.

## 3. Session types, and what is to be verified

A *session* is a conversation between two parties over one channel,
following a *protocol*. A *session type* [Hon93, HVK98] is a type that
describes the protocol: which party sends, what, and in which order. The
point of a type system for sessions is that a program that type-checks
cannot break the protocol at run time.

In πDILL the session types are the formulas of DILL, read as protocol
steps, from the point of view of the process that *provides* the session
on its channel `z`:

| type of `z` | the provider on `z` |
|---|---|
| `A ⊗ B` | sends a new channel of session `A`, then behaves as `B` |
| `A ⊸ B` | receives a channel of session `A`, then behaves as `B` |
| `A & B` | offers a choice: the user selects `A` or `B` |
| `A ⊕ B` | selects `A` or `B` itself |
| `1` | the session ends |
| `!A` | a server: it serves `A` to every client that asks, any number of times |

A *typing judgment* says that a process provides one session while using
others:

    Γ; Δ ⊢ P :: z:C

"`P` provides the session `C` on the channel `z`, using the linear
sessions `Δ` (each to the end, exactly once) and the shared ones `Γ`".

What the community wants verified of a type system for sessions, and the
three properties this page comes back to:

* **Session fidelity**: as a system runs, every party keeps to its
  protocol. It follows from *subject reduction*: if `P` is typed and
  `P ⟶ Q`, then `Q` is typed at the same judgment (CPT Thm 4.4).
* **Deadlock freedom**, or *progress*: a closed system that still has
  something to do can make a step; it is never stuck with everybody
  waiting for everybody else (CP10 Thm 5.8; CPT Thm 4.5).
* **Termination**: a typed system cannot reduce for ever [PCPT12,
  Thm 4.17].

## 4. Propositions as sessions

The idea of CP10 and CPT is a *Curry–Howard correspondence*, of the kind
that reads a typed λ-term as a natural-deduction proof: here a typing
derivation of `Γ; Δ ⊢ P :: z:C` *is* a derivation of the DILL sequent
`Γ ; Δ ⟹ C`, with the process `P` as its proof term. Each rule of DILL
has a process, and the process says which rule was used:

* ⊗R, the right rule of `⊗`, is a send: `(νy)z⟨y⟩.(P ∣ Q)` with `P`
  proving `A` on `y` and `Q` proving `B` on `z`;
* ⊸R is a receive: `z(y).P`;
* the cut rule, which composes two proofs, is parallel composition with a
  private channel: `(νx)(P ∣ Q)`, `P` providing `x` and `Q` using it.

And computation is proof simplification: a communication between the two
sides of a cut is a step of *cut elimination*, a *principal* reduction,
in which a cut between the right rule and the left rule of one
connective (say ⊗R on one side and ⊗L on the other) is replaced by cuts
on the connective's components (CPT Thms 4.1, 4.3). This is why the
properties of section 3 come from proof theory: subject reduction
because a cut-reduction step turns a proof into a proof; progress from
an analysis of the cuts at the top of a closed typed process (CPT
Lemma 4.3), one of which is ready to reduce. It also explains a
limitation that matters in Part IV: processes are composed only by cut,
on one channel at a time, so the sessions between the parties of a
system always form a tree, never a cycle; and cycles are where deadlocks
come from.

## 5. Structural congruence, and why deciding it is a problem

Two processes may differ only in the way they are written: `P ∣ Q` and
`Q ∣ P`; `P ∣ 0` and `P`; `(νx)P ∣ Q` and `(νx)(P ∣ Q)` when `x` is not
free in `Q` (*scope extrusion*); `(νb)a⟨b⟩.0` and `(νc)a⟨c⟩.0`
(α-equivalence). *Structural congruence* `P ≡ Q` (CPT Def. 2.2) is the
smallest congruence that identifies them. It matters twice:

* reduction is taken *up to* `≡`: the communicating sender and receiver
  are brought side by side by `≡`, wherever they are in the process;
* the rules of the type system build processes of one shape (`⊗R` builds
  `(νy)z⟨y⟩.(P ∣ Q)`) while programs are written in another
  (`(νy)z⟨y⟩.Q`, with no `P`), so typing is "defined modulo `≡`"
  (CPT p. 6): a process typed by the rules types every process
  congruent to it.

So a type checker, or a run, must answer questions `P ≡ Q?`. The
difficulty is the bound names. Without them, `≡` would be equality of
multisets of threads, which is easy. With them, one must find a matching
of the threads of `P` with those of `Q` *and* a renaming of the binders
under which the matched threads agree, at every level of nesting, and
scope extrusion lets a binder move between levels. A naive search tries
every permutation of threads against every renaming. (With the stronger
replication axiom `!P ≡ P ∣ !P`, which CPT's congruence does not have,
even decidability is a theorem: J. Engelfriet, T. Gelsema, *Multisets
and structural congruence of the π-calculus with replication*,
Theoretical Computer Science 211(1–2):311–337, 1999.) Section 9 says how it is done
here.

# Part II. How it is formalised, tested and explored

## 6. The formalisation

* **Names** are numbers; **processes** an inductive type `Proc` with the
  nine constructors of section 1; free and bound names, renaming,
  α-equivalence and `≡` (the relation [`SCong`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Proc.lean#L134-L164 "PiDILL.SCong"),
  written `≡ₛ`) and reduction `⟶` are defined as in CPT §2.
* **Types** are the formulas of the Lean DILL.
* **A judgment** `Γ; Δ ⊢ P :: z:C` is a structure
  [`PJ`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Typing.lean#L41-L53 "PiDILL.PJ"), with lists for the zones.
* **The type system** is one inductive family
  [`Typ`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Typing.lean#L61-L160 "PiDILL.Typ") `: PJ → Type`, with eighteen constructors: one
  for each of the seventeen rules of CPT Fig. 2, and `equiv`, the prose's
  "typing modulo `≡`". A term of `Typ j` is a typing of `j`, as data.
* **Where the source is silent** the choice is ours, and is recorded
  (`campaign/rule-table.md`): every rule asks that the names of its
  conclusion be distinct (D1); a name a rule binds is fresh (D3); T!L's
  substitution is a renaming that captures nothing (U2); `≡α` renames a
  bound name by swapping it with a fresh one (U3).
* **Erasure to DILL**: forgetting processes and names turns a typing into
  a DILL derivation of its sequent
  ([`PJ.seq`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Erase.lean#L17-L19 "PiDILL.PJ.seq")), rule by rule, `equiv` into nothing.
  This is how the logical side of the correspondence is used: DILL's
  cut elimination, identity expansion and semantics are already proved in
  `calculi/DILL/DILL/`.

<!-- lean: PiDILL.Typ.erase -->

    def PiDILL.Typ.erase {j : PJ} : Typ j → DILL.Fam true j.seq

*Lean:* [`PiDILL.Typ.erase`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Erase.lean#L21-L46) · PROVED · axioms: `Quot.sound`, `propext`

## 7. What is proved

The statements, each a named proposition in `PiDILL/Statements.lean`,
were written before their proofs and read back by a cold reader against
the source (`campaign/statements.md`). Each is printed here from Lean.

**S0. Free names are declared.** A free name of a typed process is a
name of its judgment. The source relies on it and does not state it.

<!-- lean: PiDILL.fnDeclared -->

    theorem PiDILL.fnDeclared : FnDeclared
      where PiDILL.FnDeclared :=
        ∀ (j : PJ) (a : Typ j) (n : Name), n ∈ j.proc.fn → n ∈ j.names

*Lean:* [`PiDILL.fnDeclared`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Basic.lean#L448-L456) · PROVED · axioms: `Quot.sound`, `propext`

**G1a. Soundness.** What is typable is valid in DILL's phase semantics:
by erasure and DILL's soundness.

<!-- lean: PiDILL.soundness -->

    theorem PiDILL.soundness : Soundness
      where PiDILL.Soundness :=
        ∀ (j : PJ), Nonempty (Typ j) → DILL.Valid j.seq

*Lean:* [`PiDILL.soundness`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Results.lean#L12-L14) · PROVED · axioms: `Quot.sound`, `propext`

**G1b. Extraction** (CPT Fig. 3): a DILL derivation that uses only the
rules of the figure, at a judgment with distinct names, *is* a typing of
some process, which is computed; its erasure is the derivation one
started with.

<!-- lean: PiDILL.extraction -->

    def PiDILL.extraction : Extraction
      where PiDILL.Extraction :=
        (Γ Δ : List Hyp) →
          (z : Name) →
            (C : DILL.Form) →
              (Γ ⨾ Δ ⊢ Proc.nil ∷ z ⦂ C).names.Nodup →
                (d : DILL.Fam true { unr := tys Γ, lin := tys Δ, goal := C }) →
                  d.inPi = true → (P : Proc) × { t : Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C) // t.erase = d }

*Lean:* [`PiDILL.extraction`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Identity.lean#L883-L886) · PROVED · axioms: `Quot.sound`, `propext`

**G1c. Completeness for session types**: a DILL sequent of session
types that is derivable at all is the sequent of some typing.

<!-- lean: PiDILL.completeness -->

    theorem PiDILL.completeness : Completeness
      where PiDILL.Completeness :=
        ∀ (Γ Δ : List Hyp) (z : Name) (C : DILL.Form),
          (Γ ⨾ Δ ⊢ Proc.nil ∷ z ⦂ C).names.Nodup →
            (∀ (A : DILL.Form), A ∈ C :: (tys Γ ++ tys Δ) → isSession A = true) →
              DILL.Derivable { unr := tys Γ, lin := tys Δ, goal := C } → ∃ (P : Proc), Nonempty (Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C))

*Lean:* [`PiDILL.completeness`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Completeness.lean#L80-L88) · PROVED · axioms: `Quot.sound`, `propext`

**G2. Identity** (CPT Prop. 3.1): at every session type `A` there is a
cut-free *forwarder*, a process that uses `x:A` and provides `y:A`, with
no free name but `x` and `y`.

<!-- lean: PiDILL.identity -->

    def PiDILL.identity : Identity
      where PiDILL.Identity :=
        (Γ : List Hyp) →
          (x y : Name) →
            (A : DILL.Form) →
              isSession A = true →
                (Γ ⨾ [(x, A)] ⊢ Proc.nil ∷ y ⦂ A).names.Nodup →
                  (P : Proc) ×
                    { t : Typ (Γ ⨾ [(x, A)] ⊢ P ∷ y ⦂ A) // t.cutFree = true ∧ ∀ (n : Name), n ∈ P.fn → n = x ∨ n = y }

*Lean:* [`PiDILL.identity`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Identity.lean#L318-L321) · PROVED · axioms: `Quot.sound`, `propext`

The source says *exactly* the free names `x, y`. That is false at `A = 1`:

<!-- lean: PiDILL.not_identityExactAtOne paraphrase -->

    G2′: for x ≠ y, some P with ·; x:1 ⊢ P :: y:1 has both x and y free        REFUTED

*Lean, in paraphrase:* [`PiDILL.not_identityExactAtOne`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Identity.lean#L16-L26) · PROVED · axioms: `Quot.sound`, `propext`

The PROVED in that caption is of the negation, at `x = 0`, `y = 1`: a
channel of type `1` never occurs free in a typed process.

**G3. Subject reduction** (CPT Thm 4.4), and so session fidelity:

<!-- lean: PiDILL.subjectReduction -->

    theorem PiDILL.subjectReduction : SubjectReduction
      where PiDILL.SubjectReduction :=
        ∀ (Γ Δ : List Hyp) (P Q : Proc) (z : Name) (C : DILL.Form),
          Nonempty (Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C)) → P ⟶ Q → Nonempty (Typ (Γ ⨾ Δ ⊢ Q ∷ z ⦂ C))

*Lean:* [`PiDILL.subjectReduction`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Continuation.lean#L775-L778) · PROVED · axioms: `Quot.sound`, `propext`

The proof follows the source's route through a labelled transition
system for processes, the fact that `≡` keeps transitions, equivariance
of typing under swapping names, and one lemma for each principal cut
(CPT Lemmas A.2–A.10); it is the longest of the development.

**G4. Progress**, deadlock freedom (CPT Thm 4.5): a closed system, typed
at `·; · ⊢ P :: x:1`, that is [`Live`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Statements.lean#L81-L84 "PiDILL.Live") (it has an
action at the top, up to `≡` and restrictions) can make a step.

<!-- lean: PiDILL.progress -->

    theorem PiDILL.progress : Progress
      where PiDILL.Progress :=
        ∀ (P : Proc) (x : Name), Nonempty (Typ ([] ⨾ [] ⊢ P ∷ x ⦂ DILL.Form.one)) → Live P → ∃ (Q : Proc), P ⟶ Q

*Lean:* [`PiDILL.progress`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Progress.lean#L289-L304) · PROVED · axioms: `Quot.sound`, `propext`

**G7. Termination** [PCPT12, Thm 4.17] is stated,
[`Termination`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Statements.lean#L138-L144 "PiDILL.Termination"), and OPEN:

    ∀ j : PJ, Nonempty (Typ j) → ¬ ∃ f : Nat → Proc, f 0 = j.proc ∧ ∀ n, f n ⟶ f (n + 1)

(no infinite chain of reductions from a typed process). Its proof in the
source is by a logical relation, and is outside this campaign's budget.
CPT Thms 4.1 and 4.3, that reductions are cut reductions step by step
(G5, G6), are not yet stated: they need the source's conversions of
DILL derivations as a relation, a further transcription.

## 8. How it is tested and explored

**The source's own typings.** The typings CPT works through on pp. 9–13
are terms of `Typ` in `PiDILL/Source.lean`: a first test that the
transcription is right.

**The explorer.** The library's explorer turns a calculus into a *proof
system* of moves: a move names a rule by its data, and a function
[`step`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Move.lean#L294-L297 "PiDILL.step") gives its premises at a judgment, or the
reason it does not apply. Two theorems tie the moves to the family: each
move that applies is a rule of `Typ` (S1), and every typing is made of
moves (S2), so the explorer neither accepts nor refuses more than the
rules.

<!-- lean: PiDILL.step_sound PiDILL.famToDer -->

    def PiDILL.step_sound : S.SoundT Typ
      where ProofTools.Explore.ProofSystem.SoundT :=
        fun (S : ProofTools.Explore.ProofSystem) (T : S.Judg → Sort u) =>
          (m : S.Move) → (j : S.Judg) → (ps : List S.Judg) → S.step m j = Except.ok ps → ProofTools.Explore.Each T ps → T j

    theorem PiDILL.famToDer : FamToDer
      where PiDILL.FamToDer :=
        ∀ (j : PJ) (a : Typ j), Nonempty (ProofTools.Explore.Der S j)

*Lean:* [`PiDILL.step_sound`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Move.lean#L327-L447) · PROVED · axioms: `Quot.sound`, `propext`; [`PiDILL.famToDer`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Move.lean#L760-L761) · PROVED · axioms: `Quot.sound`, `propext`

On top of `step` the library gives the tactic `pimove` (a move at a time
in the editor, with queries that list what applies, and refusals that
say why), `#walk` to look at a derivation node by node, and two
certificates of a derivation that the kernel checks with no tactic (a
tree of moves, and a script). Part III uses them.

**The run.** [`reducts`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Run.lean#L242-L248 "PiDILL.reducts") lists reducts of a
process: it brings the process to a standard form
`(νn⃗)(G₁ ∣ … ∣ Gₖ)` and tries every pair of threads against the
reduction rules. [`run`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Run.lean#L268-L274 "PiDILL.run") `n P` follows the first reduct,
at most `n` steps. Every reduct listed is one (R1), and with G3 a run
from a typed process stays typed (R3):

<!-- lean: PiDILL.reducts_sound PiDILL.typedRun -->

    theorem PiDILL.reducts_sound {P Q : Proc} (h : Q ∈ reducts P) : P ⟶ Q

    theorem PiDILL.typedRun {Γ Δ : List Hyp} {P : Proc} {z : Name} {C : DILL.Form} (t : Nonempty (Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C)))
      (n : Nat) (Q : Proc) : Q ∈ run n P → Nonempty (Typ (Γ ⨾ Δ ⊢ Q ∷ z ⦂ C))

*Lean:* [`PiDILL.reducts_sound`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Run.lean#L250-L264) · PROVED · axioms: `Quot.sound`, `propext`; [`PiDILL.typedRun`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/TypedRun.lean#L14-L18) · PROVED · axioms: `Quot.sound`, `propext`

The function is not complete: it moves a restriction out of a parallel
composition only where scope extrusion allows it as the process stands,
with no renaming of bound names, and lists nothing where it does not
(section 19 has the example).

<!-- lean: PiDILL.not_reducts_complete paraphrase -->

    R4: for every reduction P ⟶ Q, some Q′ in reducts P has Q′ ≡ Q        REFUTED

*Lean, in paraphrase:* [`PiDILL.not_reducts_complete`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Run.lean#L337-L349) · PROVED · axioms: `Quot.sound`, `propext`

The PROVED in that caption is of the negation, at
[`incompleteWitness`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Run.lean#L331-L335 "PiDILL.incompleteWitness").

**The tests.** Each move is tested where it applies and where it is
refused; every refusal message is pinned; the source's typings are built
again by the tactic and compared, by `rfl`, with the terms of
`Source.lean` (`PiDILL/MoveTest.lean`); the runs of the source's systems
are pinned (`PiDILL/RunTest.lean`); every claim of this page is pinned
in `PiDILL/TutorialTest.lean`.

## 9. Deciding `≡` (G8)

`≡ₛ` is decided, and certified both ways, in the shape of the library
LeanCertify: an untrusted, fast *producer* finds an answer with a
certificate; a *checker*, proved sound, checks the certificate in the
kernel.

**G8c, the decider.** Each process is put in a *nameless* form, with
every bound name replaced by its position among the binders above it (de
Bruijn indices), so that α-equivalence becomes equality; restrictions are
pulled out at each level, `0` and unused restrictions dropped; and two
normal forms are compared level by level, up to a permutation of the
level's binders and threads, by an exhaustive search. The function
[`scongB`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/CongDecide.lean#L22-L24 "PiDILL.scongB") is proved to answer `true` exactly when the
processes are congruent:

<!-- lean: PiDILL.scongDecider -->

    def PiDILL.scongDecider : SCongDecider
      where PiDILL.SCongDecider :=
        { f : Proc → Proc → Bool // ∀ (P Q : Proc), f P Q = true ↔ P ≡ₛ Q }

*Lean:* [`PiDILL.scongDecider`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/CongDecide.lean#L29-L30) · PROVED · axioms: `Quot.sound`, `propext`

**G8a, a certifier for `≡`.** A certificate is a term of
[`SCc`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Cong.lean#L25-L67 "PiDILL.SCc"), a proof of `≡ₛ` written as data, one step per
clause of the definition; its checker is
[`SCc.check`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Cong.lean#L82-L112 "PiDILL.SCc.check"). It is sound, and complete as a
format: every true congruence has a certificate.

<!-- lean: PiDILL.scongCertifier PiDILL.cd_scongCertifier_complete -->

    def PiDILL.scongCertifier : SCongCertifier
      where PiDILL.SCongCertifier :=
        Certify.Certifier SCongSpec SCc SCongHolds

    theorem PiDILL.cd_scongCertifier_complete : SCongCertifierComplete scongCertifier
      where PiDILL.SCongCertifierComplete :=
        fun (K : SCongCertifier) => ∀ (s : SCongSpec), SCongHolds s → ∃ (c : SCc), K.check s c = true

*Lean:* [`PiDILL.scongCertifier`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/SCCertifier.lean#L37-L40) · PROVED · axioms: `Quot.sound`, `propext`; [`PiDILL.cd_scongCertifier_complete`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/SCCertifier.lean#L45-L49) · PROVED · axioms: `Quot.sound`, `propext`

**G8b, a certifier against `≡`.** A refutation names a reason: a name
free on one side only, a different number of prefixes of one kind at one
depth (both invariants of `≡ₛ`, cheap to check), or the decider's `false`,
which makes it complete.

<!-- lean: PiDILL.scongRefuter PiDILL.cd_scongRefuter_complete -->

    def PiDILL.scongRefuter : SCongRefuter SCr
      where PiDILL.SCongRefuter :=
        fun (R : Type) => Certify.Certifier SCongSpec R fun (s : SCongSpec) => ¬SCongHolds s

    theorem PiDILL.cd_scongRefuter_complete (s : SCongSpec) (h : ¬SCongHolds s) : scongRefuter.check s SCr.nf = true

*Lean:* [`PiDILL.scongRefuter`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/SCCertifier.lean#L164-L167) · PROVED · axioms: `Quot.sound`, `propext`; [`PiDILL.cd_scongRefuter_complete`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/SCCertifier.lean#L169-L175) · PROVED · axioms: `Quot.sound`, `propext`

**Two times.** The work is split as LeanCertify intends. *At the first
time*, a compiled runner, `pidillcong` (`PiDILL/CongRun.lean`, built by
`lake build pidillcong`), answers each question at once with its
certificate or its reason against, and keeps them in a file
(`PiDILL/SCFound.tsv`). An answer at that stage is **found**: computed by
untrusted code, not yet checked. *At the second time*, a script
(`PiDILL/SCFacts.py`) writes a Lean file of facts (`PiDILL/SCFacts.lean`)
whose build has the kernel check the kept certificates in chunks; only
then is a congruence PROVED or a non-congruence REFUTED. On the corpus
of 17 pairs (the screens of the brief, and the congruences written by
hand in the source's typings), measured by the agent that wrote G8:
finding took microseconds to about a millisecond a pair, compiled; the
facts file builds in about 1.8 s; 13 congruences PROVED, 4 REFUTED, none
left at found. The tactic `scong` does both times at once, inside a
proof: it runs the producer while the file is elaborated, and closes a
goal `P ≡ₛ Q` with the certificate it finds, checked by the kernel.

**The finding that was not expected** (`campaign/method-notes.md`,
note 8). The kernel checked a found `SCc` certificate 1 to 7 times *more
slowly* than it ran the proved decider on the same pair (the largest,
206 steps: 68 ms against 9 ms), because every step of an `SCc` carries
whole processes, which the checker rebuilds and compares at each step of
transitivity. So for `≡ₛ` at these sizes the proved decider, run in the
kernel (`decide +kernel`), is the quicker way to a kernel-checked answer;
a certificate pays only where the search it replaces is costly, and this
one is cheap. A certificate that named only the matching found by the
search, level by level, would be checked in one pass; that is not built.

# Part III. Hands-on

## 10. Before you start

    (cd ~/Lean/Sources/proof-tools && git pull --ff-only)
    (cd ~/Lean/Sources/proof-tools/calculi/DILL && lake build PiDILL.Tactic PiDILL.Run PiDILL.SCTactic)

The exercises are in
[`Play/PiDILL.lean`](https://github.com/fairflow/proof-tools/blob/main/calculi/DILL/Play/PiDILL.lean)
(in no library: open it in the editor, with the infoview). A file of
your own that types a judgment starts

    import PiDILL.Tactic
    import PiDILL.Source
    open ProofTools ProofTools.Explore DILL PiDILL PiDILL.Letters

## 11. The judgment, in Lean

A judgment `Γ; Δ ⊢ P :: z:C` is typed `Γ ⨾ Δ ⊢ P ∷ z ⦂ C` (`⨾` is
U+2A3E, `∷` U+2237, `⦂` U+2982), each zone a list of pairs `(x, A)`. The
processes are `.nil`, `.par P Q` (or `P ∣ Q`), `.nu y P`, `.out x y P`,
`.inp x y P`, `.rep x y P`, `.inl x P`, `.inr x P`, `.case x P Q`; the
types `𝟏`, `A ⊗ B`, `A ⊸ B`, `A & B`, `A ⊕ B`, `!A` (write `(!A)` where
an operator follows). Names are numbers; the tactic shows them, and
writes them in the lines it offers, as the letters `a` to `z` of
`PiDILL.Letters`. The source's example of p. 9, with `N = I = 1` as the
source sets them, has the names `s = a`, `tea = b`, `cc = c`, `r = d`,
`pn = e`, `cn = f`, `rc = g`, and `j` for the anonymous channel `−`.

The example is a shop. `ServerProto ≜ N ⊸ I ⊸ (N ⊗ 1)`: the server
receives a product name and a card number on `s` and sends a receipt;
the client does the other half. The client's judgment, and the server's,
as the tactic shows them:

    ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0 :: j:1
    ·; · ⊢ a(e).a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊸ (1 ⊗ 1))

Note the direction: the server *provides* `s:ServerProto`; the client
*uses* it, as a linear hypothesis, and provides only the trivial session
`−:1`.

## 12. The moves

A move names a rule by what the judgment cannot give: the hypothesis it
acts on, the type, and for the three rules that divide the linear zone
the part that goes to the first premise. The names a process binds are
read off the process. A move whose process has the wrong form is
refused.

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
| `equiv Q c` | `Γ; Δ ⊢ P :: T` | `Γ; Δ ⊢ Q :: T`, with `c` a certificate of `Q ≡ P` (section 15) |

The sent name `y` of T⊗R, T⊸L and Tcopy, and the cut name of the two
cuts, must be fresh: not a name of the conclusion.

## 13. The server, a move at a time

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
(section 15). After the two T1L the attempt is, as `pimove where` draws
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

Read it as a proof of DILL from the root up: ⊸R twice, 1L twice, ⊗R with
two 1R; and as a program: receive twice, send once, stop.

## 14. The client, and its first refusal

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
section 14. Then T⊸L twice, each time `[]` to the premise that provides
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
(after T⊗L receives `d`) `1`. This is session fidelity seen from the
inside: each step consumes one step of the protocol.

## 15. The `equiv` move, its certificates, and the decider

The move `equiv Q c` carries a proof of `Q ≡ₛ P` as data, a certificate
`SCc` (section 9). `SCc.check` computes the pair `(Q, P)` a certificate
proves, deciding the side conditions where it meets them, or nothing; the
move applies when the pair is `(Q, the judgment's process)`, and the
kernel evaluates the check. The certificates are exactly the proofs of
`≡ₛ`:

<!-- lean: PiDILL.SCc.check_sound PiDILL.SCc.complete -->

    theorem PiDILL.SCc.check_sound {c : SCc} {P Q : Proc} : c.check = some (P, Q) → P ≡ₛ Q

    theorem PiDILL.SCc.complete {P Q : Proc} (h : P ≡ₛ Q) : ∃ (c : SCc), c.check = some (P, Q)

*Lean:* [`PiDILL.SCc.check_sound`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Cong.lean#L132-L221) · PROVED · axioms: `Quot.sound`, `propext`; [`PiDILL.SCc.complete`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Cong.lean#L253-L277) · PROVED · axioms: `Quot.sound`, `propext`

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
write; exercise C1 needs two, which `Play/PiDILL.lean` defines.

**The decider at the keyboard.** `#eval scongB P Q` answers a question
of `≡` at once: `true` for `(νb)a⟨b⟩.0` against `(νc)a⟨c⟩.0` (binders
matched up to renaming); `false` for `a(b).b⟨b⟩.0` against `a(b).a⟨b⟩.0`
(the subject is bound in one only); `true` for scope extrusion with
commutation, `(νb)(a⟨b⟩.0 ∣ c(d).0)` against `c(d).0 ∣ (νe)a⟨e⟩.0`. A goal `P ≡ₛ Q` between closed processes
is closed by `decide +kernel` (the proved decider, run by the kernel) or
by `scong` (a certificate found by the compiled producer, checked by the
kernel); `scong` on the client's congruence closes it with a certificate
nobody wrote. On a false one `scong` says why:

    error: scong: not structurally congruent, the producer refutes it: PiDILL.SCr.nf

## 16. What a refusal says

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

## 17. The system, and a walk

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

## 18. Out of the explorer: the typing, and DILL

[`famOfDer`](https://github.com/fairflow/proof-tools/blob/a1f4f8e/calculi/DILL/PiDILL/Move.lean#L449-L450 "PiDILL.famOfDer") carries a derivation of the explorer to
a typing, a term of `Typ`: it is S1 applied at each node. For the three
derivations above it gives, by `rfl`, the terms written with the
constructors of `Typ` in
[`PiDILL/Source.lean`](https://github.com/fairflow/proof-tools/blob/main/calculi/DILL/PiDILL/Source.lean):
`famOfDer server = Source.server`, and so for `client` and `system`.

Erased (section 6), the server's and the client's judgments are the DILL
sequents

    · ; · ⟹ 1 ⊸ (1 ⊸ (1 ⊗ 1))
    · ; 1 ⊸ (1 ⊸ (1 ⊗ 1)) ⟹ 1

and the erasure of `system`, rule by rule from the root, is a derivation
of `· ; · ⟹ 1` of height 7 with one cut:

    cut(⊸R(⊸R(1L(1L(⊗R(1R, 1R))))), ⊸L(1R, ⊸L(1R, ⊗L(1L(1L(1R))))))

The cut is the composition of server and client. By CPT Thm 4.1, each
communication of section 19 is a principal reduction of a cut of this
derivation (that correspondence, G5, is not stated in Lean here).

## 19. Running the system

The system of section 17, run with `run 10`:

    (νa)(a(e).a(f).(νg)a⟨g⟩.0 ∣ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0)
    (νa)(νb)((νc)a⟨c⟩.a(d).0 ∣ (a(f).(νg)a⟨g⟩.0 ∣ 0))
    (νa)(νb)(νc)(a(d).0 ∣ ((νg)a⟨g⟩.0 ∣ 0))
    (νa)(νb)(νc)(νg)(0 ∣ (0 ∣ 0))

three communications on `s`: the product name, the card, the receipt;
then nothing. Every process of the run is typed at the system's
judgment, by `typedRun` applied to `famOfDer system` (G3, in
`TutorialTest.lean`, section 19).

The function is not complete. At `incompleteWitness`,

    (νb)a⟨b⟩.0 ∣ a(c).b⟨b⟩.0

the restriction on `b` must be renamed before it can move over the
receiver, in which `b` is free; the process reduces, but `reducts` lists
nothing (`reducts incompleteWitness = []`, by `decide +kernel`).

# Part IV. A protocol of the literature

## 20. The Two-Buyer protocol (G9): in progress

*This section is a placeholder: G9 is being written now, in
`PiDILL/TwoBuyer*.lean` and `Play/TwoBuyer.lean`, and the section will
be filled when it lands.*

The Two-Buyer protocol [HYC08, §2] is the standard example of the
session-types literature: Buyer1 sends a book title to Seller; Seller
sends a quote to both buyers; Buyer1 tells Buyer2 how much it will
contribute; Buyer2 then either accepts, sending an address to Seller and
receiving a delivery date, or quits. The section will show:

* the protocol's sessions as πDILL types, and the three parties as
  processes, with what base πDILL cannot say and the choice made for it:
  no data (a title, a price, an address is a channel of type `1`; a
  decision that depends on a value becomes a branch `⊕`/`&`), and no
  cycle of sessions;
* **why the three parties cannot all talk to each other directly**: the
  sessions Seller–Buyer1, Seller–Buyer2, Buyer1–Buyer2 form a cycle,
  which composition by cut cannot type (section 4); the rendering is a
  tree, with Buyer1 *delegating* its session (sending a channel over a
  channel, by `⊗`) or a mediator;
* the system typed with `pimove`, its `≡` questions answered by `scong`
  and the runner `pidillcong`;
* from G3 and G4, the properties the literature claims for it: session
  fidelity (every reduct typed) and deadlock freedom (every live reduct
  reduces), and the runs of the two branches, accept and quit.

# Part V. Exercises

The exercises are in
[`Play/PiDILL.lean`](https://github.com/fairflow/proof-tools/blob/main/calculi/DILL/Play/PiDILL.lean),
each with its first move written; the solutions are in
`PiDILL/TutorialTest.lean`, section 21, and are not on this page.

| grade | what it asks |
|---|---|
| ★ | a move or two; reading a rule |
| ★★ | a typing of a few lines, perhaps one `≡` |
| ★★★ | a typing that wants an idea |
| ★★★★ | a proof in Lean, from the theorems |

* **A ★** A1 `·; a:1 ⊢ 0 :: j:1` (using up a hypothesis); A2 receiving,
  `·; · ⊢ a(b).0 :: a:1 ⊸ 1`; A3 sending,
  `·; · ⊢ (νb)a⟨b⟩.(0 ∣ 0) :: a:1 ⊗ 1`; A4 why `·; a:1 ⊗ 1 ⊢ 0 :: j:1`
  is not typable.
* **B ★★** B1 offering a choice; B2 making one (and the `≡` it needs);
  B3 the client, the server and the system of sections 13–17; B4 the same
  with a second operation (`ServerProto2`, CPT p. 11); B5 the client that
  asks for a quote, and its system (p. 12); B6 a process that uses two
  sessions at once (p. 9).
* **C ★★★** C1 a shared, replicated server with two clients (p. 13),
  which needs two certificates and a cut on a fresh channel; C2 a
  forwarder at `1 ⊗ 1`, the identity process of G2; C3 three questions
  of `≡`, to predict and then settle with the decider and `scong`.
* **D ★★★★** D1 every process of a run of B5's system is typed, from
  G3; D2 B4's system can make a step, from G4.

For B5 the first query answers

    pimove: at goal 0, 1 move applies; no move is made. Try these:
      [apply] pimove withL₂ a (𝟏 ⊸ (𝟏 ⊸ (𝟏 ⊗ 𝟏))) (𝟏 ⊸ (𝟏 ⊗ 𝟏))

The selection `inr` picks the second operation of the server's offer.
