# πDILL: the closing page

Written 2026-11-28 20:48 GMT (from the clock). The Lean as of commit `7b90aff` on `main`
of `fairflow/proof-tools`.
To build: `(cd ~/Lean/Sources/proof-tools/calculi/DILL && lake build PiDILL)`

## 1. What was adopted, proved, and runs

πDILL, the session-typed synchronous π-calculus of Caires, Pfenning and
Toninho, *Linear logic propositions as session types*, MSCS 2016 (the
authors' copy, cited CPT): the 17 typing rules of Fig. 2 and the prose's
typing modulo `≡`, as one family `Typ` into `Type`, on the Lean DILL of
`calculi/DILL/`. Processes, `≡α`, `≡` and `⟶` are CPT Defs 2.1–2.3.

**The goals.** Every PROVED statement below is checked by the kernel,
with no `sorry`, within `[propext, Quot.sound]` (`#axioms_within_file`
in every theory file; `#print axioms` on the main theorems).

    ∀ j, Typ j → ∀ n ∈ j.proc.fn, n ∈ j.names            (S0, fnDeclared, Basic.lean)
    ∀ j, Nonempty (Typ j) → Valid j.seq                   (G1a, soundness, Results.lean)
    a DILL derivation with no init, ⊤R, 0L is the erasure of a typing
                                                          (G1b, extraction, Identity.lean)
    a derivable DILL sequent of session types is typable  (G1c, completeness, Completeness.lean)
    Γ; x:A ⊢ P :: y:A, cut-free, fn P ⊆ {x, y}, A a session type
                                                          (G2, identity, Identity.lean)
    Nonempty (Typ (Γ⨾Δ ⊢ P ∷ z⦂C)) → P ⟶ Q → Nonempty (Typ (Γ⨾Δ ⊢ Q ∷ z⦂C))
                                                          (G3, subjectReduction, Continuation.lean)
    Nonempty (Typ (·⨾· ⊢ P ∷ x⦂1)) → Live P → ∃ Q, P ⟶ Q (G4, progress, Progress.lean)
    PROVED, within [propext, Quot.sound]

G1b and G2 are functions the kernel runs (`decide +kernel` on instances).
G3 and G4 follow the source's route: the transition system of Fig. 1,
both halves of Prop. 2.5, Lemma A.1 in the parts needed, Lemmas
A.2–A.10, Thm A.1, Lemma 4.3 / A.11 (about 6400 lines, by an agent).
Each was built again by the operator with the whole library; G3 was
also checked independently by the directing session in a fresh
worktree at `7020b2a` (it compiled from nothing, its axioms are as
above, and the converse statement is refused).

**OPEN**:
* G7, termination (Pérez, Caires, Pfenning, Toninho, ESOP 2012, Thm 4.17,
  read from its source today): stated, read back, screened; not
  attempted (a logical predicate on types; the plan expected it OPEN).
* G5, G6 (CPT Thms 4.1, 4.3): not stated. They need the conversions of
  Figs 4–7 transcribed first (`decisions.md`, 20:35).

**REFUTED**:
* G2′, the source's "exactly the free names x, y" at `A = 1`
  (`not_identityExactAtOne`): a channel of type `1` never occurs free in
  a typed process; G2 says "among" instead.
* R4, completeness of the one-step function (`not_reducts_complete`,
  `Run.lean`), at `(νa)x⟨a⟩.0 ∣ x(z).a⟨a⟩.0`.

**Runs** (level 1): `reducts : Proc → List Proc` (`Run.lean`), every
listed process a reduct (R1, PROVED); a run is a chain of reductions
(R2); a run from a typed process stays typed (`typedRun`, from G3). The
kernel runs the system of p. 9 to its end in three communications, and
the replicated server with one client in four reductions to the server
alone. Not complete (R4): a restriction that must be renamed before it
moves is not followed. Type checking is by the explorer, one move at a
time; no type-checking procedure was written.

**Explore**: 18 moves and the tactic `pimove`; S1 (`step_sound`) and S2
(`famToDer`: `step` refuses no instance of a rule) PROVED; the `≡` move
carries a certificate (`SCc`, `Cong.lean`), checked by a function proved
sound and complete for `≡`. The tutorial page
[`PiDILL/tutorial.md`](https://github.com/fairflow/proof-tools/blob/main/calculi/DILL/PiDILL/tutorial.md), every output pinned.

**After the page, the same evening (G8, at the reviewer's word)**:
structural congruence is decided and certified, in the shape of
lean-certify. `scongDecider : SCongDecider`
(`scongB P Q = true ↔ P ≡ₛ Q`, `CongDecide.lean`); a certifier for `≡`
over `SCc` certificates and one against it, both PROVED with the
measures of `statements.md`; an untrusted compiled producer and runner
(`pidillcong`), whose 17 answers were then certified by the kernel from
a generated file in chunks. One finding: for `≡ₛ`, checking a found
certificate in the kernel was slower than running the proved decider
there (method note 8).

## 2. What to read

No tool checks that these say what the source means.

| definition | file, lines | length | the source's item |
|---|---|---|---|
| processes, `fn`, `bn`, renaming, swapping | `Proc.lean` 22–101 | 80 | Def. 2.1, p. 4 |
| `≡α` (ours: the source names it only) | `Proc.lean` 111–132 | 22 | p. 4, U3 |
| `≡`, `⟶` | `Proc.lean` 136–187 | 52 | Defs 2.2, 2.3 |
| judgments, `names` | `Typing.lean` 42–59 | 18 | p. 6 |
| the family `Typ` (with `rule-table.md` beside Fig. 2) | `Typing.lean` 63–160 | 98 | Fig. 2, p. 14; p. 6 |
| the statements, and `isSession`, `Live`, `nus` | `Statements.lean` 17–145 | 129 | as each says |
| `step` (S1, S2 tie it to `Typ`) | `Move.lean` 74–300 | 227 | — |

Total: about 630 lines. `Valid` is the Lean DILL's, reached through
`Typ.erase` (`Erase.lean`, 50 lines).

## 3. The checks of meaning

| check | run? | what it found |
|---|---|---|
| `#rules` and `#slime`, beside the figure | yes (`Audit.lean`) | 18 rules; one computed index (T!L's `P{x/u}`), repaired (D2) |
| the source's worked typings (7), as terms and by the tactic | yes | all typed; built again with `pimove`, equal by `rfl`; the exercises add `SharSys`, `QClntBody`, `QSimple`, p. 11's protocol |
| the second transcription, by a cold reader | yes | 17 of 17 agree; its remarks became W4–W7, U5–U7 and S0 |
| the reading back of the statements | yes (S0 to G4; G7 separately) | all agree; G2′ found false by the reader unprompted |
| soundness and completeness first | yes | G1a, G1c PROVED |
| S2: `step` refuses no instance of a rule | PROVED | — |

Errors of transcription found: one (the computed index of T!L, by
`#slime`). Misprints of the source found: W1–W3, W6, W7 (`rule-table.md`).
What these checks do not show: the definition of `≡α` (U3) and the
reading of T!L's substitution (U2) are ours; they were read back, not
compared with a definition of the source, which gives none.

## 4. The decisions

| decided | not taken | cost to reverse | doubt |
|---|---|---|---|
| CPT, the authors' copy; Fig. 2 with typing modulo `≡` | CP10 alone | the campaign | none |
| named syntax, `≡α` by swapping (U1–U3) | de Bruijn, locally nameless | a stage | the binding lemmas were the bulk of G3 |
| typing modulo `≡` as an 18th constructor | `∃ Q ≡ P` | a stage | none: G3's `equiv` case needs no inversion |
| no import of CSlib; an `LTS` of our own (`related-lean.md`) | importing CSlib's | a stage | none for now |
| `reducts` without renaming (level 1) | renaming to fresh names | none | R4 |
| G5, G6 not stated | stating them without Figs 4–7 | a campaign | — |

Divergences from the source (`rule-table.md`): W1–W7 (the source's
misprints and its prose against its figure), U2–U7 (where it is silent),
D1–D4 (of representation). Those that change what a statement says: G2 says
"among" where the source says "exactly" (G2′ REFUTED); G4 reads "a
composition of replicated servers" as "not live".

Exceptions to the axiom policy: none.

## 5. The reviewer's

* **Only the reviewer may**: tell the source's authors of the misprints
  W1–W3, W6, W7 and of G2′; tell CSlib that its linear logic lacks the
  cut elimination this repository has (`related-lean.md`). Nothing else
  arose.
* **To try, at any time**: the exercises (`Play/PiDILL.lean`) and the
  tutorial page (`PiDILL/tutorial.md`). Every exercise was run by script
  in the tests; no person has typed them.
* **To fill, if the method is to be costed**: the columns of
  `cost-log.md` the operator cannot know.
* **Words of the reviewer during the campaign**: 5, all commands, one
  of them also a correction to the method (`decisions.md`); no stop.
* **Next, at the reviewer's word of 20:40**: G8, a decision procedure
  for `≡` by a normal form, the method (not code) taken from one of the
  reviewer's own repositories, which is not public; G9, a protocol of the
  literature in πDILL, the Two-Buyer protocol in binary form with
  delegation first. Base πDILL has no recursion and no data, which most
  protocols in use need: each would be a campaign of its own.

## 6. Cost, and the method

From the command (16:24 GMT) to this page (20:48 GMT): 4 h 24 min, of
which about 1 h 40 min (17:08 to 18:50) went to the reviewer's
toolchain plan, not to the campaign. No stop; one session, whose
context was compacted once; six agents. Lean: 12 104 lines in
`calculi/DILL/PiDILL/` and `Play/PiDILL.lean`, about 10 400 of them by
agents (`cost-log.md`).

Findings about the library (none was changed): none new.

Changes proposed to the skill (`method-notes.md`): notes 1–7, among
them: an extension living in its parent calculus's package (1); a
check of CSlib and the reviewer's repositories before every campaign
(5); a notation that is already core Lean's (6, `∣`); a prefix for each
agent's auxiliary lemmas when two write in one namespace (7).
