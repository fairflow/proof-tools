# πDILL: brief 1-5, the explorer (Adopt, steps 5 to 8)

To an agent of the campaign, from its operator, 2026-11-28 (the time of
its commit).

## The task

Make πDILL a proof system of the library's explorer
(`ProofTools.Explore`), as the Lean DILL of this package already is.
Model every file on DILL's own: `calculi/DILL/DILL/Proof.lean` (moves,
`Move.rule`, `step`, `step_sound` S1, `famToDer` S2), `DILL/Tactic.lean`
(how judgments and moves are shown, `candidates`, `Explorable`,
`declare_move_tactic`), `DILL/Test.lean` (tests with pinned messages),
`Play/DILL.lean` (the exercises, in no library). The procedure is
`.claude/skills/calculus-campaign/reference/explore.md` §§2–10 at the
root of this repository (read §§2–4 and §10), and the compiled template
`.claude/skills/calculus-campaign/templates/Instance.lean.txt`.

Read first: `PiDILL/Proc.lean`, `PiDILL/Typing.lean` (the family `Typ`,
18 constructors), `PiDILL/Source.lean` (the source's typings as terms:
your first tests), `campaign/rule-table.md`.

## Files

Write only these new files:

* `calculi/DILL/PiDILL/Perm.lean` (theory): `DILL/Perm.lean`'s counting
  decision of `List.Perm`, `sub`, `subAll`, `perm_cons_erase`, made
  generic over a type with `DecidableEq` (here `Hyp = Name × Form`), if
  DILL's are not usable as they stand.
* `calculi/DILL/PiDILL/Cong.lean` (theory): certificates of structural
  congruence (below).
* `calculi/DILL/PiDILL/Move.lean` (theory): `Move`, `Move.rule`, `step`,
  `S`, `step_of`, `step_ok`, `step_sound : S.SoundT Typ` (S1),
  `famOfDer`, and S2 `famToDer : ∀ j, Typ j → Nonempty (Der S j)`.
* `calculi/DILL/PiDILL/Tactic.lean` (code, no bound): the display in the
  source's notation `Γ; Δ ⊢ P :: z:C` (names as letters where a test
  chooses them is optional), `candidates`, `Explorable`, the tactic
  (call it `pimove`).
* `calculi/DILL/PiDILL/MoveTest.lean` (tests): each rule where it
  applies and where it refuses; the source's typings of `Source.lean`
  built with `pimove` and mapped out (`famOfDer d = <the term>` by `rfl`
  where it goes through, else the erasure compared); refusals with
  their messages pinned by `#guard_msgs`; a query; `#walk`; the
  certificates (tree and script) and corrupted ones rejected by
  `decide +kernel`, as `DILL/Test.lean` does.
* `calculi/DILL/Play/PiDILL.lean`: the exercises, in no library (check
  it with `lake env lean Play/PiDILL.lean`): the source's examples of
  `campaign/plan.md` Q4, each left for the reader with its first move.

Each theory file ends with `#axioms_within_file [propext, Quot.sound]`.
Change no other file (not the lakefile: its glob `PiDILL.+` already
takes your modules; not `PiDILL.lean`-style root files; not any
campaign document).

## Design, which you may better

**A move names a rule by its data**: what the family's constructor
takes explicitly and the judgment cannot give. A suggestion:

    oneL x | oneR | tensorL x A B | tensorR A B Δ | lolliL x A B Δ | lolliR A B
    | cut A Δ | cutU A | copy A | bangL x u A | bangR A | plusL x A B
    | withL₂ x A B | withR A B | withL₁ x A B | plusR₁ A B | plusR₂ A B
    | equiv Q c

The names bound by the process (`y` of `x(y).P`, the cut name) are read
off the judgment's process; a move whose process has the wrong form is
refused with a message that says so. Every move but `equiv` checks the
rule's `Nodup` of the conclusion's names, and its `fr` where it has one
(`decide` on `List Nat` membership and `Nodup`: check these stay within
the bound). A zone divided between two premises is named by the part for
the first, as DILL's `tensorR A B Δ` does; the rest is `sub`. A left rule
takes `(x, A)` out by `List.erase`. **T!L**: the family's process is
`P' = P.rename x u`; the move `bangL x u A` can compute the premise's
process as `j.proc.rename u x` and check that renaming it back gives
`j.proc` and that `x ∉ P.bn`, or carry `P`; your choice.

**`equiv Q c`: a certificate of `Q ≡ₛ j.proc`.** `≡ₛ` is not decided
here, so the move carries its proof as data: an inductive type of
certificates with one constructor for each clause of `SCong` and of the
three renaming axioms of `Alpha` (`nu_rn`, `inp_rn`, `rep_rn`; their
closure is `SCong`'s own), and

    SCc.check : SCc → Option (Proc × Proc)
    theorem SCc.check_sound : c.check = some (P, Q) → P ≡ₛ Q
    theorem SCc.complete : P ≡ₛ Q → ∃ c, c.check = some (P, Q)

(the second for S2). Side conditions (`x ∉ P.fn`) checked by `decide`.
Optional, if time allows: a helper in `Tactic.lean` that finds a
certificate for the common cases (`P ∣ 0`, commutation, `ν` over a
process that does not have the name free).

**S2 with permutations**: as `famToDer_perm` in `DILL/Proof.lean`, by
induction on the typing, for every permutation of the linear zone (the
move's premises equal the rule's up to a permutation of `Δ`; `Nodup` of
the names is kept by a permutation).

**`step` must run in the kernel**: structural recursion only;
`DecidableEq` from `deriving`; try early that one step on a small
judgment reduces with `decide +kernel` (stated through
`Except.toOption`, explore.md §3). `DILL/Proof.lean` has a second form
of the rule written for speed (`ruleF`) and a lemma that the two agree:
needed only if the kernel is slow.

## The rules

* No `sorry`, no `native_decide`, no new axioms. `Classical.choice` is
  outside the bound (core's `List.Perm` decision uses it); check with
  `#axioms_within_file`, and `#choice_path` where it enters.
* A function on the family is stated over a variable index `{j : PJ}`.
* **Build by target only**:
  `(cd calculi/DILL && lake build PiDILL.Move)` and so on. Another agent
  is writing other files of this folder at the same time (subject
  reduction: `PiDILL/Equivariance.lean`, `LTS.lean`, `Harmony.lean`,
  `SubjectReduction.lean`); do not touch or build them.
* **The machine is shared** (48 GB, 14 cores, other sessions, an
  editor). Before each build look:
  `echo "lean $(pgrep -x lean | wc -l)"; memory_pressure | tail -1`.
  Hold back if free memory is under 30% or three or more builds are
  running; wait a few minutes and look again. Run any exploratory
  evaluation under `lake env lean -M 4000 <file>`.
* Every message pinned in a test is pasted from Lean's output after
  reading it, not typed from expectation (three pins typed from
  expectation were each wrong in an earlier campaign).
* Commit nothing; push nothing. Report: the files, S1 and S2 (PROVED or
  not), the tests and what they show, the axioms printed, what is left.
