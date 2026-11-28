# πDILL: campaign folder

The status board. The session-typed π-calculus πDILL of Caires,
Pfenning and Toninho (MSCS 2016), built on the Lean DILL of
`calculi/DILL/`. The target, the place of the files and the rules of
the project: [decisions.md](decisions.md), the first entry.

Operator: the owner session of `calculi/DILL/` (Claude Opus 5.5), under
the skill `calculus-campaign` at `919342e`.

Waiting on the reviewer: nothing. Closed with [report.md](report.md), 2026-11-28; then G8 (an algorithmic `≡`, at the reviewer's "start G8 NOW", [brief-2-3.md](brief-2-3.md)): G8a, G8b, G8c PROVED by 21:42 GMT, with the compiled runner `pidillcong` and a file of 17 facts checked in chunks; G9 (the Two-Buyer protocol, [brief-2-4.md](brief-2-4.md)) typed, run and proved by 22:21 GMT, fidelity and deadlock freedom from G3 and G4, the cyclic version's untypability OPEN, and the tutorial rewritten for a reader new to the subject (22:15 GMT, 16 pins hold; its section on G9 kept for when G9 lands); next and G9 (a protocol of the literature), at the reviewer's word of 20:40 (`decisions.md`).

## Status

| stage | state | the checks | where |
|---|---|---|---|
| 0. Survey | done (16:24 to 16:31 GMT, 2026-11-28) | the encoding screened in scratch (16:26): `deriving` for processes and judgments, a fragment of the family and its erasure to DILL, structural and within the bound | [plan.md](plan.md), [skeleton.md](skeleton.md), [decisions.md](decisions.md) |
| 1. Adopt | steps 1–4 done (16:31 to 16:38 GMT); the second transcription compared, 17 of 17 agree, its remarks entered (W4–W7, U5–U7, S0); steps 5–8 done by an agent ([brief-1-5.md](brief-1-5.md), 18:56 to 19:24 GMT), built again by the operator: 18 moves, S1 and S2 PROVED, the seven typings of `Source.lean` built with `pimove` and mapped out by `rfl`, 60 refusal messages pinned, tree and script certificates checked by the kernel and five corrupted ones rejected; the exercises file `Play/PiDILL.lean` (the source's p. 11–13 examples, `SharSys` among them) | `#rules`: 18 rules (Fig. 2's 17 and `equiv`); `#slime`: one computed index found and repaired, then none; the source's typings as terms: client, server, their cut, a replicated server with one client | [rule-table.md](rule-table.md), `PiDILL/Proc.lean`, `PiDILL/Typing.lean`, `PiDILL/Erase.lean`, `PiDILL/Source.lean`, `PiDILL/Audit.lean`, `PiDILL/Move.lean`, `PiDILL/Cong.lean`, `PiDILL/Tactic.lean`, `PiDILL/MoveTest.lean`, `Play/PiDILL.lean` |
| 2. Prove | statements written (S0, G1a–c, G2, G2′, G3, G4); S0, G1a, G1b, G1c, G2, G3, G4 PROVED, G2′ REFUTED, G7 OPEN, G5 and G6 not stated; G1c proved by the operator (`PiDILL/Completeness.lean`, 19:02 GMT); read back by a cold reader, all agree (G2′ found false by the reader, as expected); S0, G2′, G2, G1b proved by an agent ([brief-2-1.md](brief-2-1.md)), built again by the operator; G3 and G4 PROVED by an agent ([brief-2-2.md](brief-2-2.md), 18:53 to 20:47 GMT) along the source's route, built again by the operator with the whole library; G7 (termination) stated from ESOP 2012 and read back | screened on the source's typings | [statements.md](statements.md), `PiDILL/Statements.lean`, `PiDILL/Results.lean`, `PiDILL/Basic.lean`, `PiDILL/Identity.lean` |
| 3. Run | a one-step function on processes, sound (R1 PROVED), not complete (R4 REFUTED); runs of the source's two closed systems computed by the kernel; typed runs given G3 (R3, conditional) | `decide +kernel` on the runs; the messages pinned | `PiDILL/Run.lean`, `PiDILL/RunTest.lean`, [statements.md](statements.md) |
| 4. Explore | the tutorial page in the pinned format, by the agent of brief 1-5 (19:26 to 19:32 GMT), checked again by the operator: 7 pins hold, `TutorialTest` and `TutorialPins` build | `scripts/tutorial_pins.py check`; every output on the page pinned | `PiDILL/tutorial.md`, `PiDILL/TutorialTest.lean`, `PiDILL/TutorialPins.lean` |

## Files here

* [decisions.md](decisions.md): each choice, with its cost to reverse;
  each word of the reviewer.
* [plan.md](plan.md): the five questions, the goals, the encoding.
* [skeleton.md](skeleton.md): the source's numbered items.
* [rule-table.md](rule-table.md): each rule beside Fig. 2; the divergences.
* [statements.md](statements.md): every statement, PROVED, REFUTED or OPEN.
* [related-lean.md](related-lean.md): CSlib, and one of the reviewer's own repositories: what each has, and why CSlib is not imported.
* [cost-log.md](cost-log.md), [method-notes.md](method-notes.md).

## Build

    (cd ~/Lean/Sources/proof-tools/calculi/DILL && lake build PiDILL)
