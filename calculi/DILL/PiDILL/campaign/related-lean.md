# πDILL: Lean resources that already exist

Written 2026-11-28 at the reviewer's word (`decisions.md`, 17:03 GMT).
What was looked at, what was found, and what this campaign takes from
each. Nothing here was built: CSlib was read as source only, a shallow
clone in this session's scratch folder, at the reviewer's "Do NOT build
CSlib".

## CSlib (`leanprover/cslib`)

Read at commit `8b510d0` (2026-11-28), 374 Lean files. Toolchain
`leanprover/lean4:v4.37.0-rc1`; requires Mathlib; files use Lean's module
system (`module`, `public import`). Searched: every file under `Cslib/`
for "pi-calculus", "π-calculus", "session type", "linear logic",
"Sequent", "bisimil", and the folder list.

| what CSlib has | where | bearing on πDILL |
|---|---|---|
| classical linear logic, one-sided, sequents as Mathlib multisets, proofs into `Type`; η-expansion, MLL, phase semantics | `Cslib/Logics/LinearLogic/CLL/` (1636 lines) | none directly: πDILL is intuitionistic and two-zoned. **Cut elimination is not proved there**: `CutElimination.lean` holds the statements commented out, under "TODO". The Lean DILL and MALL of this repository prove it |
| CCS, named, with constants; its LTS; a behavioural theory | `Cslib/Languages/CCS/` | a model for the labelled transition system of CPT Fig. 1 if G4's route needs one |
| labelled transition systems, simulation, bisimulation, bisimilarity, trace equivalence, termination | `Cslib/Foundations/Semantics/LTS/` | the vocabulary for CPT Thm 4.2 (`≃s`) and for any behavioural equivalence, should the campaign reach them |
| notation classes for α-equivalence and substitution | `Cslib/Foundations/Syntax/` | names only; no binding theory to reuse |
| the λ-calculus, named and locally nameless | `Cslib/Languages/LambdaCalculus/` | a worked example of locally nameless binding, were the encoding changed |
| choreographies (Mech): a placeholder for upstreaming; a downstream version exists at FORM (Montesi's group) | `Cslib/Languages/Mech/` | related work: choreographies compile to processes; not session types as linear logic |

**Not found**: the π-calculus, session types, intuitionistic or dual
linear logic.

**Importing it, weighed.**

* *Against*: (1) Mathlib, a build this machine is not to make for it;
  (2) `Classical.choice` throughout (Mathlib's multisets and finiteness),
  so no theorem that touches a CSlib definition can stay within this
  package's bound `[propext, Quot.sound]`; (3) the toolchain: this
  repository is on v4.31.0, CSlib on v4.37.0-rc1, so the whole of
  `proof-tools` would have to move; (4) the module system, which the
  repository does not use; (5) nothing in it is what πDILL needs.
* *For*: shared vocabulary (`LTS`, `Bisimilarity`) with a growing
  community library; a result stated against its interfaces could later
  be offered upstream.

**Decided**: no import (`decisions.md`, 17:03 GMT). Where the campaign
needs a labelled transition system or a bisimulation, it defines one in
the shape of CSlib's `LTS` (`State`, `Label`, a transition relation), so
that a bridge later is a map, not a rewrite. One observation for the
reviewer, who alone decides on contact outside: CSlib's linear logic
lacks cut elimination, which this repository has for DILL and MALL.

## Locus (`fairflow/locus`, cloned at `~/Lean/locus`)

Read at commit `c38553a`: the heads of `Pi/` and of the drawing
programs. The π-calculus there is a referent for bigraphs; this campaign
does not use bigraphs.

| what | where | taken here |
|---|---|---|
| Jensen's π-calculus with replicated input, monadic, with sums: de Bruijn names, shifting and substitution, structural congruence, reduction, free-name lemmas through `SC` and `Red` | `Pi/Calculus.lean` (501 lines) | its rule: "every computed term in a rule's conclusion is a field equation, never an index", the same as `#slime` enforces here (D2). Its free-name lemmas are the analogue of S0 |
| the bigraph encoding of π, sound and complete for reduction; the converse of congruence soundness, first REFUTED, then repaired by the exchange of two `ν` | `Pi/Enc.lean`, `Sound.lean`, `Iff.lean`, `Converse.lean` | not used; a reference if πDILL processes are ever drawn as bigraphs |
| pages emitted from Lean, so that the source shown cannot drift from the definition; a **proof-carrying transition table**, each edge holding the proof of its reaction, so a page cannot offer a transition that is not a theorem | `Draw.lean`, `BigraphDraw.lean`, `docs/mobile-processes.html` | **a design for Run and Explore**: a run of a typed process as a table whose edges carry `Red` proofs and, by G3, typings of each state |
| a layout over the place graph, held to "a child inside its parent" by a theorem | `Bigraph/Layout.lean` | an idea for drawing a typing derivation or a process tree, not yet needed |

**The Locus project manager's answer** (received by 17:05 GMT; locus at
`origin/main` `70f23e0`, the files cited unchanged since `160e57c`):

* **CSlib was evaluated there already**, at v4.33.0 (`docs/miolingo-logic.md`
  §10; `HANDOVER.md`), and the reviewer decided on 2026-10-04 "no CSLib"
  (`docs/logic-statements.md`): Mathlib, and proofs using `by_contra`,
  `choose`, `Fintype.ofFinite` against the `[propext, Quot.sound]`
  allow-list; a local layer in the *shape* of CSlib's `LTS`
  (`Tr : State → Label → State → Prop`) and `IsBisimulation`. The
  decision here agrees with it.
* **Laws of `≡`**: locus's `SC` gained the exchange of two `ν`
  (`resSwap`) after its converse ("one agent ⟹ congruent") was REFUTED
  without it, by an invariant that every other law keeps
  (`Pi/Converse.lean`). CPT's `≡` has the exchange (Sνν) and `(νx)0 ≡ 0`
  (Sν0), which locus's lacks on purpose; this campaign follows CPT. The
  method carries over: an invariant kept by every law but one is a cheap
  test of whether a law is missing.
* **Substitution**: "cells", small substitutions checked by `rfl`
  before any lemma (`subst_cell₁₂₃`, `Pi/Calculus.lean`), caught a slip
  there. Wanted here for `Proc.rename` and `Proc.swap` before G3.
  Printed reducts in the source are to be checked the same way (locus
  found an erratum in Jensen that way).
* **Free names**: one general lemma (`fn_subst`, with binders below
  and above the redex) made `SC.fn_iff`, `Red.fn_sub` short inductions;
  the analogue here is `fn_typed` of S0 and a lemma for `Red`, needed
  by G3.
* **Drawing**: the generic part is `Draw.lean`'s later form, a
  computable `steps` with two theorems, every listed step is a reduction
  and every reduction is listed, the page indexing JSON that Lean
  emitted; and `BigraphDraw.lean`'s chapter machinery (excerpts cut from
  source by declaration name and checked, numbered figures and
  citations checked, a failed check writes nothing). For πDILL: a
  computable one-step function on processes with `Red P Q ↔ Q ∈ steps P`
  (up to `≡`), typings carried by G3, and a JSON dump; the notation
  printed from the Lean term, never typed. Every figure there is a
  bigraph (`Bg.describe`); **nothing in locus draws a typing derivation**.

Links, pinned to that commit:
[Pi/Calculus.lean](https://github.com/fairflow/locus/blob/70f23e0/Pi/Calculus.lean),
[Pi/Converse.lean](https://github.com/fairflow/locus/blob/70f23e0/Pi/Converse.lean),
[Draw.lean](https://github.com/fairflow/locus/blob/70f23e0/Draw.lean),
[BigraphDraw.lean](https://github.com/fairflow/locus/blob/70f23e0/BigraphDraw.lean).
