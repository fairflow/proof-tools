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

A question to the Locus project manager session (lessons from `Pi/`,
the drawing tools, any evaluation of CSlib) was sent by 17:03 GMT; its
answer is to be entered here.
