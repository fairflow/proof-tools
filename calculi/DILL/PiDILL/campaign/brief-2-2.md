# πDILL: brief 2-2, subject reduction (G3)

To an agent of the campaign, from its operator, 2026-11-28 (the time of
its commit).

## The task

Prove, in Lean 4 (core Lean and this repository only), the named
statement `SubjectReduction` (G3) of `calculi/DILL/PiDILL/Statements.lean`:

    ∀ Γ Δ P Q z C, Nonempty (Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C)) → P ⟶ Q →
      Nonempty (Typ (Γ ⨾ Δ ⊢ Q ∷ z ⦂ C))

CPT Thm 4.4 (p. 18); its proof in the source is Thm A.1 (appendix,
p. 50 of the authors' copy), by induction on the typing, through the
labelled transition system of Fig. 1 (p. 4), Prop. 2.5 (p. 5), the
inversion Lemma A.1 (12 items) and the principal cases, Lemmas A.2 to
A.10. The text of the source is
`~/Lean/built/dill-applications/text/cpt16.txt` (read it; the PDF is
beside it in `../sources/cpt16.pdf`). Read first:
`PiDILL/Proc.lean`, `PiDILL/Typing.lean`, `PiDILL/Statements.lean`,
`PiDILL/Basic.lean` (lemmas on `fn`, `swap`, `rename`, `≡α`, `≡`, and
S0 `fn_typed`), `campaign/statements.md`, and the divergences in
`campaign/rule-table.md` (U1–U7, D1–D4, W1–W7).

This is the campaign's largest goal. Partial progress is a result:
lemmas that are PROVED, each named, and a clear account of where the
route stopped. A statement you find false is a result too: stop on it
and give the instance.

## Files

Write only new files under `calculi/DILL/PiDILL/`, for instance:

* `Equivariance.lean`: `Typ` is equivariant under `Proc.swap` extended
  to judgments; renaming a free name to a fresh one in a typing.
* `LTS.lean`: the labels and the transition relation of Fig. 1, with
  Def. 2.4's side conditions; the free and bound names of a label.
* `Harmony.lean`: the direction of Prop. 2.5 that G3 needs
  (`P ⟶ Q → ∃ Q', P -τ→ Q' ∧ Q' ≡ₛ Q`), and its lemmas.
* `SubjectReduction.lean`: Lemma A.1, the principal cases, and
  `theorem subjectReduction : SubjectReduction`.

Each theory file ends with `#axioms_within_file [propext, Quot.sound]`.
Change no other file: not `Statements.lean`, `Typing.lean`,
`Proc.lean`, `Basic.lean`, the lakefile, or any campaign document. If
you need a lemma that belongs in `Basic.lean`, put it in your own file.

## The rules

* No `sorry` in what you report as proved, no `native_decide`, no new
  axioms. `Classical.choice` is outside the bound: core's `List.Perm`
  decision and some core `Perm` lemmas use it; `calculi/DILL/DILL/Perm.lean`
  has permutation lemmas within the bound. Check with
  `#axioms_within_file` and, where an axiom enters, `#choice_path`.
* A function on the family `Typ` is stated over a variable index
  `{j : PJ}`, as `Typ.erase` (`PiDILL/Erase.lean`) is; a pattern match on
  `Typ ⟨Γ, Δ, P, z, C⟩` compiles by well-founded recursion. G3 asks only
  `Nonempty`, so proofs by induction into `Prop` are fine where no data
  is needed.
* **Build by target only**:
  `(cd calculi/DILL && lake build PiDILL.Equivariance)` and so on. The
  operator is writing other files of the folder at the same time; do not
  build the whole library, and do not touch their files.
* **The machine is shared** (48 GB, 14 cores, other sessions and an
  editor). Before each build look:
  `echo "lean $(pgrep -x lean | wc -l)"; memory_pressure | tail -1`.
  Hold back if free memory is under 30% or three or more builds are
  running; then wait a few minutes and look again. Run any exploratory
  evaluation under `lake env lean -M 4000 <file>`, in the background
  with its output in a file.
* Commit nothing; push nothing. Report: what is PROVED (each theorem's
  name and file), what is not and where it stopped, the axioms printed,
  and any statement you think is false, with the instance.

## Design, which you may better

**One master lemma first: equivariance.** Extend `Proc.swap a b` to
hypotheses, contexts and judgments (`PJ.swap`), and prove
`Typ j → Typ (j.swap a b)` (a function over `{j}`, or `Nonempty`). Each
rule's side conditions are preserved since `tr a b` is a bijection
(`Nodup`, `∉`, `Perm` by `List.Perm.map`); `rename` commutes with swap
(`swap a b (rename x y P) = rename (tr a b x) (tr a b y) (swap a b P)`);
`≡α` and `≡ₛ` are preserved by swap. From it: renaming a free name to a
fresh one, `swap y z P ≡α rename y z P` when `y` is neither free nor
bound in `P`, gives the substitution lemma that RC and R! need
(`Γ; Δ, z:A ⊢ P` ⇒ `Γ; Δ, y:A ⊢ P{y/z}` for fresh `y`), through
`equiv`. In the private work this campaign learnt from, one general
free-name lemma made the rest short; equivariance is that lemma here.

**The induction.** By induction on the typing `t : Typ j`, generalising
over `Q`:

* `equiv e d`: `e : Q₀ ≡ₛ P` and `P ⟶ Q` give `Q₀ ⟶ Q` by `Red.cong`;
  the hypothesis of induction on `d` closes it. This is what the 18th
  constructor buys: no inversion is needed through `≡`.
* prefixed processes (all right rules, the left rules other than T1L
  and T!L, Tcopy): they do not reduce. Prove `¬ (P ⟶ Q)` for `P` of the
  forms `inp`, `rep`, `inl`, `inr`, `case`, `(νy)x⟨y⟩.R`, `0`, through
  the transition system: `P ⟶ Q` gives a τ-transition of `P` (Prop. 2.5),
  and these forms have none.
* T1L, T!L: the hypothesis of induction, then the same rule. T!L's
  process is `P.rename x u`; a reduction of `P.rename x u` must be
  pulled back to one of `P` (renaming is injective on the names
  involved where `x` is fresh for `P`; or go through equivariance:
  `P.rename x u ≡α swap x u P` when `x` is fresh for `P`, and swap is a
  bijection that preserves `⟶`).
* Tcut and Tcut!: the source's four subcases (A.1, the cut case):
  one side moves alone (hypothesis of induction, then the same rule),
  or the two sides synchronise on the cut name, by complementary
  labels; Lemma A.1 says which labels each type allows, and the
  principal Lemmas A.2–A.10 build the typing of the contractum, up to
  `≡`, by `equiv`. Tcut! with a copy in `Q` (R!) gives the source's
  Subcase (2).

**The transition system.** Fig. 1 is an early system with labels
`x⟨y⟩ | x(y) | (νy)x⟨y⟩ | x.inl | x.inr | x.inl (co) | x.inr (co) | τ`;
Def. 2.4's side conditions; the symmetric versions of (par), (com),
(close). The direction of Prop. 2.5 needed is "every reduction is a
τ-transition followed by `≡`", by induction on `⟶`; its `cong` case
needs "`≡` followed by a transition is a transition followed by `≡`"
(Prop. 2.5.1), by induction on `≡ₛ`, each axiom in both directions.
`Sν∣` with a bound output (scope extrusion) and `Sα` are the hard cases:
equivariance of the transition relation under swap handles `Sα`.

**Another route is welcome**, if the transition system proves
expensive. One known alternative: a syntax-directed auxiliary typing in
which `∣` and `ν` have rules of their own (as in the hypersequent
systems of Kokke, Montesi and Peressotti, POPL 2019), proved to agree
with `Typ` at one channel, so that inversion needs no `≡`. Say which
route you took and why.

**Tests.** The source's typings in `PiDILL/Source.lean` (`client`,
`server`, `system`, `serverRep`, `clientCopy`, `sharedOne`) reduce: show
at least one reduction of `system` and one of `sharedOne` and that the
theorem gives their reducts a typing (`Nonempty`), as a check that the
statement is not vacuous.
