# πDILL: the plan

Written 2026-11-28, by 16:31 GMT (its commit). The target, the place of the files and the
rules of the project: `decisions.md`, the first entry.

## The source

* CPT: Caires, Pfenning, Toninho, *Linear logic propositions as session
  types*, MSCS 26(3), 2016; the authors' copy (received 5 March 2013),
  41 pages.
* Read: §§1 to 4 in full (pp. 1–18), the appendix's list of items and
  the proof of Thm A.2 (progress). §5 (the classical system) and §§6–7
  were not read beyond their headings: left out with πCLL.
* The appendix (pp. 28 on): inversion (Lemma A.1, 12 cases),
  preservation (Lemmas A.2–A.10, Thm A.1), progress (Lemmas A.11, A.12,
  Thm A.2), intuitionistic duality (A.4).
* CP10 (the conference version) consulted for its numbering and for the
  statement of progress (its Thm 5.8 has `live(P)` as a hypothesis).

## Q1. What are the rules?

* **Types**: `1, A ⊗ B, A ⊸ B, A & B, A ⊕ B, !A` (CPT §3; CP10 Def. 3.1).
  No atoms, no `⊤`, no `0`; the examples set the base types `N = I = 1`
  (p. 9).
* **Processes**: CPT Def. 2.1 (p. 3), nine forms over an infinite set of
  names. Output is free in the syntax, `x⟨y⟩.P`; the rules only ever
  type the bound output `(νy)x⟨y⟩.P` ("we will restrict ourselves to
  outputs of fresh names", p. 7).
* **Binding**: `y` binds in `(νy)P`, `x(y).P` and `!x(y).P`; processes
  are identified up to renaming of bound names, `≡α` (p. 4). `P{x/y}`
  is capture-avoiding substitution (p. 4).
* **Structural congruence** `≡`, Def. 2.2 (p. 4): S0, S∣C, S∣A, Sν0,
  Sν∣ (`x ∉ fn(P)`), Sνν, Sα; the least congruence.
* **Reduction** `→`, Def. 2.3 (p. 4): RC, R!, RL, RR, R∣, Rν, R≡.
* **Judgment**: `Γ; Δ ⊢ P :: z:C`, `Γ` unrestricted, `Δ` linear, each a
  context of `name : type` (pp. 5–6). The figure is Fig. 2 (p. 14), 17
  rules, all primitive: T1L, T1R, T⊗L, T⊗R, T⊸L, T⊸R, Tcut, Tcut!,
  Tcopy, T!L, T!R, T⊕L, T⊕R1, T⊕R2, T&L1, T&L2, T&R. There is no
  identity rule: identity is Prop. 3.1, admissible.
* **Side conditions in the prose**:
  1. "Typing is defined modulo structural congruence" (p. 6): a typing
     of `P` is a typing of every `Q ≡ P`. Fig. 2 has no rule for it.
  2. "we tacitly assume that all channels declared in Δ, Γ and the
     channel z are distinct" (p. 6).
  3. The output in T⊗R, T⊸L, Tcopy is of a fresh name (p. 7, p. 8).
* **Ambiguous or silent**, each decided here and entered in
  `decisions.md`:
  * U1: where a rule binds a name (`y` in T⊗R, T⊸L, Tcopy; the cut
    names `x`, `u` in Tcut, Tcut!), the source relies on α-renaming to
    keep it apart from the other names. Decided: each such rule carries
    the side condition that the bound name does not occur in its
    conclusion's contexts or channel. With side condition 1 nothing is
    lost: an instance with a clash is typed through `≡α`.
  * U2: T!L's conclusion is `P{x/u}`. Decided: `P{x/u}` is the renaming
    of the free `u` by `x`, with the side condition that `x` is not
    bound in `P`; likewise in RC and R!. With Sα in `≡` and R≡ in `→`,
    nothing is lost.
  * U3: Sα needs a definition of `≡α`; the source gives none. Decided:
    renaming of a bound name by swapping, as in nominal syntax
    (Gabbay–Pitts): `(νy)P ≡α (νy')Q` where `y'` is not free in
    `(νy)P` and `Q` is `P` with `y` and `y'` swapped; likewise for the
    two inputs. A definition of ours, read back like the rules.

## Q2. What is proved about it?

**The standing list.**

| entry | value, and why | source | a goal? |
|---|---|---|---|
| 1. cut elimination | holds of the logic, proved elsewhere: DILL's two cuts are admissible and eliminable | CCP Thm 3 and the Lean DILL (`calculi/DILL`, S8, PROVED) | no: reused. Its computational reading for processes is Thms 4.1 and 4.3, goals below |
| 2. finite model property | does not apply: πDILL is a type system; the logic's semantics is DILL's | — | no |
| 3. deduction theorems | holds of the logic, proved elsewhere | the Lean DILL (S9, PROVED) | no |
| 4. normalisation | holds, recalled: every well-typed process terminates (Pérez, Caires, Pfenning, Toninho, ESOP 2012, linear logical relations). **Not read in this survey**: to be fetched and confirmed before it is stated | not in CPT | by rule, once confirmed; last in order; expected to end OPEN within this campaign's budget |
| 5. Church–Rosser | none found: CPT and CP10 are silent; untyped π reduction is not confluent, and a replicated server with two clients reduces in two orders | searched CPT, CP10 | no |
| 6. disjunction property | does not apply to the process calculus; of the logic, PROVED in the Lean DILL (S13) | — | no |
| 7. existence property | does not apply (propositional) | — | no |

**The source's theorems, and the goals.**

| result | where | route | size | goal |
|---|---|---|---|---|
| typing is a DILL derivation (erasure), and every DILL derivation over types is extracted (Fig. 3) | Fig. 2, Fig. 3, p. 13 ("the rules are exactly those presented before, obtained by erasing the sequent calculus proof terms") | by recursion on derivations; the extraction needs cut-free or not, `init` absent (identity expansion: `init` at atoms only, Lean DILL S11) | small to medium | **G1, by rule** (the campaign's soundness and completeness: what is typable is derivable, and back) |
| identity | Prop. 3.1, p. 13 | recursion on the type | small | **G2** |
| subject reduction | Thm 4.4, p. 18 | the source: from Thm 4.1. Here first by the usual route: induction on typing, with substitution and `≡` lemmas | medium to large (binding) | **G3** |
| progress | Thm 4.5, p. 18 (CPT form); Thm 5.8 of CP10 (with `live(P)`) | Lemmas A.1, A.11, A.12 and the LTS of Fig. 1 | medium | **G4**, in the CP10 form, and the CPT form with "terminated or a composition of replicated servers" read through Lemma A.11 |
| simulation | Thm 4.1, p. 17 | Lemmas 4.1, 4.2, A.2–A.10, the conversions of Figs 4–6 | large | **G5**: after G3, within the budget |
| proof reduction is process reduction | Thm 4.3, p. 17 | Fig. 4's squares | medium, given proof terms | **G6**: after G5 |
| conversions give `≃s` | Thm 4.2 | Figs 5–7 | medium | no: needs the process equations of Fig. 7 (replication theorems), not used by the other goals |
| the LTS facts | Prop. 2.5 | Sangiorgi–Walker | medium | only as a lemma of G4, if its route needs it |
| πCLL, duality | §5 | — | — | no: left out |

The kinds of result: G1 is a pair of functions between two families
(data, so both into `Type`); G2 a construction; G3, G4 closure and
existence statements over a relation on processes; G5, G6 need the
proof terms, which are DILL derivations here (the family `Fam` of the
Lean DILL), and the conversions as a relation on them.

The term calculus needed: processes, `fn`, `≡α`, substitution, `≡`,
`→`, and for G4 the LTS; all from CPT §2.

## Q3. What should run, and why?

* **Type checking**: given `Γ, Δ, P, z, C`, find a typing derivation,
  certified by the kernel checking it as a term of the family. The
  untrusted producer must guess the type of each cut channel (`(νx)(P∣Q)`
  carries no type): a search by the subterm's own judgment. Whether
  typing is decidable is OPEN here (the survey's Statement 1); a budgeted
  search is level 1.
* **Running a process**: a function that performs one reduction of a
  closed process by a fixed strategy; with G3 PROVED every reduct is
  typed again, so a run is a sequence of typed processes the kernel
  checks.
* **The route to the "no" side**: none in the source. A process that is
  not typable would need a certificate of untypability; level 1 is aimed
  at (no certified "no"), unless the measurements show otherwise.
* **Does a search end?** Type checking is syntax-directed except at
  T!L (silent), T1L (silent), the split of `Δ`, the cut types, and the
  closure under `≡`: a search must bound the last.

## Q4. How do people use it?

* The source's worked typings, the exercises and first tests:
  1. `·; s:ServerProto ⊢ BClntBody_s :: −:1` and
     `·; · ⊢ SrvBody_s :: s:ServerProto` (p. 9), and their cut (p. 9);
  2. the same with `ServerProto2` (p. 11);
  3. `QClntBody`, `QSimple` (p. 12);
  4. the shared server: `Server`, `BClient`, `QClient`, `SharSys`,
     with `·; · ⊢ SharSys :: −:1` (p. 13);
  5. `x:A⊸1, y:A⊗1 ⊢ y(w).(νk)x⟨k⟩.0 :: −:1` (p. 9);
  6. the coercion `x:A⊗B ⊢ x(z).(νn)y⟨n⟩.(id_B(x,n) ∣ id_A(z,y)) :: y:B⊗A`
     (p. 13).
  The anonymous channel `−` is read as a name that occurs nowhere else.
* By hand a typing is built bottom up, read off the process's top
  constructor, with the silent rules (T1L, T!L) applied where needed.
* The explorer should show a goal as `Γ ; Δ ⊢ P :: z:C` in the source's
  notation, with names printed as letters where the tests choose them.

## Q5. Which calculi is it related to?

* DILL (CCP; Barber), in Lean in `calculi/DILL/`: Fig. 2 erases to it
  rule by rule. Its formulas, its family `Fam`, its cut elimination,
  identity expansion and subformula property are reused.
* πCLL (CPT §5) and Wadler's CP: not taken.
* **Formalisations**: the survey of DILL's applications searched for a
  mechanisation of πDILL with its unrestricted zone and found none, in
  any prover (`calculi/DILL/research/applications/`, §2.6 of the
  report). The mechanisations it found are of CP without exponentials
  (Beluga) and of linear logic itself.

## Choices of encoding

**What `deriving` gives**, tried in a scratch file (stage 0, step 3),
16:26 GMT:

| type | `DecidableEq` | `Repr` | `Lean.ToExpr` | note |
|---|---|---|---|---|
| types: DILL's `Form` | yes | yes | yes | reused; atoms, `⊤`, `0` have no rule in Fig. 2, so a judgment that needs one is not typable |
| processes `Proc` (nine constructors, names `Nat`) | yes | yes | yes | — |
| judgments `PJ` (`unr`, `lin` : `List (Name × Form)`, `proc`, `chan`, `goal`) | yes | yes | yes | `List.Nodup` of the names is decidable |
| moves | not yet tried | | | Adopt |
| certificates beyond the tree of moves | none planned (level 1) | | | |

Also screened: a family of three rules (T1R, T1L, T⊗L) into `Type`
with the distinctness condition, a function erasing it to DILL's
`Fam true`, structural (its `#print` shows `brecOn`), within
`[propext, Quot.sound]`, and a height of an erased typing computed by
`decide`.

| choice | the options weighed | chosen, why, and what it does to the rules |
|---|---|---|
| names and binding | named (`Nat`), as the source; de Bruijn indices; locally nameless | **named**, as the source writes them, so a rule reads as in Fig. 2 and the tests print the source's processes. The cost is binding: U1–U3 above, and lemmas on `fn`, renaming and `≡α` in Prove. The others make Prove cheaper and the transcription a reading at one remove. Cost to reverse: a stage |
| a judgment as data | a structure `PJ` | `Γ` and `Δ` as lists of `(name, type)`; `Δ` under a permutation as in DILL's `Fam` (no exchange rule); `Γ` by membership (copy finds `u:A ∈ Γ`) |
| distinct names (prose 2) | a hypothesis of every theorem; a condition in each rule | **each rule carries `names.Nodup` of its conclusion**, so every judgment of a derivation satisfies it, as the source assumes |
| typing modulo `≡` (prose 1) | an 18th constructor; typing defined as `∃ Q ≡ P, typed Q` | **an 18th constructor `equiv`**: the prose's rule, entered as a divergence of kind "from the prose". That the two agree is a lemma, if needed |
| the family: into `Type` or `Prop` | — | `Type`, so a typing maps out to a DILL derivation as data (G1) |
| what holds | the family; validity through DILL's semantics | **the family `Typ`** (the method's default); validity follows by erasure and DILL's soundness, already PROVED |
| proof terms (G5, G6) | a new syntax of proof terms; DILL's `Fam` | DILL's `Fam` derivations are the proof terms; the extraction of Fig. 3 is a function on them with a supply of names |

## Goals, non-goals, order

**Goals**, in order: G1 (erasure first: the soundness direction; then
the extraction), G2, G3, G4, G5, G6, and normalisation (standing list 4)
once its source is read. G2 is on G1's route (the extraction of a
derivation that uses `init` needs identity processes).

**Non-goals**: Thm 4.2; πCLL; Church–Rosser (no source); the second
group of commuting conversions (CPT p. 15, "not shown").

## The development's axiom policy

Every theory file within `[propext, Quot.sound]`, as in the Lean DILL.

## Dependencies

Core Lean and `proof-tools` (the DILL package's requirement), the Lean
DILL's modules. `proof-tools` at `919342e`; toolchain
`leanprover/lean4:v4.31.0`.

## Known non-theorems

| judgment | why it must fail | how it shows |
|---|---|---|
| `·; x:1⊗1 ⊢ 0 :: z:1` | a linear channel unused | no rule applies: T1R needs `Δ` empty, T⊗L needs an input on `x` |
| `·; · ⊢ (νx)(νy)(x(a).(νb)y⟨b⟩.0 ∣ y(c).(νd)x⟨d⟩.0) :: z:1` | the deadlock of two processes each waiting on the other | no typing: a cut composes two processes through one channel only |
| `·; x:A ⊢ P :: y:A` for `P = 0` | no forwarding without the identity process | T1R needs `Δ` empty |
| a judgment with two channels of the same name | prose 2 | the `Nodup` side condition refuses it |

## Results that exist in Lean already, used and not re-proved

| result | where | why it is safe to use |
|---|---|---|
| DILL's family, cut elimination, identity expansion, subformula property, soundness for phase semantics | `calculi/DILL/DILL/` (S1–S20) | πDILL's rules erase to exactly these rules (CPT p. 13); the same `Form` and the same `Fam` |

## Budget

| stage | time expected | what closes it short |
|---|---|---|
| Adopt | 2 h | the rule table checked, the examples typed |
| Prove G1, G2 | 2 h | — |
| Prove G3 | 4 h | three routes tried |
| Prove G4 | 3 h | two routes tried |
| Prove G5, G6 | 6 h | the budget: they may end OPEN |
| Run | 2 h | level 1 |
| Explore | 2 h | — |

## The decisions that cost the campaign to reverse

The source (CPT, the authors' copy); the system (Fig. 2 with typing
modulo `≡`); what holds (the family); the axiom policy. Costing a stage:
named syntax with U1–U3.
