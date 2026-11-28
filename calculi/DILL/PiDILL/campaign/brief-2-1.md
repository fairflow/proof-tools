# πDILL: brief 2-1, the first goals of Prove

To an agent of the campaign, from its operator, 2026-11-28 16:42 GMT.

## The task

Prove, in Lean 4 (core Lean and this repository only), these named
statements of `calculi/DILL/PiDILL/Statements.lean` (read that file and
`campaign/statements.md` first):

1. `FnDeclared` (S0): the free names of a typed process are declared.
2. `IdentityExactAtOne` is false: prove `¬ IdentityExactAtOne` (G2′).
   Expected route: S0's kind of induction gives that every typing of
   `[] ⨾ [(x, 𝟏)] ⊢ P ∷ y ⦂ 𝟏` has `P.fn = []` (or: no free name); a
   generalisation over the judgment is needed (all hypotheses at `𝟏`,
   goal `𝟏`, `Γ` empty: the only rules that can conclude such a
   judgment are T1L, T1R and `equiv`, plus cuts, whose cut formula may
   be anything, so the generalisation must allow cuts; if that makes the
   statement false, say so and stop on this item).
3. `Identity` (G2): by recursion on the type `A`, one case for each of
   `1, ⊗, ⊸, &, ⊕, !`, choosing fresh names (for instance larger than
   every name of the judgment). The `!` case uses T!L then T!R then
   Tcopy; mind T!L's side conditions (`x ∉ P.bn`, `P' = P.rename x u`).
4. `Extraction` (G1b), if time allows: by recursion on the DILL
   derivation, fresh names as in 3.

Prove them in a new file `calculi/DILL/PiDILL/Basic.lean` (lemmas on
`fn`, `bn`, `rename`, `swap`, `SCong`, and S0) and
`calculi/DILL/PiDILL/Identity.lean` (2, 3, 4), each ending with
`#axioms_within_file [propext, Quot.sound]`, each importing what it needs
of `PiDILL.*`. Put the theorem for each statement under the name given
in the statement's doc comment's spirit: `fnDeclared`,
`not_identityExactAtOne`, `identity`, `extraction`.

## The rules

* Change no file except the two you create. Do not edit
  `Statements.lean`, `Typing.lean`, `Proc.lean` or any campaign
  document; if a statement looks wrong, stop on it and report the
  counterexample.
* No `sorry`, no `native_decide`, no new axioms; `Classical.choice` is
  outside the bound (core's `List.Perm` decision uses it: do not decide
  `Perm`). DILL's `DILL/Perm.lean` has permutation lemmas within the
  bound.
* A function on the family `Typ` (or `Fam`) must be stated over a
  variable index `{j : PJ}`, as `Typ.erase` is, or Lean compiles it by
  well-founded recursion and the kernel cannot run it.
* Build by target only:
  `(cd calculi/DILL && lake build PiDILL.Basic PiDILL.Identity)`.
  Before each build, look at the machine:
  `echo "lean $(pgrep -x lean | wc -l)"; memory_pressure | tail -1`;
  hold back if free memory is under 30% or three builds are running.
  Run any exploratory evaluation under `lake env lean -M 4000`.
* Commit nothing. Report: what is proved, what is not and where it
  stopped, and any statement you think is wrong, with the instance.

## Design, which you may better

The family is in `PiDILL/Typing.lean`; the source's typings, a worked
example of building terms of it, are in `PiDILL/Source.lean`. For S0,
the key lemmas are: `n ∈ (P.swap a b).fn ↔ Proc.tr a b n ∈ P.fn`;
`Alpha P Q → (n ∈ P.fn ↔ n ∈ Q.fn)`; the same for `SCong`;
`n ∈ (P.rename x u).fn → n = x ∨ (n ∈ P.fn ∧ n ≠ u)`.
