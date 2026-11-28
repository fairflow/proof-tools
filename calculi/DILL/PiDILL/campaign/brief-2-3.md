# πDILL: brief 2-3, structural congruence decided (G8)

To an agent of the campaign, from its operator, 2026-11-28 (the time of
its commit), at the reviewer's word: "you need to port, import OR
define AND make algorithmic the ≡ relation, that's a big gap in the
formalisation so far" (`decisions.md`, 20:40 GMT), and "start G8 NOW".

## The task

Give a term of the named type `SCongDecider` of
`calculi/DILL/PiDILL/Statements.lean`:

    { f : Proc → Proc → Bool // ∀ P Q : Proc, f P Q = true ↔ P ≡ₛ Q }

`≡ₛ` is `SCong` of `PiDILL/Proc.lean` (CPT Def. 2.2: S0, S∣C, S∣A, Sν0,
Sν∣ with its side condition, Sνν, Sα, closed under every constructor),
with `≡α` the `Alpha` of that file (renaming a bound name by swapping,
to a name not free). The function must run in the kernel: structural
recursion or well-founded recursion that `decide +kernel` reduces on
the instances below, no `native_decide`.

Nothing to import: CSlib has no π-calculus (`campaign/related-lean.md`).
Define it here.

Read first: `PiDILL/Proc.lean`; `PiDILL/Basic.lean` (`fn` lemmas,
`fn_alpha`, `fn_scong`); `PiDILL/Equivariance.lean` (swapping,
α-renaming facts, inversions of `Alpha`); `PiDILL/Run.lean` (`parL`,
`nus`, `pull_left`/`pull_right`: Sν∣ over lists, `parL_perm`);
`PiDILL/Cong.lean` (`SCc`, certificates of `≡ₛ`: `check_sound`,
`complete`).

## Design, which you may better

**A normal form, compared up to renaming of binders.**

1. Names made nameless where bound: a locally nameless (or de Bruijn)
   form `NP` of processes, so `≡α` becomes equality. Free names stay
   numbers.
2. At each level (the top, and inside each prefix's body), the
   restrictions pulled out to the top of that level (Sν∣, Sν0, Sνν; with
   bound names nameless, no side condition is in the way), the parallel
   composition flattened into a list of threads (each a prefix or a
   replicated input, its body in normal form, recursively), `0` dropped,
   and restrictions whose name is not used dropped. That last step is
   derivable: `(νx)P ≡ P` when `x ∉ fn P` (`P ≡ P ∣ 0 ≡ P ∣ (νx)0 ≡ (νx)(P ∣ 0) ≡ (νx)P`).
3. Two normal forms are congruent iff they have the same number `k` of
   binders and there is a permutation of the `k` binders and a
   permutation of the threads matching thread to thread, the matched
   threads having bodies congruent in the same sense, recursively.

The two directions:

* **sound**: `P ≡ₛ toProc (nf P)`, and a matching gives `≡ₛ` (α for the
  renaming of binders, Sνν for their order, S∣C and S∣A for the threads,
  congruence under prefixes for the bodies);
* **complete**: every clause of `SCong` and of `Alpha` keeps the
  relation "the normal forms match" (it is an equivalence and a
  congruence; transitivity is composition of the permutations).

**The search.** Enumerating all `k!` binder permutations is complete
and simple to prove; a typed system can have a dozen binders at its top
level, so a faster search that is still complete is better: match
threads one at a time, extending a partial bijection of binders, and
backtrack (prune by the shape of a thread with binders forgotten). Prove
the theorem for whichever search you implement; a simple complete
search with a proof is worth more than a fast one without.

**Optional, if time allows**: from a `true` answer, a certificate
`SCc` (`PiDILL/Cong.lean`) with `c.check = some (P, Q)`, so that the
explorer's `equiv` move can be filled in automatically; state it as a
function `sccOf : Proc → Proc → Option SCc` with
`sccOf P Q = some c → c.check = some (P, Q)` and
`(sccOf P Q).isSome ↔ P ≡ₛ Q`.

## Screens: the answers expected

Each to be checked by `decide +kernel` on the function, and pinned in
a test file. `x, y, z, a` distinct numbers.

| P | Q | expected | why |
|---|---|---|---|
| `0 ∣ x⟨y⟩.0` | `x⟨y⟩.0` | true | S0, S∣C |
| `(νx)(νy)x⟨y⟩.0` | `(νy)(νx)x⟨y⟩.0` | true | Sνν |
| `(νx)x⟨y⟩.0` | `(νz)z⟨y⟩.0` | true | Sα |
| `(νa)x⟨a⟩.0 ∣ x(z).a⟨a⟩.0` (`incompleteWitness` of `Run.lean`) | `(νb)(x⟨b⟩.0 ∣ x(z).a⟨a⟩.0)`, `b` fresh | true | Sα then Sν∣ |
| `x(y).(νz)0` | `x(y).0` | true | Sν0 under a prefix |
| `(νz)x⟨y⟩.0` | `x⟨y⟩.0` | true | an unused restriction (derivable) |
| `(νx)x(y).0 ∣ (νx)x(y).0` | `(νx)(νz)(x(y).0 ∣ z(y).0)` | true | two binders |
| `(νx)x(y).0 ∣ (νx)x(y).0` | `(νx)(x(y).0 ∣ x(y).0)` | **false** | one binder against two |
| `!x(y).0 ∣ !x(y).0` | `!x(y).0` | **false** | no replication law in Def. 2.2 |
| `(νx)x⟨x⟩.0` | `x⟨x⟩.0` | **false** | a bound name is not a free one |
| `x(y).y⟨y⟩.0` | `x(y).x⟨y⟩.0` | **false** | |
| the source's systems (`Source.lean`): `system`'s process against its `par_comm` | | true | |

A statement found false is a result: stop on it and give the instance.

## Files

Write only new files under `calculi/DILL/PiDILL/`, with names beginning
`Cong` or `SC` (`CongNF.lean`, `CongDecide.lean`, `CongDecideTest.lean`,
for instance), and give new auxiliary lemmas the prefix `cd_`: two
agents' lemma names have clashed before. Each theory file ends with
`#axioms_within_file [propext, Quot.sound]`. Change no existing file.

## The rules

* No `sorry`, no `native_decide`, no new axioms; `Classical.choice` is
  outside the bound (core's `List.Perm` decision uses it;
  `PiDILL/Perm.lean` has a decision within the bound). Check with
  `#axioms_within_file` and `#print axioms`.
* Build by target, `(cd calculi/DILL && lake build PiDILL.CongDecide)`,
  and once with `lake build PiDILL` before you report.
* **The machine is shared.** Before each build look:
  `echo "lean $(pgrep -x lean | wc -l)"; memory_pressure | tail -1`.
  Hold back if free memory is under 30% or three or more builds are
  running. **From 23:50 tonight** another session builds the whole
  repository on a new toolchain: then build only when the look shows
  room, and wait otherwise. Run any exploratory evaluation under
  `lake env lean -M 4000 <file>`, in the background.
* Commit nothing, push nothing. Report: what is PROVED (names, files),
  what is not and where it stopped, the axioms printed, the screens'
  answers, and any statement you believe false with the instance.
