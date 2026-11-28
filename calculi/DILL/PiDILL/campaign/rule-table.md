# πDILL: the rule table

Beside CPT Fig. 2 (p. 14). The family is `PiDILL.Typ`
(`PiDILL/Typing.lean`); `#rules` and `#slime` are run by
`PiDILL/Audit.lean`.

## Notation

| in the source | in Lean | note |
|---|---|---|
| `Γ; Δ ⊢ P :: z:C` | `Γ ⨾ Δ ⊢ P ∷ z ⦂ C`, the structure `PJ` | `Γ, Δ : List (Name × Form)` |
| `Δ, x:A` | `(x, A) :: Δ` under a permutation `Ξ.Perm …` | the hypothesis at the head, as in the Lean DILL |
| `Γ, u:A` in a conclusion | `(u, A) ∈ Γ` (Tcopy) | by membership |
| `Γ, u:A` in a premise | `(u, A) :: Γ` (T!L, Tcut!) | |
| `T` | `z ⦂ C` | |
| `0`, `P ∣ Q`, `(νy)P`, `x⟨y⟩.P`, `x(y).P`, `!x(y).P`, `x.inl; P`, `x.inr; P`, `x.case(P,Q)` | `.nil`, `P ∣ Q`, `.nu y P`, `.out x y P`, `.inp x y P`, `.rep x y P`, `.inl x P`, `.inr x P`, `.case x P Q` | `PiDILL/Proc.lean` |
| `P{x/u}` | `P.rename x u` | U2 |
| `≡` | `SCong`, `≡ₛ` | |
| `1, ⊗, ⊸, &, ⊕, !` | DILL's `𝟏, ⊗, ⊸, &, ⊕, !` | |

## The rules

The side condition "names distinct" is `(conclusion).names.Nodup` (D1);
"fresh `y`" is `y ∉ (conclusion).names` (D3). Every row agrees with
`#rules` as printed on 2026-11-28 (18 constructors).

| # | rule | as printed (Fig. 2, p. 14) | the constructor | agrees with `#rules`? |
|---|---|---|---|---|
| 1 | T1L | `Γ; Δ ⊢ P :: T` / `Γ; Δ, x:1 ⊢ P :: T` | `oneL` | yes, with D1 |
| 2 | T1R | — / `Γ; · ⊢ 0 :: x:1` | `oneR` | yes, with D1 |
| 3 | T⊗L | `Γ; Δ, y:A, x:B ⊢ P :: T` / `Γ; Δ, x:A⊗B ⊢ x(y).P :: T` | `tensorL` | yes, with D1 |
| 4 | T⊗R | `Γ; Δ ⊢ P :: y:A`, `Γ; Δ′ ⊢ Q :: x:B` / `Γ; Δ, Δ′ ⊢ (νy)x⟨y⟩.(P ∣ Q) :: x:A⊗B` | `tensorR` | yes, with D1, D3 |
| 5 | T⊸L | `Γ; Δ ⊢ P :: y:A`, `Γ; Δ′, x:B ⊢ Q :: T` / `Γ; Δ, Δ′, x:A⊸B ⊢ (νy)x⟨y⟩.(P ∣ Q) :: T` | `lolliL` | yes, with D1, D3 |
| 6 | T⊸R | `Γ; Δ, y:A ⊢ P :: x:B` / `Γ; Δ ⊢ x(y).P :: x:A⊸B` | `lolliR` | yes, with D1 |
| 7 | Tcut | `Γ; Δ ⊢ P :: x:A`, `Γ; Δ′, x:A ⊢ Q :: T` / `Γ; Δ, Δ′ ⊢ (νx)(P ∣ Q) :: T` | `cut` | yes, with D1, D3 |
| 8 | Tcut! | `Γ; · ⊢ P :: y:A`, `Γ, u:A; Δ ⊢ Q :: T` / `Γ; Δ ⊢ (νu)(!u(y).P ∣ Q) :: T` | `cutU` | yes, with D1, D3 |
| 9 | Tcopy | `Γ, u:A; Δ, y:A ⊢ P :: T` / `Γ, u:A; Δ ⊢ (νy)u⟨y⟩.P :: T` | `copy` | yes, with D1, D3 |
| 10 | T!L | `Γ, u:A; Δ ⊢ P :: T` / `Γ; Δ, x:!A ⊢ P{x/u} :: T` | `bangL` | yes, with D1, D2, U2 |
| 11 | T!R | `Γ; · ⊢ Q :: y:A` / `Γ; · ⊢ !x(y).Q :: x:!A` | `bangR` | yes, with D1 |
| 12 | T⊕L | `Γ; Δ, x:A ⊢ P :: T`, `Γ; Δ, x:B ⊢ Q :: T` / `Γ; Δ, x:A⊕B ⊢ x.case(P, Q) :: T` | `plusL` | yes, with D1 |
| 13 | T&L2 | `Γ; Δ, x:B ⊢ P :: T` / `Γ; Δ, x:A&B ⊢ x.inr; P :: T` | `withL₂` | yes, with D1 |
| 14 | T&R | `Γ; Δ ⊢ P :: x:A`, `Γ; Δ ⊢ Q :: x:B` / `Γ; Δ ⊢ x.case(P, Q) :: x:A&B` | `withR` | yes, with D1 |
| 15 | T&L1 | `Γ; Δ, x:A ⊢ P :: T` / `Γ; Δ, x:A&B ⊢ x.inl; P :: T` | `withL₁` | yes, with D1 |
| 16 | T⊕R1 | `Γ; Δ ⊢ P :: x:A` / `Γ; Δ ⊢ x.inl; P :: x:A⊕B` | `plusR₁` | yes, with D1 |
| 17 | T⊕R2 | `Γ; Δ ⊢ P :: x:B` / `Γ; Δ ⊢ x.inr; P :: x:A⊕B` | `plusR₂` | yes, with D1 |
| — | (prose, p. 6) | "Typing is defined modulo structural congruence" | `equiv` | yes: from `Q ≡ P` and a typing of `Q`, a typing of `P` (D4) |

The move column is filled at Adopt step 5 (not yet).

## In the Lean and not in the figure

| what | why it is there |
|---|---|
| `equiv` | the prose's closure under `≡` (D4) |
| `PJ.names.Nodup` in every rule | the prose's distinct names (D1) |
| `Alpha` | the source names `≡α` and does not define it (U3) |
| `Typ.erase` | not a rule: the map to DILL (`PiDILL/Erase.lean`) |

## Side conditions from the prose

| condition | where | which rules | how it is encoded |
|---|---|---|---|
| distinct names of `Γ`, `Δ`, `z` | p. 6 | all | `w : names.Nodup` of the conclusion (D1) |
| typing modulo `≡` | p. 6 | — | the constructor `equiv` (D4) |
| fresh output | p. 7, p. 8, p. 12 | T⊗R, T⊸L, Tcopy | `fr : y ∉ names` of the conclusion (D3) |
| capture-avoiding `P{x/u}` | p. 4 | T!L | `hb : x ∉ P.bn` (U2) |

## The checks

* `#rules PiDILL.Typ`: 18 rules printed; the figure has 17, the prose one
  more (`equiv`).
* `#slime PiDILL.Typ`: first run, 1 constructor with a computed index
  (`bangL`, `Proc.rename x u P`); repaired (D2); second run "0 carrying
  green slime".
* The source's worked typings, as terms of the family
  (`PiDILL/Source.lean`, built, within `[propext, Quot.sound]`):
  `client` (`·; s:ServerProto ⊢ BClntBody_s :: −:1`, p. 9), `server`
  (`·; · ⊢ SrvBody_s :: s:ServerProto`, p. 9), `system` (their cut,
  p. 9), and a one-client form of the shared server of p. 13
  (`serverRep`, `clientCopy`, `sharedOne`), at `ServerProto` in place
  of `ServerProto2`. The client is typed through `equiv`: the rules
  give `(νtea)s⟨tea⟩.(0 ∣ …)`, the source writes `(νtea)s⟨tea⟩.…`,
  and S0 with S∣C close the gap. Not yet typed: the examples at
  `ServerProto2` (p. 11) and the two-client `SharSys` (p. 13), the
  coercion of p. 13 (it needs identity processes, G2).

## The second transcription

Not yet compared: a cold reader was started between 16:31 and 16:37 GMT (after the commit of stage 0, before the next reading of the clock) with the PDF's
pages 3–15 alone.

## Divergences

Kinds: **W** the source is wrong or says too much; **U** the source is
under-specified, and the choice was ours; **R** a choice of
representation where the source is clear.

| # | kind | the source's item | what the source says | what is done here | why | date |
|---|---|---|---|---|---|---|
| W1 | W | §3.4, p. 10, T⊕R1 | `z.inr; P` | `inl`, as Fig. 2 and Fig. 3 | a misprint: Fig. 2 and the reduction of p. 11 have `inl` | 2026-11-28 |
| W2 | W | §3.4, p. 10, ⊕L | second premise `Γ; ∆ ⊢ x : B ⊢ E₂ : C` | `Γ; Δ, x:B ⊢ E₂ : C` | a misprint; Fig. 2 is right | 2026-11-28 |
| W3 | W | §3.4, p. 10, T&R | `Γ; D ⊢ D₁ …`, `z.case(P₁, P₂)` from `P`, `Q` | Fig. 2's form | a misprint; Fig. 2 is right | 2026-11-28 |
| D1 | U | p. 6 | channels tacitly distinct | a side condition of every rule | `plan.md`, Q1 | 2026-11-28 |
| D2 | R | Fig. 2, T!L | conclusion `P{x/u}` | a variable `P'` with `P' = P.rename x u` | `#slime`: no computed index | 2026-11-28 |
| D3 | U | T⊗R, T⊸L, Tcopy, Tcut, Tcut! | bound names kept apart by α-renaming | the bound name not among the conclusion's names (U1) | with `equiv` nothing is lost | 2026-11-28 |
| D4 | U | p. 6 | typing modulo `≡`, not in the figure | an 18th constructor | the prose's own rule | 2026-11-28 |
| U2 | U | p. 4 | capture-avoiding substitution | renaming with the substituted name not bound | `plan.md`, Q1 | 2026-11-28 |
| U3 | U | p. 4 | `≡α` named, not defined | renaming by swapping (`Alpha`) | `plan.md`, Q1 | 2026-11-28 |
| U4 | U | Def. 2.3, R! | `Q ∣ P{y/z} ∣ !x(z).P`, unbracketed | `Q ∣ (P{y/z} ∣ !x(z).P)` | equal up to S∣A | 2026-11-28 |

## Errors of transcription

| what | found by | repaired in (commit) | what was built again |
|---|---|---|---|
| T!L's conclusion computed its process | `#slime` | this commit | `Typing.lean`, `Erase.lean` |
