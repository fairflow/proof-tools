# πDILL: the source's numbered items

CPT (`decisions.md`, the first entry), the authors' copy, read from the
PDF's text (pages as printed). CP10's numbers are given where it has the
same item.

| item | page | what it says | CP10 |
|---|---|---|---|
| Def. 2.1 | 3 | processes: `0`, `P∣Q`, `(νy)P`, `x⟨y⟩.P`, `x(y).P`, `!x(y).P`, `x.inl;P`, `x.inr;P`, `x.case(P,Q)`; `y` binds in `(νy)P` and `x(y).P` (p. 4: "In restriction (νy)P and input x(y).P"); that it binds in `!x(y).P` is not stated (U7 of `rule-table.md`) | Def. 2.1 |
| Def. 2.2 | 4 | structural congruence: S0, S∣C, S∣A, Sν0, Sν∣, Sνν, Sα | Def. 2.2 |
| Def. 2.3 | 4 | reduction: RC, R!, RL, RR, R∣, Rν, R≡ | Def. 2.3 |
| Fig. 1, Def. 2.4 | 4–5 | the labelled transition system (early), with side conditions | Def. 2.4 |
| Prop. 2.5 | 5 | `≡` then a labelled step is a step then `≡`; `P → Q` iff `P →τ≡ Q` | Prop. 2.5 |
| §3.1–3.5 | 6–12 | each rule of DILL with its proof term and its process | §3 |
| Prop. 3.1 | 13 | identity: for each `A` and distinct `x, y` a process `id_A(x,y)` and a cut-free `D` with `·; x:A ⊢ D ⇝ id_A(x,y) :: y:A` | Prop. 3.1 |
| Fig. 2 | 14 | **the type system πDILL**: 17 rules | Fig. 2 |
| Fig. 3 | 15 | extraction: proof term `D` to process `D̂ᶻ` | Fig. 4, Def. 4.1 |
| Fig. 4 | 16 | the computational conversions (5, with their process reductions) | Fig. 5 |
| Fig. 5, 6, 7 | 16 | structural conversions: cut conversions (6), commuting conversions (4, and 2 symmetric not shown), cut! conversions (4) | Fig. 6–8 |
| Def. 3.2 | 15 | `≡` on derivations (from I and II), `≃s` (I to III), `⇒` (all oriented) | Def. 4.3 |
| Lemma 4.1, 4.2 | 15–17 | the ⊗ and ! cases of the simulation; the rest in the appendix | Lemma 5.1, 5.2 |
| **Thm 4.1** | 17 | if `Γ;Δ ⊢ D ⇝ P :: z:A` and `P → Q` then some `E` with `D ≡⇒≡ E` and `Γ;Δ ⊢ E ⇝ Q :: z:A` | Thm 5.3 |
| Thm 4.2 | 17 | `D ≃s E` gives `Q` with `P ≃s Q` extracted from `E` | Thm 5.4 |
| Thm 4.3 | 17 | `D ⇒ E` gives `Q` with `P → Q` extracted from `E` (the proof: "the commuting squares" of Fig. 4) | Thm 5.5 |
| **Thm 4.4** | 18 | subject reduction: `Γ;Δ ⊢ P :: z:A` and `P → Q` give `Γ;Δ ⊢ Q :: z:A` | Thm 5.6 |
| Lemma 4.3 | 18 | a live typed process reduces, or makes a labelled step on a free channel of its judgment | Lemma 5.7 |
| **Thm 4.5** | 18 | progress: `·;· ⊢ P :: x:1` gives: `P` terminated, or a composition of replicated servers, or `P → Q` | Thm 5.8 (with "live(P)" as a hypothesis, conclusion `P → Q`) |
| Prop. 5.1 and §5 | 18– | the classical system πCLL; duality | — (not a goal: left out) |
| App. A.1 | 28 on (the appendix begins after p. 27) | Lemma A.1, inversion: types against action labels, 12 cases | — |
| App. A.2 | — | Lemmas A.2 to A.10 (the preservation lemmas), Thm A.1 (= Thm 4.1) | — |
| App. A.3 | — | Lemma A.11 (not live: the shape), Lemma A.12 (= Lemma 4.3), Thm A.2 (= Thm 4.5) | — |

Notes on the numbering: §4 cites "Appendix A.6", "A.8", "A.12" for
Lemmas 4.1, 4.2, 4.3, and "A.1", "A.2" for Theorems 4.1 and 4.5; the
appendix numbers its lemmas A.1 to A.12 and its theorems A.1, A.2.
Where a cited number names a lemma and where a section was not checked
item by item; the content was matched by reading (Thm A.1 is Thm 4.1,
Thm A.2 is Thm 4.5, Lemma A.12 is Lemma 4.3).

Misprints seen on the first reading (each goes to the divergence log of
`rule-table.md`):

* p. 10, the rule T⊕R1 of §3.4 prints `z.inr; P`; Fig. 2 and Fig. 3 have
  `inl`.
* p. 10, ⊕L of §3.4 prints its second premise `Γ; ∆ ⊢ x : B ⊢ E₂ : C`;
  `Γ; ∆, x:B ⊢ E₂ : C` is meant (Fig. 2 is right).
* p. 10, T&R of §3.4 prints `Γ; D ⊢ D₁ …` and the process
  `z.case(P₁, P₂)` from premises `P` and `Q`; Fig. 2 is right.
* p. 9, `SrvBody_s ≜ s(pn).s(cn)(νrc)s⟨rc⟩.0` lacks the dot after
  `s(cn)`.
