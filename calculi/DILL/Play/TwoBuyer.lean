/-
# `Play/TwoBuyer.lean`: type Buyer2 of the Two-Buyer protocol

An exercise for a person who wants to try πDILL on a protocol of the
literature.  Prepared 2026-11-28 by an agent of the campaign (brief 2-4).
It is in no library: no `lake build` builds it and nothing imports it.
Build first (in `calculi/DILL/`): `lake build PiDILL.TwoBuyerProofs`;
then open this file in the editor, or check it with
`lake env lean Play/TwoBuyer.lean`.

**The protocol** (Honda, Yoshida, Carbone, POPL 2008, §2.3): Buyer1 sends
a book title to Seller; Seller sends a quote to Buyer1 and to Buyer2;
Buyer1 tells Buyer2 its share; Buyer2 either accepts (`ok`), sends its
address to Seller and receives a delivery date, or quits.  In
`PiDILL/TwoBuyer.lean` it is put into πDILL with a fourth process, the
**medium** of Caires and Pérez (FORTE 2016), which holds one session with
each party and passes every message on; there is no data, so each value
is a fresh channel of type `1`, and Buyer1's share is a choice: left,
"half", or right, "less".

**Buyer2** provides its session with the medium on `b2` (the letter `b`):

    Buyer2T = 1 ⊸ (Answer & Answer)          receive the quote; then
                                              Buyer1's share, offered:
                                              "half" (left) or "less"
    Answer  = (1 ⊗ (1 ⊸ 1)) ⊕ 1               ok: send the address,
                                              receive the date, end;
                                              or quit: end

    Buyer2 = b(j).b.case(b.inl; (νk)b⟨k⟩.b(n).0, b.inr; 0)

(`j` is `r2`, the quote; `k` is `a1`, the address; `n` is `d2`, the
date.)  On "half" Buyer2 answers `ok`, on "less" `quit`.

**How to play.**  `pimove` is the explorer's tactic (`Play/PiDILL.lean`
explains it in full): `pimove` alone offers the moves that apply; click
one, or type it.  The process says which rule to use: its first
constructor, and whether its subject is the channel provided (a right
rule) or a hypothesis (a left rule).  The rules' process for a bound
output is `(νk)b⟨k⟩.(0 ∣ Q)`, the sent name provided by `0`; the first
move below puts the whole process in that form, by a certificate of `≡`
that the kernel checks.

**The exercise (★★).**  Finish the typing: about a dozen moves.  When it
is done, delete `all_goals leave_open` and change `Att S true` to
`Der S`.  Then try the medium (★★★): `MediumJ` in `TwoBuyer.lean`, its
first move `pimove equiv (tb_rules Medium) (tb_cert Medium)`; it uses
left rules only, and each `lolliL` asks which hypothesis goes to its
first premise.

Solutions: `buyer2D` and `mediumD` in `PiDILL/TwoBuyerProofs.lean`.
-/
import PiDILL.TwoBuyerProofs

open ProofTools ProofTools.Explore DILL PiDILL PiDILL.Letters PiDILL.TwoBuyer

example : Att S true ([] ⨾ [] ⊢ Buyer2 ∷ b2 ⦂ Buyer2T) := by
  -- the first move: from the rules' process, by `≡`
  pimove equiv (tb_rules Buyer2) (tb_cert Buyer2)
  -- your moves here; `pimove` alone offers the next ones
  pimove
  all_goals leave_open
