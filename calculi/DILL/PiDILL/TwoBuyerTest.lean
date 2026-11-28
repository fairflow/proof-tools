/-
Tests of the Two-Buyer protocol (`PiDILL/TwoBuyer.lean`, brief 2-4): the
runs of the mediated system in each branch, and of the cyclic system,
printed with the protocol's names and pinned; the typings as the explorer
draws them; and the `≡` questions the protocol raises, printed in the
prefix form that `pidillcong` reads (`TwoBuyerFacts.py` holds them).
Every message was pasted from Lean's output after reading it.  Code and
tests: no bound on axioms.
-/
import PiDILL.TwoBuyerProofs

namespace PiDILL.TwoBuyerTest

open DILL Proc PiDILL PiDILL.TwoBuyer

/-- The names of `TwoBuyer.lean`; `s` is Seller's channel `sl`. -/
def nameText (n : Name) : String :=
  match ["b1", "b2", "s", "z", "t1", "t2", "q1", "q2", "r1", "r2", "a1", "a2", "d1", "d2",
      "s1", "s2", "bb"][n]? with
  | some t => t
  | none => s!"n{n}"

/-- A process in the source's notation. -/
def procText : Proc → String
  | .nil => "0"
  | .par P Q => s!"({(procText P)} ∣ {(procText Q)})"
  | .nu y P => s!"(ν{nameText y}){(procText P)}"
  | .out x y P => s!"{nameText x}⟨{nameText y}⟩.{(procText P)}"
  | .inp x y P => s!"{nameText x}({nameText y}).{(procText P)}"
  | .rep x y P => s!"!{nameText x}({nameText y}).{(procText P)}"
  | .inl x P => s!"{nameText x}.inl; {(procText P)}"
  | .inr x P => s!"{nameText x}.inr; {(procText P)}"
  | .case x P Q => s!"{nameText x}.case({(procText P)}, {(procText Q)})"

/-- A run, one process a line. -/
def runText (P : Proc) : String := "\n".intercalate ((run 20 P).map procText)

/-! ## The mediated system, Buyer1 covering half: 14 reductions

Title (Buyer1 → medium → Seller), quote (Seller → medium → Buyer1),
quote (Seller → medium → Buyer2), the share "half" (`b1.inl`, passed on
as `b2.inl`), `ok` (`b2.inl`, passed on as `s.inl`), the address
(Buyer2 → medium → Seller), the date (Seller → medium → Buyer2); then no
thread is left, and the restrictions name every message sent. -/

/--
info: (νs)(s(t2).(νq1)s⟨q1⟩.(νr1)s⟨r1⟩.s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ (νb2)(b2(r2).b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) ∣ (νb1)((νt1)b1⟨t1⟩.b1(q2).b1.inl; 0 ∣ b1(t1).(νt2)s⟨t2⟩.s(q1).(νq2)b1⟨q2⟩.s(r1).(νr2)b2⟨r2⟩.b1.case(b2.inl; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0), b2.inr; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0)))))
(νs)(νb2)(νb1)(νt1)(b1(q2).b1.inl; 0 ∣ ((νt2)s⟨t2⟩.s(q1).(νq2)b1⟨q2⟩.s(r1).(νr2)b2⟨r2⟩.b1.case(b2.inl; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0), b2.inr; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0)) ∣ (s(t2).(νq1)s⟨q1⟩.(νr1)s⟨r1⟩.s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ (b2(r2).b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) ∣ 0))))
(νs)(νb2)(νb1)(νt1)(νt2)(s(q1).(νq2)b1⟨q2⟩.s(r1).(νr2)b2⟨r2⟩.b1.case(b2.inl; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0), b2.inr; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0)) ∣ ((νq1)s⟨q1⟩.(νr1)s⟨r1⟩.s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ (b1(q2).b1.inl; 0 ∣ (b2(r2).b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) ∣ 0))))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)((νr1)s⟨r1⟩.s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ ((νq2)b1⟨q2⟩.s(r1).(νr2)b2⟨r2⟩.b1.case(b2.inl; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0), b2.inr; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0)) ∣ (b1(q2).b1.inl; 0 ∣ (b2(r2).b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) ∣ 0))))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(s(r1).(νr2)b2⟨r2⟩.b1.case(b2.inl; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0), b2.inr; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0)) ∣ (b1.inl; 0 ∣ (s⟨r1⟩.s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ (b2(r2).b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) ∣ 0))))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ ((νr2)b2⟨r2⟩.b1.case(b2.inl; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0), b2.inr; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0)) ∣ (b1.inl; 0 ∣ (b2(r2).b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) ∣ 0))))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)(b1.case(b2.inl; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0), b2.inr; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0)) ∣ (b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) ∣ (s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ (b1.inl; 0 ∣ 0))))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)(0 ∣ (b2.inl; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0) ∣ (b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) ∣ (s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ 0))))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)(b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0) ∣ (b2.inl; (νa1)b2⟨a1⟩.b2(d2).0 ∣ (s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ 0)))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)((νa1)b2⟨a1⟩.b2(d2).0 ∣ (s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0 ∣ (s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ 0)))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)(νa1)(b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0 ∣ (s(a2).(νd1)s⟨d1⟩.0 ∣ (b2⟨a1⟩.b2(d2).0 ∣ 0)))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)(νa1)(b2(d2).0 ∣ ((νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0 ∣ (s(a2).(νd1)s⟨d1⟩.0 ∣ 0)))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)(νa1)(νa2)(s(d1).(νd2)b2⟨d2⟩.0 ∣ ((νd1)s⟨d1⟩.0 ∣ (b2(d2).0 ∣ 0)))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)(νa1)(νa2)(νd1)(0 ∣ ((νd2)b2⟨d2⟩.0 ∣ (b2(d2).0 ∣ 0)))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)(νa1)(νa2)(νd1)(νd2)(0 ∣ (0 ∣ 0))
-/
#guard_msgs in
#eval IO.println (runText (system true))

/-! ## Buyer1 covering less: 10 reductions

The same up to the share, "less" (`b1.inr`, passed on as `b2.inr`);
Buyer2 quits (`b2.inr`, passed on as `s.inr`); no address, no date. -/

/--
info: (νs)(s(t2).(νq1)s⟨q1⟩.(νr1)s⟨r1⟩.s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ (νb2)(b2(r2).b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) ∣ (νb1)((νt1)b1⟨t1⟩.b1(q2).b1.inr; 0 ∣ b1(t1).(νt2)s⟨t2⟩.s(q1).(νq2)b1⟨q2⟩.s(r1).(νr2)b2⟨r2⟩.b1.case(b2.inl; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0), b2.inr; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0)))))
(νs)(νb2)(νb1)(νt1)(b1(q2).b1.inr; 0 ∣ ((νt2)s⟨t2⟩.s(q1).(νq2)b1⟨q2⟩.s(r1).(νr2)b2⟨r2⟩.b1.case(b2.inl; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0), b2.inr; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0)) ∣ (s(t2).(νq1)s⟨q1⟩.(νr1)s⟨r1⟩.s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ (b2(r2).b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) ∣ 0))))
(νs)(νb2)(νb1)(νt1)(νt2)(s(q1).(νq2)b1⟨q2⟩.s(r1).(νr2)b2⟨r2⟩.b1.case(b2.inl; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0), b2.inr; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0)) ∣ ((νq1)s⟨q1⟩.(νr1)s⟨r1⟩.s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ (b1(q2).b1.inr; 0 ∣ (b2(r2).b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) ∣ 0))))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)((νr1)s⟨r1⟩.s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ ((νq2)b1⟨q2⟩.s(r1).(νr2)b2⟨r2⟩.b1.case(b2.inl; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0), b2.inr; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0)) ∣ (b1(q2).b1.inr; 0 ∣ (b2(r2).b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) ∣ 0))))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(s(r1).(νr2)b2⟨r2⟩.b1.case(b2.inl; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0), b2.inr; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0)) ∣ (b1.inr; 0 ∣ (s⟨r1⟩.s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ (b2(r2).b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) ∣ 0))))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ ((νr2)b2⟨r2⟩.b1.case(b2.inl; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0), b2.inr; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0)) ∣ (b1.inr; 0 ∣ (b2(r2).b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) ∣ 0))))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)(b1.case(b2.inl; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0), b2.inr; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0)) ∣ (b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) ∣ (s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ (b1.inr; 0 ∣ 0))))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)(0 ∣ (b2.inr; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0) ∣ (b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) ∣ (s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ 0))))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)(b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0) ∣ (b2.inr; 0 ∣ (s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ 0)))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)(0 ∣ (s.inr; 0 ∣ (s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ 0)))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)(0 ∣ (0 ∣ 0))
-/
#guard_msgs in
#eval IO.println (runText (system false))

/-! ## The cyclic system: the protocol peer to peer, 7 and 5 reductions

HYC's own shape: one communication for each exchange, and the same
outcome in each branch.  It runs as the protocol says; what it lacks is a
typing (`TwoBuyerCyclicUntypable`, OPEN). -/

/--
info: (νs1)(νs2)(νbb)(s1(t1).(νq1)s1⟨q1⟩.(νr1)s2⟨r1⟩.s2.case(s2(a1).(νd1)s2⟨d1⟩.0, 0) ∣ ((νt1)s1⟨t1⟩.s1(q1).bb.inl; 0 ∣ s2(r1).bb.case(s2.inl; (νa1)s2⟨a1⟩.s2(d1).0, s2.inr; 0)))
(νs1)(νs2)(νbb)(νt1)(s1(q1).bb.inl; 0 ∣ ((νq1)s1⟨q1⟩.(νr1)s2⟨r1⟩.s2.case(s2(a1).(νd1)s2⟨d1⟩.0, 0) ∣ (s2(r1).bb.case(s2.inl; (νa1)s2⟨a1⟩.s2(d1).0, s2.inr; 0) ∣ 0)))
(νs1)(νs2)(νbb)(νt1)(νq1)((νr1)s2⟨r1⟩.s2.case(s2(a1).(νd1)s2⟨d1⟩.0, 0) ∣ (bb.inl; 0 ∣ (s2(r1).bb.case(s2.inl; (νa1)s2⟨a1⟩.s2(d1).0, s2.inr; 0) ∣ 0)))
(νs1)(νs2)(νbb)(νt1)(νq1)(νr1)(s2.case(s2(a1).(νd1)s2⟨d1⟩.0, 0) ∣ (bb.case(s2.inl; (νa1)s2⟨a1⟩.s2(d1).0, s2.inr; 0) ∣ (bb.inl; 0 ∣ 0)))
(νs1)(νs2)(νbb)(νt1)(νq1)(νr1)(0 ∣ (s2.inl; (νa1)s2⟨a1⟩.s2(d1).0 ∣ (s2.case(s2(a1).(νd1)s2⟨d1⟩.0, 0) ∣ 0)))
(νs1)(νs2)(νbb)(νt1)(νq1)(νr1)((νa1)s2⟨a1⟩.s2(d1).0 ∣ (s2(a1).(νd1)s2⟨d1⟩.0 ∣ 0))
(νs1)(νs2)(νbb)(νt1)(νq1)(νr1)(νa1)(s2(d1).0 ∣ ((νd1)s2⟨d1⟩.0 ∣ 0))
(νs1)(νs2)(νbb)(νt1)(νq1)(νr1)(νa1)(νd1)(0 ∣ (0 ∣ 0))
-/
#guard_msgs in
#eval IO.println (runText (cyclicSystem true))

/--
info: (νs1)(νs2)(νbb)(s1(t1).(νq1)s1⟨q1⟩.(νr1)s2⟨r1⟩.s2.case(s2(a1).(νd1)s2⟨d1⟩.0, 0) ∣ ((νt1)s1⟨t1⟩.s1(q1).bb.inr; 0 ∣ s2(r1).bb.case(s2.inl; (νa1)s2⟨a1⟩.s2(d1).0, s2.inr; 0)))
(νs1)(νs2)(νbb)(νt1)(s1(q1).bb.inr; 0 ∣ ((νq1)s1⟨q1⟩.(νr1)s2⟨r1⟩.s2.case(s2(a1).(νd1)s2⟨d1⟩.0, 0) ∣ (s2(r1).bb.case(s2.inl; (νa1)s2⟨a1⟩.s2(d1).0, s2.inr; 0) ∣ 0)))
(νs1)(νs2)(νbb)(νt1)(νq1)((νr1)s2⟨r1⟩.s2.case(s2(a1).(νd1)s2⟨d1⟩.0, 0) ∣ (bb.inr; 0 ∣ (s2(r1).bb.case(s2.inl; (νa1)s2⟨a1⟩.s2(d1).0, s2.inr; 0) ∣ 0)))
(νs1)(νs2)(νbb)(νt1)(νq1)(νr1)(s2.case(s2(a1).(νd1)s2⟨d1⟩.0, 0) ∣ (bb.case(s2.inl; (νa1)s2⟨a1⟩.s2(d1).0, s2.inr; 0) ∣ (bb.inr; 0 ∣ 0)))
(νs1)(νs2)(νbb)(νt1)(νq1)(νr1)(0 ∣ (s2.inr; 0 ∣ (s2.case(s2(a1).(νd1)s2⟨d1⟩.0, 0) ∣ 0)))
(νs1)(νs2)(νbb)(νt1)(νq1)(νr1)(0 ∣ (0 ∣ 0))
-/
#guard_msgs in
#eval IO.println (runText (cyclicSystem false))

/-! ## The typings, as the explorer draws them

Names are the letters of `PiDILL.Letters`: `a = b1`, `b = b2`, `c = sl`,
`d = z`, `e = t1`, `f = t2`, `g = q1`, `h = q2`, `i = r1`, `j = r2`,
`k = a1`, `l = a2`, `m = d1`, `n = d2`. -/

/--
info: ·; · ⊢ c(f).(νg)c⟨g⟩.(νi)c⟨i⟩.c.case(c(l).(νm)c⟨m⟩.0, 0) :: c:1 ⊸ (1 ⊗ (1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1)))   by ≡ from c(f).(νg)c⟨g⟩.(0 ∣ (νi)c⟨i⟩.(0 ∣ c.case(c(l).(νm)c⟨m⟩.(0 ∣ 0), 0)))
  ·; · ⊢ c(f).(νg)c⟨g⟩.(0 ∣ (νi)c⟨i⟩.(0 ∣ c.case(c(l).(νm)c⟨m⟩.(0 ∣ 0), 0))) :: c:1 ⊸ (1 ⊗ (1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1)))   by T⊸R 1 ⊸ (1 ⊗ (1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1)))
    ·; f:1 ⊢ (νg)c⟨g⟩.(0 ∣ (νi)c⟨i⟩.(0 ∣ c.case(c(l).(νm)c⟨m⟩.(0 ∣ 0), 0))) :: c:1 ⊗ (1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1))   by T1L f:1
      ·; · ⊢ (νg)c⟨g⟩.(0 ∣ (νi)c⟨i⟩.(0 ∣ c.case(c(l).(νm)c⟨m⟩.(0 ∣ 0), 0))) :: c:1 ⊗ (1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1))   by T⊗R 1 ⊗ (1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1)) []
        ·; · ⊢ 0 :: g:1   by T1R
        ·; · ⊢ (νi)c⟨i⟩.(0 ∣ c.case(c(l).(νm)c⟨m⟩.(0 ∣ 0), 0)) :: c:1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1)   by T⊗R 1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1) []
          ·; · ⊢ 0 :: i:1   by T1R
          ·; · ⊢ c.case(c(l).(νm)c⟨m⟩.(0 ∣ 0), 0) :: c:(1 ⊸ (1 ⊗ 1)) & 1   by T&R (1 ⊸ (1 ⊗ 1)) & 1
            ·; · ⊢ c(l).(νm)c⟨m⟩.(0 ∣ 0) :: c:1 ⊸ (1 ⊗ 1)   by T⊸R 1 ⊸ (1 ⊗ 1)
              ·; l:1 ⊢ (νm)c⟨m⟩.(0 ∣ 0) :: c:1 ⊗ 1   by T1L l:1
                ·; · ⊢ (νm)c⟨m⟩.(0 ∣ 0) :: c:1 ⊗ 1   by T⊗R 1 ⊗ 1 []
                  ·; · ⊢ 0 :: m:1   by T1R
                  ·; · ⊢ 0 :: c:1   by T1R
            ·; · ⊢ 0 :: c:1   by T1R
-/
#guard_msgs in
#eval IO.println sellerD.render

/--
info: ·; · ⊢ (νe)a⟨e⟩.a(h).a.inl; 0 :: a:1 ⊗ (1 ⊸ (1 ⊕ 1))   by ≡ from (νe)a⟨e⟩.(0 ∣ a(h).a.inl; 0)
  ·; · ⊢ (νe)a⟨e⟩.(0 ∣ a(h).a.inl; 0) :: a:1 ⊗ (1 ⊸ (1 ⊕ 1))   by T⊗R 1 ⊗ (1 ⊸ (1 ⊕ 1)) []
    ·; · ⊢ 0 :: e:1   by T1R
    ·; · ⊢ a(h).a.inl; 0 :: a:1 ⊸ (1 ⊕ 1)   by T⊸R 1 ⊸ (1 ⊕ 1)
      ·; h:1 ⊢ a.inl; 0 :: a:1 ⊕ 1   by T⊕R1 1 ⊕ 1
        ·; h:1 ⊢ 0 :: a:1   by T1L h:1
          ·; · ⊢ 0 :: a:1   by T1R
-/
#guard_msgs in
#eval IO.println (buyer1D true).render

/--
info: ·; · ⊢ b(j).b.case(b.inl; (νk)b⟨k⟩.b(n).0, b.inr; 0) :: b:1 ⊸ (((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1))   by ≡ from b(j).b.case(b.inl; (νk)b⟨k⟩.(0 ∣ b(n).0), b.inr; 0)
  ·; · ⊢ b(j).b.case(b.inl; (νk)b⟨k⟩.(0 ∣ b(n).0), b.inr; 0) :: b:1 ⊸ (((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1))   by T⊸R 1 ⊸ (((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1))
    ·; j:1 ⊢ b.case(b.inl; (νk)b⟨k⟩.(0 ∣ b(n).0), b.inr; 0) :: b:((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1)   by T1L j:1
      ·; · ⊢ b.case(b.inl; (νk)b⟨k⟩.(0 ∣ b(n).0), b.inr; 0) :: b:((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1)   by T&R ((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1)
        ·; · ⊢ b.inl; (νk)b⟨k⟩.(0 ∣ b(n).0) :: b:(1 ⊗ (1 ⊸ 1)) ⊕ 1   by T⊕R1 (1 ⊗ (1 ⊸ 1)) ⊕ 1
          ·; · ⊢ (νk)b⟨k⟩.(0 ∣ b(n).0) :: b:1 ⊗ (1 ⊸ 1)   by T⊗R 1 ⊗ (1 ⊸ 1) []
            ·; · ⊢ 0 :: k:1   by T1R
            ·; · ⊢ b(n).0 :: b:1 ⊸ 1   by T⊸R 1 ⊸ 1
              ·; n:1 ⊢ 0 :: b:1   by T1L n:1
                ·; · ⊢ 0 :: b:1   by T1R
        ·; · ⊢ b.inr; 0 :: b:(1 ⊗ (1 ⊸ 1)) ⊕ 1   by T⊕R2 (1 ⊗ (1 ⊸ 1)) ⊕ 1
          ·; · ⊢ 0 :: b:1   by T1R
-/
#guard_msgs in
#eval IO.println buyer2D.render

/--
info: ·; a:1 ⊗ (1 ⊸ (1 ⊕ 1)), b:1 ⊸ (((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1)), c:1 ⊸ (1 ⊗ (1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1))) ⊢ a(e).(νf)c⟨f⟩.c(g).(νh)a⟨h⟩.c(i).(νj)b⟨j⟩.a.case(b.inl; b.case(c.inl; b(k).(νl)c⟨l⟩.c(m).(νn)b⟨n⟩.0, c.inr; 0), b.inr; b.case(c.inl; b(k).(νl)c⟨l⟩.c(m).(νn)b⟨n⟩.0, c.inr; 0)) :: d:1   by ≡ from a(e).(νf)c⟨f⟩.(0 ∣ c(g).(νh)a⟨h⟩.(0 ∣ c(i).(νj)b⟨j⟩.(0 ∣ a.case(b.inl; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0), b.inr; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0)))))
  ·; a:1 ⊗ (1 ⊸ (1 ⊕ 1)), b:1 ⊸ (((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1)), c:1 ⊸ (1 ⊗ (1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1))) ⊢ a(e).(νf)c⟨f⟩.(0 ∣ c(g).(νh)a⟨h⟩.(0 ∣ c(i).(νj)b⟨j⟩.(0 ∣ a.case(b.inl; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0), b.inr; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0))))) :: d:1   by T⊗L a:1 ⊗ (1 ⊸ (1 ⊕ 1))
    ·; e:1, a:1 ⊸ (1 ⊕ 1), b:1 ⊸ (((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1)), c:1 ⊸ (1 ⊗ (1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1))) ⊢ (νf)c⟨f⟩.(0 ∣ c(g).(νh)a⟨h⟩.(0 ∣ c(i).(νj)b⟨j⟩.(0 ∣ a.case(b.inl; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0), b.inr; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0))))) :: d:1   by T⊸L c:1 ⊸ (1 ⊗ (1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1))) [e:1]
      ·; e:1 ⊢ 0 :: f:1   by T1L e:1
        ·; · ⊢ 0 :: f:1   by T1R
      ·; c:1 ⊗ (1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1)), a:1 ⊸ (1 ⊕ 1), b:1 ⊸ (((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1)) ⊢ c(g).(νh)a⟨h⟩.(0 ∣ c(i).(νj)b⟨j⟩.(0 ∣ a.case(b.inl; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0), b.inr; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0)))) :: d:1   by T⊗L c:1 ⊗ (1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1))
        ·; g:1, c:1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1), a:1 ⊸ (1 ⊕ 1), b:1 ⊸ (((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1)) ⊢ (νh)a⟨h⟩.(0 ∣ c(i).(νj)b⟨j⟩.(0 ∣ a.case(b.inl; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0), b.inr; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0)))) :: d:1   by T⊸L a:1 ⊸ (1 ⊕ 1) [g:1]
          ·; g:1 ⊢ 0 :: h:1   by T1L g:1
            ·; · ⊢ 0 :: h:1   by T1R
          ·; a:1 ⊕ 1, c:1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1), b:1 ⊸ (((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1)) ⊢ c(i).(νj)b⟨j⟩.(0 ∣ a.case(b.inl; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0), b.inr; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0))) :: d:1   by T⊗L c:1 ⊗ ((1 ⊸ (1 ⊗ 1)) & 1)
            ·; i:1, c:(1 ⊸ (1 ⊗ 1)) & 1, a:1 ⊕ 1, b:1 ⊸ (((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1)) ⊢ (νj)b⟨j⟩.(0 ∣ a.case(b.inl; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0), b.inr; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0))) :: d:1   by T⊸L b:1 ⊸ (((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1)) [i:1]
              ·; i:1 ⊢ 0 :: j:1   by T1L i:1
                ·; · ⊢ 0 :: j:1   by T1R
              ·; b:((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1), c:(1 ⊸ (1 ⊗ 1)) & 1, a:1 ⊕ 1 ⊢ a.case(b.inl; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0), b.inr; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0)) :: d:1   by T⊕L a:1 ⊕ 1
                ·; a:1, b:((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1), c:(1 ⊸ (1 ⊗ 1)) & 1 ⊢ b.inl; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0) :: d:1   by T&L1 b:((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1)
                  ·; b:(1 ⊗ (1 ⊸ 1)) ⊕ 1, a:1, c:(1 ⊸ (1 ⊗ 1)) & 1 ⊢ b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0) :: d:1   by T⊕L b:(1 ⊗ (1 ⊸ 1)) ⊕ 1
                    ·; b:1 ⊗ (1 ⊸ 1), a:1, c:(1 ⊸ (1 ⊗ 1)) & 1 ⊢ c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)) :: d:1   by T&L1 c:(1 ⊸ (1 ⊗ 1)) & 1
                      ·; c:1 ⊸ (1 ⊗ 1), b:1 ⊗ (1 ⊸ 1), a:1 ⊢ b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)) :: d:1   by T⊗L b:1 ⊗ (1 ⊸ 1)
                        ·; k:1, b:1 ⊸ 1, c:1 ⊸ (1 ⊗ 1), a:1 ⊢ (νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)) :: d:1   by T⊸L c:1 ⊸ (1 ⊗ 1) [k:1]
                          ·; k:1 ⊢ 0 :: l:1   by T1L k:1
                            ·; · ⊢ 0 :: l:1   by T1R
                          ·; c:1 ⊗ 1, b:1 ⊸ 1, a:1 ⊢ c(m).(νn)b⟨n⟩.(0 ∣ 0) :: d:1   by T⊗L c:1 ⊗ 1
                            ·; m:1, c:1, b:1 ⊸ 1, a:1 ⊢ (νn)b⟨n⟩.(0 ∣ 0) :: d:1   by T⊸L b:1 ⊸ 1 [m:1]
                              ·; m:1 ⊢ 0 :: n:1   by T1L m:1
                                ·; · ⊢ 0 :: n:1   by T1R
                              ·; b:1, c:1, a:1 ⊢ 0 :: d:1   by T1L a:1
                                ·; b:1, c:1 ⊢ 0 :: d:1   by T1L b:1
                                  ·; c:1 ⊢ 0 :: d:1   by T1L c:1
                                    ·; · ⊢ 0 :: d:1   by T1R
                    ·; b:1, a:1, c:(1 ⊸ (1 ⊗ 1)) & 1 ⊢ c.inr; 0 :: d:1   by T&L2 c:(1 ⊸ (1 ⊗ 1)) & 1
                      ·; c:1, b:1, a:1 ⊢ 0 :: d:1   by T1L a:1
                        ·; c:1, b:1 ⊢ 0 :: d:1   by T1L b:1
                          ·; c:1 ⊢ 0 :: d:1   by T1L c:1
                            ·; · ⊢ 0 :: d:1   by T1R
                ·; a:1, b:((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1), c:(1 ⊸ (1 ⊗ 1)) & 1 ⊢ b.inr; b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0) :: d:1   by T&L2 b:((1 ⊗ (1 ⊸ 1)) ⊕ 1) & ((1 ⊗ (1 ⊸ 1)) ⊕ 1)
                  ·; b:(1 ⊗ (1 ⊸ 1)) ⊕ 1, a:1, c:(1 ⊸ (1 ⊗ 1)) & 1 ⊢ b.case(c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)), c.inr; 0) :: d:1   by T⊕L b:(1 ⊗ (1 ⊸ 1)) ⊕ 1
                    ·; b:1 ⊗ (1 ⊸ 1), a:1, c:(1 ⊸ (1 ⊗ 1)) & 1 ⊢ c.inl; b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)) :: d:1   by T&L1 c:(1 ⊸ (1 ⊗ 1)) & 1
                      ·; c:1 ⊸ (1 ⊗ 1), b:1 ⊗ (1 ⊸ 1), a:1 ⊢ b(k).(νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)) :: d:1   by T⊗L b:1 ⊗ (1 ⊸ 1)
                        ·; k:1, b:1 ⊸ 1, c:1 ⊸ (1 ⊗ 1), a:1 ⊢ (νl)c⟨l⟩.(0 ∣ c(m).(νn)b⟨n⟩.(0 ∣ 0)) :: d:1   by T⊸L c:1 ⊸ (1 ⊗ 1) [k:1]
                          ·; k:1 ⊢ 0 :: l:1   by T1L k:1
                            ·; · ⊢ 0 :: l:1   by T1R
                          ·; c:1 ⊗ 1, b:1 ⊸ 1, a:1 ⊢ c(m).(νn)b⟨n⟩.(0 ∣ 0) :: d:1   by T⊗L c:1 ⊗ 1
                            ·; m:1, c:1, b:1 ⊸ 1, a:1 ⊢ (νn)b⟨n⟩.(0 ∣ 0) :: d:1   by T⊸L b:1 ⊸ 1 [m:1]
                              ·; m:1 ⊢ 0 :: n:1   by T1L m:1
                                ·; · ⊢ 0 :: n:1   by T1R
                              ·; b:1, c:1, a:1 ⊢ 0 :: d:1   by T1L a:1
                                ·; b:1, c:1 ⊢ 0 :: d:1   by T1L b:1
                                  ·; c:1 ⊢ 0 :: d:1   by T1L c:1
                                    ·; · ⊢ 0 :: d:1   by T1R
                    ·; b:1, a:1, c:(1 ⊸ (1 ⊗ 1)) & 1 ⊢ c.inr; 0 :: d:1   by T&L2 c:(1 ⊸ (1 ⊗ 1)) & 1
                      ·; c:1, b:1, a:1 ⊢ 0 :: d:1   by T1L a:1
                        ·; c:1, b:1 ⊢ 0 :: d:1   by T1L b:1
                          ·; c:1 ⊢ 0 :: d:1   by T1L c:1
                            ·; · ⊢ 0 :: d:1   by T1R
-/
#guard_msgs in
#eval IO.println mediumD.render

/-! ## The ≡ questions, in the runner's prefix form

Pasted into `TwoBuyerFacts.py`, which runs `pidillcong` on them and
writes `TwoBuyerFacts.lean`. -/

/-- A process in the prefix form `pidillcong` reads (`PiDILL/CongRun.lean`). -/
def prefixText : Proc → String
  | .nil => "0"
  | .par P Q => s!"({prefixText P} | {prefixText Q})"
  | .nu y P => s!"nu {y} {prefixText P}"
  | .out x y P => s!"out {x} {y} {prefixText P}"
  | .inp x y P => s!"inp {x} {y} {prefixText P}"
  | .rep x y P => s!"rep {x} {y} {prefixText P}"
  | .inl x P => s!"inl {x} {prefixText P}"
  | .inr x P => s!"inr {x} {prefixText P}"
  | .case x P Q => s!"case {x} {prefixText P} {prefixText Q}"

/-- The `≡` questions the protocol raises (see `TwoBuyerFacts.py`). -/
def questions : List (String × Proc × Proc) := [
  ("seller_rules", tb_rules Seller, Seller),
  ("buyer1_half_rules", tb_rules (Buyer1 true), Buyer1 true),
  ("buyer1_less_rules", tb_rules (Buyer1 false), Buyer1 false),
  ("buyer2_rules", tb_rules Buyer2, Buyer2),
  ("medium_rules", tb_rules Medium, Medium),
  ("system_half_flat", system true, systemFlat true),
  ("system_less_flat", system false, systemFlat false),
  ("accept_end_nil", (tb_final true).getD .nil, .nil),
  ("quit_end_nil", (tb_final false).getD .nil, .nil),
  ("half_against_less", system true, system false)]

/--
info: seller_rules ; inp 2 5 nu 6 out 2 6 (0 | nu 8 out 2 8 (0 | case 2 inp 2 11 nu 12 out 2 12 (0 | 0) 0)) ; inp 2 5 nu 6 out 2 6 nu 8 out 2 8 case 2 inp 2 11 nu 12 out 2 12 0 0
buyer1_half_rules ; nu 4 out 0 4 (0 | inp 0 7 inl 0 0) ; nu 4 out 0 4 inp 0 7 inl 0 0
buyer1_less_rules ; nu 4 out 0 4 (0 | inp 0 7 inr 0 0) ; nu 4 out 0 4 inp 0 7 inr 0 0
buyer2_rules ; inp 1 9 case 1 inl 1 nu 10 out 1 10 (0 | inp 1 13 0) inr 1 0 ; inp 1 9 case 1 inl 1 nu 10 out 1 10 inp 1 13 0 inr 1 0
medium_rules ; inp 0 4 nu 5 out 2 5 (0 | inp 2 6 nu 7 out 0 7 (0 | inp 2 8 nu 9 out 1 9 (0 | case 0 inl 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 (0 | inp 2 12 nu 13 out 1 13 (0 | 0)) inr 2 0 inr 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 (0 | inp 2 12 nu 13 out 1 13 (0 | 0)) inr 2 0))) ; inp 0 4 nu 5 out 2 5 inp 2 6 nu 7 out 0 7 inp 2 8 nu 9 out 1 9 case 0 inl 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0 inr 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0
system_half_flat ; nu 2 (inp 2 5 nu 6 out 2 6 nu 8 out 2 8 case 2 inp 2 11 nu 12 out 2 12 0 0 | nu 1 (inp 1 9 case 1 inl 1 nu 10 out 1 10 inp 1 13 0 inr 1 0 | nu 0 (nu 4 out 0 4 inp 0 7 inl 0 0 | inp 0 4 nu 5 out 2 5 inp 2 6 nu 7 out 0 7 inp 2 8 nu 9 out 1 9 case 0 inl 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0 inr 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0))) ; nu 0 nu 1 nu 2 (nu 4 out 0 4 inp 0 7 inl 0 0 | (inp 1 9 case 1 inl 1 nu 10 out 1 10 inp 1 13 0 inr 1 0 | (inp 2 5 nu 6 out 2 6 nu 8 out 2 8 case 2 inp 2 11 nu 12 out 2 12 0 0 | inp 0 4 nu 5 out 2 5 inp 2 6 nu 7 out 0 7 inp 2 8 nu 9 out 1 9 case 0 inl 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0 inr 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0)))
system_less_flat ; nu 2 (inp 2 5 nu 6 out 2 6 nu 8 out 2 8 case 2 inp 2 11 nu 12 out 2 12 0 0 | nu 1 (inp 1 9 case 1 inl 1 nu 10 out 1 10 inp 1 13 0 inr 1 0 | nu 0 (nu 4 out 0 4 inp 0 7 inr 0 0 | inp 0 4 nu 5 out 2 5 inp 2 6 nu 7 out 0 7 inp 2 8 nu 9 out 1 9 case 0 inl 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0 inr 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0))) ; nu 0 nu 1 nu 2 (nu 4 out 0 4 inp 0 7 inr 0 0 | (inp 1 9 case 1 inl 1 nu 10 out 1 10 inp 1 13 0 inr 1 0 | (inp 2 5 nu 6 out 2 6 nu 8 out 2 8 case 2 inp 2 11 nu 12 out 2 12 0 0 | inp 0 4 nu 5 out 2 5 inp 2 6 nu 7 out 0 7 inp 2 8 nu 9 out 1 9 case 0 inl 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0 inr 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0)))
accept_end_nil ; nu 2 nu 1 nu 0 nu 4 nu 5 nu 6 nu 7 nu 8 nu 9 nu 10 nu 11 nu 12 nu 13 (0 | (0 | 0)) ; 0
quit_end_nil ; nu 2 nu 1 nu 0 nu 4 nu 5 nu 6 nu 7 nu 8 nu 9 (0 | (0 | 0)) ; 0
half_against_less ; nu 2 (inp 2 5 nu 6 out 2 6 nu 8 out 2 8 case 2 inp 2 11 nu 12 out 2 12 0 0 | nu 1 (inp 1 9 case 1 inl 1 nu 10 out 1 10 inp 1 13 0 inr 1 0 | nu 0 (nu 4 out 0 4 inp 0 7 inl 0 0 | inp 0 4 nu 5 out 2 5 inp 2 6 nu 7 out 0 7 inp 2 8 nu 9 out 1 9 case 0 inl 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0 inr 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0))) ; nu 2 (inp 2 5 nu 6 out 2 6 nu 8 out 2 8 case 2 inp 2 11 nu 12 out 2 12 0 0 | nu 1 (inp 1 9 case 1 inl 1 nu 10 out 1 10 inp 1 13 0 inr 1 0 | nu 0 (nu 4 out 0 4 inp 0 7 inr 0 0 | inp 0 4 nu 5 out 2 5 inp 2 6 nu 7 out 0 7 inp 2 8 nu 9 out 1 9 case 0 inl 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0 inr 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0)))
-/
#guard_msgs in
#eval IO.println ("\n".intercalate (questions.map fun (n, P, Q) => s!"{n} ; {prefixText P} ; {prefixText Q}"))

/-! ## The runs' ends, checked by the kernel -/

/-- The accept run's last process has no reduct and no thread. -/
example : (tb_final true).map reducts = some [] := tb_accept_end_reducts

/-- The cyclic system's runs: 8 and 6 processes, the last with no reduct. -/
theorem cyclic_run_length : (run 20 (cyclicSystem true)).length = 8 ∧
    (run 20 (cyclicSystem false)).length = 6 := by decide +kernel

theorem cyclic_run_end : ((run 20 (cyclicSystem true)).getLast?.map reducts) = some [] ∧
    ((run 20 (cyclicSystem false)).getLast?.map reducts) = some [] := by decide +kernel

end PiDILL.TwoBuyerTest
