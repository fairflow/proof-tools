#!/usr/bin/env python3
"""The `≡` questions of the Two-Buyer protocol (brief 2-4), found and kept.

Writes the questions below to a file of pairs, runs the compiled runner
`pidillcong` on it (build it first: `lake build pidillcong`, in
`calculi/DILL/`), keeps every answer with its certificate in
`TwoBuyerFound.tsv`, and writes the Lean file of facts
`TwoBuyerFacts.lean` from it with `SCFacts.py`, as `SCFacts.lean` is
written (the kernel checks the certificates when that file is built).

    python3 TwoBuyerFacts.py            (from calculi/DILL/PiDILL/)

The questions were printed by `TwoBuyerTest.lean` (section "The ≡
questions") and pasted here; names are numbers, as in `TwoBuyer.lean`:
`b1 = 0`, `b2 = 1`, `sl = 2`, `z = 3`, `t1 = 4`, `t2 = 5`, `q1 = 6`,
`q2 = 7`, `r1 = 8`, `r2 = 9`, `a1 = 10`, `a2 = 11`, `d1 = 12`, `d2 = 13`.

* `*_rules`: each party as the rules build it (`tb_rules P`, a bound
  output's sent name provided by `0`) against the party as written;
* `system_*_flat`: the system, three nested cuts, against the four
  processes in parallel under the three restrictions (CP's form of a
  system);
* `*_end_nil`: the last process of each run against `0`;
* `half_against_less`: the two systems, which differ in Buyer1's share:
  expected `no`.
"""
import os
import subprocess
import sys

QUESTIONS = """\
seller_rules ; inp 2 5 nu 6 out 2 6 (0 | nu 8 out 2 8 (0 | case 2 inp 2 11 nu 12 out 2 12 (0 | 0) 0)) ; inp 2 5 nu 6 out 2 6 nu 8 out 2 8 case 2 inp 2 11 nu 12 out 2 12 0 0
buyer1_half_rules ; nu 4 out 0 4 (0 | inp 0 7 inl 0 0) ; nu 4 out 0 4 inp 0 7 inl 0 0
buyer1_less_rules ; nu 4 out 0 4 (0 | inp 0 7 inr 0 0) ; nu 4 out 0 4 inp 0 7 inr 0 0
buyer2_rules ; inp 1 9 case 1 inl 1 nu 10 out 1 10 (0 | inp 1 13 0) inr 1 0 ; inp 1 9 case 1 inl 1 nu 10 out 1 10 inp 1 13 0 inr 1 0
medium_rules ; inp 0 4 nu 5 out 2 5 (0 | inp 2 6 nu 7 out 0 7 (0 | inp 2 8 nu 9 out 1 9 (0 | case 0 inl 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 (0 | inp 2 12 nu 13 out 1 13 (0 | 0)) inr 2 0 inr 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 (0 | inp 2 12 nu 13 out 1 13 (0 | 0)) inr 2 0))) ; inp 0 4 nu 5 out 2 5 inp 2 6 nu 7 out 0 7 inp 2 8 nu 9 out 1 9 case 0 inl 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0 inr 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0
system_half_flat ; nu 2 (inp 2 5 nu 6 out 2 6 nu 8 out 2 8 case 2 inp 2 11 nu 12 out 2 12 0 0 | nu 1 (inp 1 9 case 1 inl 1 nu 10 out 1 10 inp 1 13 0 inr 1 0 | nu 0 (nu 4 out 0 4 inp 0 7 inl 0 0 | inp 0 4 nu 5 out 2 5 inp 2 6 nu 7 out 0 7 inp 2 8 nu 9 out 1 9 case 0 inl 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0 inr 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0))) ; nu 0 nu 1 nu 2 (nu 4 out 0 4 inp 0 7 inl 0 0 | (inp 1 9 case 1 inl 1 nu 10 out 1 10 inp 1 13 0 inr 1 0 | (inp 2 5 nu 6 out 2 6 nu 8 out 2 8 case 2 inp 2 11 nu 12 out 2 12 0 0 | inp 0 4 nu 5 out 2 5 inp 2 6 nu 7 out 0 7 inp 2 8 nu 9 out 1 9 case 0 inl 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0 inr 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0)))
system_less_flat ; nu 2 (inp 2 5 nu 6 out 2 6 nu 8 out 2 8 case 2 inp 2 11 nu 12 out 2 12 0 0 | nu 1 (inp 1 9 case 1 inl 1 nu 10 out 1 10 inp 1 13 0 inr 1 0 | nu 0 (nu 4 out 0 4 inp 0 7 inr 0 0 | inp 0 4 nu 5 out 2 5 inp 2 6 nu 7 out 0 7 inp 2 8 nu 9 out 1 9 case 0 inl 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0 inr 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0))) ; nu 0 nu 1 nu 2 (nu 4 out 0 4 inp 0 7 inr 0 0 | (inp 1 9 case 1 inl 1 nu 10 out 1 10 inp 1 13 0 inr 1 0 | (inp 2 5 nu 6 out 2 6 nu 8 out 2 8 case 2 inp 2 11 nu 12 out 2 12 0 0 | inp 0 4 nu 5 out 2 5 inp 2 6 nu 7 out 0 7 inp 2 8 nu 9 out 1 9 case 0 inl 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0 inr 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0)))
accept_end_nil ; nu 2 nu 1 nu 0 nu 4 nu 5 nu 6 nu 7 nu 8 nu 9 nu 10 nu 11 nu 12 nu 13 (0 | (0 | 0)) ; 0
quit_end_nil ; nu 2 nu 1 nu 0 nu 4 nu 5 nu 6 nu 7 nu 8 nu 9 (0 | (0 | 0)) ; 0
half_against_less ; nu 2 (inp 2 5 nu 6 out 2 6 nu 8 out 2 8 case 2 inp 2 11 nu 12 out 2 12 0 0 | nu 1 (inp 1 9 case 1 inl 1 nu 10 out 1 10 inp 1 13 0 inr 1 0 | nu 0 (nu 4 out 0 4 inp 0 7 inl 0 0 | inp 0 4 nu 5 out 2 5 inp 2 6 nu 7 out 0 7 inp 2 8 nu 9 out 1 9 case 0 inl 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0 inr 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0))) ; nu 2 (inp 2 5 nu 6 out 2 6 nu 8 out 2 8 case 2 inp 2 11 nu 12 out 2 12 0 0 | nu 1 (inp 1 9 case 1 inl 1 nu 10 out 1 10 inp 1 13 0 inr 1 0 | nu 0 (nu 4 out 0 4 inp 0 7 inr 0 0 | inp 0 4 nu 5 out 2 5 inp 2 6 nu 7 out 0 7 inp 2 8 nu 9 out 1 9 case 0 inl 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0 inr 1 case 1 inl 2 inp 1 10 nu 11 out 2 11 inp 2 12 nu 13 out 1 13 0 inr 2 0)))
"""

here = os.path.dirname(os.path.abspath(__file__))
pairs = os.path.join(here, "TwoBuyerPairs.tmp")
found = os.path.join(here, "TwoBuyerFound.tsv")
facts = os.path.join(here, "TwoBuyerFacts.lean")
runner = os.path.join(here, "..", ".lake", "build", "bin", "pidillcong")

open(pairs, "w").write(QUESTIONS)
try:
    subprocess.run([runner, "--file", pairs, "--out", found], check=True)
finally:
    os.remove(pairs)
subprocess.run([sys.executable, os.path.join(here, "SCFacts.py"), found, facts, "2"], check=True)
text = open(facts).read().replace(
    "(written by `SCFacts.py`; do not edit)",
    "(written by `TwoBuyerFacts.py` through `SCFacts.py`; do not edit)")
open(facts, "w").write(text)
