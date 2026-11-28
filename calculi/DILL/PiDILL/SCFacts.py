#!/usr/bin/env python3
"""Certifying, later (G8, brief 2-3, amended 21:27).

Reads the certificates the compiled runner kept (`pidillcong --out`,
default `SCFound.tsv`) and writes a Lean file of facts (default
`SCFacts.lean`): the rows answered `yes` as a list of (question,
certificate) checked by `scongCertifier` in chunks (`certify_chunks`,
one `decide +kernel` a chunk), the rows answered `no` likewise with
`scongRefuter`, and one theorem a row read out of the checked batch
(`cd_all_get`), so the kernel checks each certificate once and nothing
is searched again.  Rows answered `flag` are listed in a comment.

    python3 SCFacts.py [SCFound.tsv] [SCFacts.lean] [chunk size]
"""
import sys

src = sys.argv[1] if len(sys.argv) > 1 else "SCFound.tsv"
dst = sys.argv[2] if len(sys.argv) > 2 else "SCFacts.lean"
size = int(sys.argv[3]) if len(sys.argv) > 3 else 4
module = dst.rsplit("/", 1)[-1].removesuffix(".lean")

rows = [l.rstrip("\n").split("\t") for l in open(src) if l.strip()]
yes = [r for r in rows if r[1] == "yes"]
no = [r for r in rows if r[1] == "no"]
flag = [r for r in rows if r[1] == "flag"]

def ident(name):
    return "".join(ch if ch.isalnum() or ch == "_" else "_" for ch in name)

out = []
out.append(f"""/-
The facts of G8 found by `pidillcong` and kept in `{src.rsplit('/', 1)[-1]}`, for the
kernel to check (written by `SCFacts.py`; do not edit).  A row is PROVED
(or REFUTED) once this file is built: each chunk theorem is one kernel
check of its certificates; each fact is read out of the checked batch.
-/
import PiDILL.SCCertifier
import LeanCertify

namespace PiDILL.{module}

open PiDILL Proc
""")
if flag:
    out.append("-- flagged, nothing to check: " + ", ".join(r[0] for r in flag) + "\n")

def rows_def(name, ty, rs):
    body = ",\n".join(f"  (({r[2]}, {r[3]}), {r[4]})" for r in rs)
    return f"def {name} : List (SCongSpec × {ty}) := [\n{body}]\n"

nchunks = lambda n: (n + size - 1) // size
if yes:
    out.append(rows_def("yesRows", "SCc", yes))
    out.append("def okYes (r : SCongSpec × SCc) : Bool := scongCertifier.check r.1 r.2\n")
    out.append(f"certify_chunks yesAll for yesRows by okYes size {size} from 0 to {nchunks(len(yes))}")
    out.append(f"certify_all yesAll for yesRows by okYes size {size}\n")
    for i, r in enumerate(yes):
        out.append(f"/-- `{r[0]}`, found by the runner, certificate of {r[5]} constructors. -/")
        out.append(f"theorem fact_{ident(r[0])} : SCongHolds ({r[2]}, {r[3]}) :=")
        out.append(f"  scongCertifier.sound _ _ (cd_all_get yesAll {i} (by decide))")
        out.append(f"#certify_axioms fact_{ident(r[0])}\n")
if no:
    out.append(rows_def("noRows", "SCr", no))
    out.append("def okNo (r : SCongSpec × SCr) : Bool := scongRefuter.check r.1 r.2\n")
    out.append(f"certify_chunks noAll for noRows by okNo size {size} from 0 to {nchunks(len(no))}")
    out.append(f"certify_all noAll for noRows by okNo size {size}\n")
    for i, r in enumerate(no):
        out.append(f"/-- `{r[0]}`, refuted by the runner: `{r[4]}`. -/")
        out.append(f"theorem refute_{ident(r[0])} : ¬ SCongHolds ({r[2]}, {r[3]}) :=")
        out.append(f"  scongRefuter.sound _ _ (cd_all_get noAll {i} (by decide))")
        out.append(f"#certify_axioms refute_{ident(r[0])}\n")
out.append(f"end PiDILL.{module}\n\n#axioms_within_file [propext, Quot.sound]\n")
open(dst, "w").write("\n".join(out))
print(f"{dst}: {len(yes)} yes, {len(no)} no, {len(flag)} flag, chunks of {size}")
