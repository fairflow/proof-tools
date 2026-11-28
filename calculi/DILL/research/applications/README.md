# Applications of DILL, and two candidates for Lean

Written 2026-11-28 for the reviewer, from a deep-research run (106 agents,
24 sources, 120 claims extracted, 25 put to three verifiers) and a reading
of the downloaded sources.

* `dill-applications.pdf`: the report (9 pages).
* `dill-applications.tex`, `dill-applications.bib`: its source and the
  bibliography (27 entries; DOIs only where printed in the paper or
  resolved during the run).
* `fetch-list.tsv`: the address of every source fetched.
* `sources/`, `text/` (not tracked): the fetched papers and their text,
  kept in the worktree that wrote this folder.

Build: `(cd ~/Lean/Sources/proof-tools/calculi/DILL/research/applications && latexmk -pdf dill-applications.tex)`

The selection: (1) πDILL session types (Caires and Pfenning 2010);
(2) the linear authorization logic with consumable credentials (Garg,
Bauer, Bowers, Pfenning and Reiter 2006); Lolli's input/output resource
management (Cervesato, Hodas and Pfenning 1996) as the search method for
both. Every proposed statement in the report is OPEN.
