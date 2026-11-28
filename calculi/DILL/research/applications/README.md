# Applications of DILL, and two candidates for Lean

Written 2026-11-28 for the reviewer, from a deep-research run (106 agents,
24 sources, 120 claims extracted, 25 put to three verifiers) and a reading
of the downloaded sources.

* `dill-applications.tex`, `dill-applications.bib`: the report (9 pages
  when built) and its bibliography (27 entries; DOIs only where printed
  in the paper or resolved during the run).
* `fetch-list.tsv`: the address of every source fetched.
* Not tracked: the built PDF (`*.pdf` is ignored here); `sources/` and
  `text/`, the fetched papers and their text.

Build: `(cd ~/Lean/Sources/proof-tools/calculi/DILL/research/applications && latexmk -pdf dill-applications.tex)`

The built copy is `~/Lean/built/dill-applications/dill-applications.pdf`,
with the sources and their text beside it
(`~/Lean/built/dill-applications/sources/`, `text/`).

Removed from git 2026-11-28: the PDF had been committed in the two
commits before 51105ca, against the rule that built documents are not
committed. At the reviewer's word the history was rewritten the same day,
so no commit on `main` holds it (those commits are now 772eac2 and
e6680d7).

The selection: (1) πDILL session types (Caires and Pfenning 2010);
(2) the linear authorization logic with consumable credentials (Garg,
Bauer, Bowers, Pfenning and Reiter 2006); Lolli's input/output resource
management (Cervesato, Hodas and Pfenning 1996) as the search method for
both. Every proposed statement in the report is OPEN.
