/-
The tools on the transcription: `#rules` prints each constructor of the
family as a rule, `#slime` reports the indices of conclusions that are
computed.  Read beside CPT Fig. 2 in `campaign/rule-table.md`.
-/
import PiDILL.Typing

set_option pp.structureInstances false in
open PiDILL DILL in
#rules PiDILL.Typ
#slime PiDILL.Typ
