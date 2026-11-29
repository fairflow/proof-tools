/-!
# A type whose axioms core's collector loses on import

The two-file reproduction of lean4 issue 15226, word for word. Whether the
fault shows depends on the names in this file (the order of a hash table):
add nothing here. The importer is `LeanCertifyTest/AxiomWalk.lean`.
-/

noncomputable def pick : Nat := Classical.choice ⟨0⟩

structure S9 where
  x : Fin (pick + 1)

/-- info: 'S9' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms S9
