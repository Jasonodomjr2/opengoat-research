import WOW136.ShortProof

/-- info: 'WOW136.ShortProof.leafCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WOW136.ShortProof.leafCircle

/-- info: 'WOW136.ShortProof.singleCenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WOW136.ShortProof.singleCenter

/-- info: 'WOW136.ShortProof.conjecture136' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WOW136.ShortProof.conjecture136

/-- info: 'WOW136.ShortProof.conjecture136_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WOW136.ShortProof.conjecture136_rational

/-- info: 'WOW136.ShortProof.corollary5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WOW136.ShortProof.corollary5

/- Reject any future import that brings the manuscript proof, its unicyclic
lemma, or its terminal-layer classification into the short proof module. -/
run_cmd
  let env ← Lean.getEnv
  for name in [`WOW136.Graph.manuscriptTheorem3, `WOW136.Graph.lemma6, `WOW136.Graph.BFS.claim3] do
    if env.contains name then
      throwError "The short proof imported {name}"
