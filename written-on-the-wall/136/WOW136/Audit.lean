import WOW136

/-- info: 'WOW136.conjecture136' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WOW136.conjecture136

/-- info: 'WOW136.conjecture136_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WOW136.conjecture136_rational

/-- info: 'WOW136.leafCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WOW136.leafCircle

/-- info: 'WOW136.corollary5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WOW136.corollary5

/- Both proof routes must export identical propositions in mathlib terms. -/
run_cmd
  for name in [`leafCircle, `singleCenter, `conjecture136, `conjecture136_rational, `corollary5] do
    let original ← Lean.getConstInfo (`WOW136 ++ name)
    let shorter ← Lean.getConstInfo (`WOW136.ShortProof ++ name)
    unless original.type == shorter.type do
      throwError "The two statements differ for {name}"
