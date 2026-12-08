import CompactReduction

#print axioms OpenGoat.CompactColoring.verifier_in_polytime
#print axioms OpenGoat.CompactColoring.positive_verifier_in_polytime
#print axioms OpenGoat.CompactColoring.mask_verifier
#print axioms OpenGoat.CompactColoring.witness_iff
#print axioms OpenGoat.CompactColoring.canonical_iff
#print axioms OpenGoat.CompactColoring.encoded_language
#print axioms OpenGoat.CompactColoring.serialize_time
#print axioms OpenGoat.CompactColoring.graph_NPComplete
#print axioms OpenGoat.CompactColoring.positive_NPComplete
#print axioms OpenGoat.CompactColoring.graph_in_P_iff

open OpenGoat.CompactColoring

private def word (len mask : Nat) := (List.range len).map mask.testBit

def main : IO Unit := do
  let mut graphCount := 0
  let mut pairCount := 0
  for n in [0:5] do
    for mask in [0:2^(slots n)] do
      let x := graphWord n mask
      let mut hasWitness := false
      for witness in [0:2^(2*n)] do
        let w := word (2*n) witness
        let actual := check x w
        -- Independent traversal: enumerate rows, then columns, reading the
        -- certificate as base-four digits. Advance the edge bit sequentially.
        let mut ok := true
        let mut pos := 0
        for j in [0:n] do
          let cj := (witness / 4^j) % 4
          if cj == 3 then ok := false
          for i in [0:j] do
            if mask.testBit pos && (witness / 4^i) % 4 == cj then ok := false
            pos := pos + 1
        if actual != ok then throw (IO.userError s!"certificate mismatch {n}/{mask}/{witness}")
        hasWitness := hasWitness || actual
        pairCount := pairCount + 1
      if hasWitness != PEqualNP.UniformTemplate.threeCol n mask then
        throw (IO.userError s!"graph mismatch {n}/{mask}")
      graphCount := graphCount + 1
  for (x,w) in [([],[]), ([true], [false,false]), ([false,true], []),
      ([true,true,false], [false,false,false,false]), ([true,false], [false]),
      ([true,false], [false,false,false]), ([true,false], [true,true])] do
    if check x w then throw (IO.userError "accepted malformed input or certificate")
  IO.println s!"PASS {graphCount} graphs, {pairCount} individual certificates, 7 rejection cases"
