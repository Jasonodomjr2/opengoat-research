import PEqualNP.Defs.Represents

namespace OpenGoatSprint.EightProfileCandidate
open PEqualNP.CircuitLowerBounds

def rows : List Nat := [61,252,187,94,119,217,239,242]
def table (r c : Fin 8) : Bool := (rows.getD r.val 0).testBit c.val
def gates : List Gate := [
  ⟨.or,[4,7]⟩,
  ⟨.or,[3,16]⟩,
  ⟨.or,[9,12]⟩,
  ⟨.or,[14,18]⟩,
  ⟨.and,[17,19]⟩,
  ⟨.or,[1,7]⟩,
  ⟨.or,[13,15]⟩,
  ⟨.or,[12,22]⟩,
  ⟨.and,[21,23]⟩,
  ⟨.or,[0,6]⟩,
  ⟨.or,[4,25]⟩,
  ⟨.or,[8,10]⟩,
  ⟨.or,[13,27]⟩,
  ⟨.and,[26,28]⟩,
  ⟨.or,[1,6]⟩,
  ⟨.or,[3,30]⟩,
  ⟨.or,[11,14]⟩,
  ⟨.or,[10,32]⟩,
  ⟨.and,[31,33]⟩,
  ⟨.or,[2,6]⟩,
  ⟨.or,[9,22]⟩,
  ⟨.and,[35,36]⟩,
  ⟨.or,[14,15]⟩,
  ⟨.and,[5,38]⟩,
  ⟨.or,[2,5]⟩,
  ⟨.or,[0,40]⟩,
  ⟨.or,[8,11]⟩,
  ⟨.or,[12,42]⟩,
  ⟨.and,[41,43]⟩,
  ⟨.or,[39,44]⟩,
  ⟨.or,[37,45]⟩,
  ⟨.or,[34,46]⟩,
  ⟨.or,[29,47]⟩,
  ⟨.or,[24,48]⟩,
  ⟨.or,[20,49]⟩]
def circuit : Circuit := ⟨gates,50⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem certificate : PEqualNP.Represents.RepSizeAtMost table 35 := by
  refine ⟨circuit, ?_, by decide, by decide⟩
  intro gate hg
  simp only [circuit, gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end OpenGoatSprint.EightProfileCandidate
