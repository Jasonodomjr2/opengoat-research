import PEqualNP.Defs.Represents

namespace OpenGoatSprint.Dense1
open PEqualNP.CircuitLowerBounds

def rows : List Nat := [234,249,231,223,191,127,234,249]
def table (r c : Fin 8) : Bool := (rows.getD r.val 0).testBit c.val
def gates : List Gate := [
  ⟨.or,[0,6]⟩,
  ⟨.or,[1,7]⟩,
  ⟨.or,[16,17]⟩,
  ⟨.or,[2,3]⟩,
  ⟨.or,[4,5]⟩,
  ⟨.or,[18,19]⟩,
  ⟨.or,[18,20]⟩,
  ⟨.or,[19,20]⟩,
  ⟨.or,[17,23]⟩,
  ⟨.or,[16,23]⟩,
  ⟨.or,[3,22]⟩,
  ⟨.or,[2,22]⟩,
  ⟨.or,[5,21]⟩,
  ⟨.or,[4,21]⟩,
  ⟨.and,[24,26]⟩,
  ⟨.and,[8,24]⟩,
  ⟨.and,[9,25]⟩,
  ⟨.and,[10,23]⟩,
  ⟨.and,[11,26]⟩,
  ⟨.and,[12,30]⟩,
  ⟨.and,[13,27]⟩,
  ⟨.and,[14,28]⟩,
  ⟨.and,[15,29]⟩,
  ⟨.or,[31,32]⟩,
  ⟨.or,[33,39]⟩,
  ⟨.or,[34,40]⟩,
  ⟨.or,[35,41]⟩,
  ⟨.or,[36,42]⟩,
  ⟨.or,[37,43]⟩,
  ⟨.or,[38,44]⟩]
def circuit : Circuit := ⟨gates,45⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem certificate : PEqualNP.Represents.RepSizeAtMost table 30 := by
  refine ⟨circuit, ?_, by decide, by decide⟩
  intro gate hg
  simp only [circuit, gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end OpenGoatSprint.Dense1
