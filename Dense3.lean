import PEqualNP.Defs.Represents

namespace OpenGoatSprint.Dense3
open PEqualNP.CircuitLowerBounds

def rows : List Nat := [222,189,123,247,239,31,222,189]
def table (r c : Fin 8) : Bool := (rows.getD r.val 0).testBit c.val
def gates : List Gate := [
  ⟨.or,[0,6]⟩,
  ⟨.or,[1,7]⟩,
  ⟨.or,[16,17]⟩,
  ⟨.or,[2,5]⟩,
  ⟨.or,[3,4]⟩,
  ⟨.or,[18,19]⟩,
  ⟨.or,[18,20]⟩,
  ⟨.or,[19,20]⟩,
  ⟨.or,[17,23]⟩,
  ⟨.or,[16,23]⟩,
  ⟨.or,[5,22]⟩,
  ⟨.or,[4,21]⟩,
  ⟨.or,[3,21]⟩,
  ⟨.or,[2,22]⟩,
  ⟨.and,[25,29]⟩,
  ⟨.and,[24,29]⟩,
  ⟨.and,[8,24]⟩,
  ⟨.and,[9,25]⟩,
  ⟨.and,[10,26]⟩,
  ⟨.and,[11,27]⟩,
  ⟨.and,[12,28]⟩,
  ⟨.and,[13,31]⟩,
  ⟨.and,[14,30]⟩,
  ⟨.and,[15,22]⟩,
  ⟨.or,[32,33]⟩,
  ⟨.or,[34,40]⟩,
  ⟨.or,[35,41]⟩,
  ⟨.or,[36,42]⟩,
  ⟨.or,[37,43]⟩,
  ⟨.or,[38,44]⟩,
  ⟨.or,[39,45]⟩]
def circuit : Circuit := ⟨gates,46⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem certificate : PEqualNP.Represents.RepSizeAtMost table 31 := by
  refine ⟨circuit, ?_, by decide, by decide⟩
  intro gate hg
  simp only [circuit, gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end OpenGoatSprint.Dense3
