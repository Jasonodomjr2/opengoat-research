import PEqualNP.Defs.Represents

namespace OpenGoatSprint.Dense4
open PEqualNP.CircuitLowerBounds

def rows : List Nat := [254,253,211,171,103,31,254,253]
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
  ⟨.or,[2,18]⟩,
  ⟨.or,[4,26]⟩,
  ⟨.or,[3,18]⟩,
  ⟨.or,[4,28]⟩,
  ⟨.or,[5,26]⟩,
  ⟨.or,[5,28]⟩,
  ⟨.and,[8,24]⟩,
  ⟨.and,[9,25]⟩,
  ⟨.and,[10,22]⟩,
  ⟨.and,[11,31]⟩,
  ⟨.and,[12,30]⟩,
  ⟨.and,[13,29]⟩,
  ⟨.and,[14,27]⟩,
  ⟨.and,[15,21]⟩,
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

end OpenGoatSprint.Dense4
