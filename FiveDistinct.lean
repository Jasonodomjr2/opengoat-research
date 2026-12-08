import PEqualNP.Defs.Represents

namespace OpenGoatSprint.FiveDistinct
open PEqualNP.CircuitLowerBounds

def rows : List Nat := [38,250,81,156,71,81,38,250]
def table (r c : Fin 8) : Bool := (rows.getD r.val 0).testBit c.val
def gates : List Gate := [
  ⟨.or,[9,13]⟩,
  ⟨.or,[11,15]⟩,
  ⟨.or,[12,17]⟩,
  ⟨.or,[8,14]⟩,
  ⟨.or,[0,6]⟩,
  ⟨.or,[10,16]⟩,
  ⟨.and,[20,21]⟩,
  ⟨.or,[1,7]⟩,
  ⟨.or,[14,16]⟩,
  ⟨.or,[18,24]⟩,
  ⟨.and,[23,25]⟩,
  ⟨.or,[2,5]⟩,
  ⟨.or,[12,19]⟩,
  ⟨.and,[27,28]⟩,
  ⟨.or,[10,18]⟩,
  ⟨.and,[3,30]⟩,
  ⟨.or,[9,10]⟩,
  ⟨.or,[19,32]⟩,
  ⟨.and,[4,33]⟩,
  ⟨.or,[22,26]⟩,
  ⟨.or,[29,35]⟩,
  ⟨.or,[31,36]⟩,
  ⟨.or,[34,37]⟩]
def circuit : Circuit := ⟨gates,38⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem certificate : PEqualNP.Represents.RepSizeAtMost table 23 := by
  refine ⟨circuit, ?_, by decide, by decide⟩
  intro gate hg
  simp only [circuit, gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end OpenGoatSprint.FiveDistinct
