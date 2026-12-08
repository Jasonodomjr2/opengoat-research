import PEqualNP.Defs.Represents

namespace OpenGoatSprint.FullProfiles
open PEqualNP.CircuitLowerBounds

def rows : List Nat := [186,115,79,208,11,223,168,51]
def table (r c : Fin 8) : Bool := (rows.getD r.val 0).testBit c.val
def gates : List Gate := [
  ⟨.or,[8,9]⟩,
  ⟨.or,[12,15]⟩,
  ⟨.or,[11,16]⟩,
  ⟨.or,[10,14]⟩,
  ⟨.or,[13,16]⟩,
  ⟨.or,[18,19]⟩,
  ⟨.or,[12,20]⟩,
  ⟨.or,[11,13]⟩,
  ⟨.or,[9,17]⟩,
  ⟨.or,[23,24]⟩,
  ⟨.and,[0,25]⟩,
  ⟨.or,[14,22]⟩,
  ⟨.and,[1,27]⟩,
  ⟨.and,[2,21]⟩,
  ⟨.or,[14,17]⟩,
  ⟨.and,[3,30]⟩,
  ⟨.and,[4,18]⟩,
  ⟨.or,[17,21]⟩,
  ⟨.and,[5,33]⟩,
  ⟨.or,[15,23]⟩,
  ⟨.and,[6,35]⟩,
  ⟨.and,[7,22]⟩,
  ⟨.or,[26,28]⟩,
  ⟨.or,[29,38]⟩,
  ⟨.or,[31,39]⟩,
  ⟨.or,[32,40]⟩,
  ⟨.or,[34,41]⟩,
  ⟨.or,[36,42]⟩,
  ⟨.or,[37,43]⟩]
def circuit : Circuit := ⟨gates,44⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem certificate : PEqualNP.Represents.RepSizeAtMost table 29 := by
  refine ⟨circuit, ?_, by decide, by decide⟩
  intro gate hg
  simp only [circuit, gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end OpenGoatSprint.FullProfiles
