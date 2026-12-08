import PEqualNP.Defs.Represents

namespace OpenGoatSprint.InnerProduct
open PEqualNP.CircuitLowerBounds

def rows : List Nat := [0,170,204,102,240,90,60,150]
def table (r c : Fin 8) : Bool := (rows.getD r.val 0).testBit c.val
def gates : List Gate := [
  ⟨.or,[11,13]⟩,
  ⟨.or,[10,15]⟩,
  ⟨.or,[13,14]⟩,
  ⟨.or,[11,14]⟩,
  ⟨.or,[9,12]⟩,
  ⟨.or,[9,15]⟩,
  ⟨.or,[16,21]⟩,
  ⟨.and,[1,22]⟩,
  ⟨.or,[17,19]⟩,
  ⟨.and,[2,24]⟩,
  ⟨.or,[9,10]⟩,
  ⟨.or,[18,26]⟩,
  ⟨.and,[3,27]⟩,
  ⟨.or,[12,15]⟩,
  ⟨.or,[18,29]⟩,
  ⟨.and,[4,30]⟩,
  ⟨.or,[19,20]⟩,
  ⟨.and,[5,32]⟩,
  ⟨.or,[10,12]⟩,
  ⟨.or,[16,34]⟩,
  ⟨.and,[6,35]⟩,
  ⟨.or,[17,20]⟩,
  ⟨.and,[7,37]⟩,
  ⟨.or,[23,25]⟩,
  ⟨.or,[28,39]⟩,
  ⟨.or,[31,40]⟩,
  ⟨.or,[33,41]⟩,
  ⟨.or,[36,42]⟩,
  ⟨.or,[38,43]⟩]
def circuit : Circuit := ⟨gates,44⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem certificate : PEqualNP.Represents.RepSizeAtMost table 29 := by
  refine ⟨circuit, ?_, by decide, by decide⟩
  intro gate hg
  simp only [circuit, gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end OpenGoatSprint.InnerProduct
