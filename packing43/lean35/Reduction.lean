import Assembly
import Four
import Five

/- Jasonodomjr2 with ChatGPT. Excluding 33 from the two finite array statements. -/
namespace Packing43
open Finset

theorem no33ByDegree (test : lemmaB) (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (cap : ∀ y, (pencil B y).card ≤ 6) : False := by
  have lim := localLimit B size linear cap test
  have low := largeDefectBound B size linear cap lim (highPair B size linear cap test)
  have deg := degreeRange B cap low
  have common := highCommon B size linear cap test
  have hcap : ∀ x ∈ reg B, h B x ≤ 4 := by
    intro x hx
    have := lim x hx
    omega
  have noFive := excludeFive B size linear deg common hcap
  have noFour := noQuadOfNoFive B size linear deg (fewExceptional B low) common noFive
  exact eliminateWhenNoQuad B size linear cap test noFour

theorem reduction (ha : lemmaA) (hb : lemmaB) : ¬ HasBlocks 33 := by
  rintro ⟨B, size, linear⟩
  exact no33ByDegree hb B size linear (pointDegreeSix B size linear ha)

end Packing43
#print axioms Packing43.reduction
