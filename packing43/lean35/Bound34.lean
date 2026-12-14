import Step24
import Price24Final
import SixCover24

/- Jasonodomjr2 with ChatGPT. The 24-row obstruction and the 34 upper bound. -/
namespace Packing43
open Finset Seeds

theorem noTwentyFour : NoTwentyFour := no24_of_cases no24 noSix24

theorem no35 : ¬ HasBlocks 35 := upper34_of_array degreeSix noTwentyFour

theorem packing43_le34 :
    ∀ B : Fin 35 → Finset (Fin 43), (∀ i, (B i).card = 7) →
      (∀ i j, i ≠ j → ((B i).filter fun t => t ∈ B j).card ≤ 1) → False := by
  intro B sz lin
  apply no35
  refine ⟨B,sz,fun i j h => ?_⟩
  have t : (B i).filter (fun z => z ∈ B j) = B i ∩ B j := by ext z; simp
  rw [← t]
  exact lin i j h

theorem capacity34 : Bound 34 := upper (by decide) no35

theorem interval32_34 : HasBlocks 32 ∧ ¬ HasBlocks 35 ∧ Bound 34 ∧ ¬ Bound 31 :=
  ⟨exists32,no35,capacity34,bound31_false⟩

end Packing43
#print axioms Packing43.noTwentyFour
#print axioms Packing43.packing43_le34
#print axioms Packing43.interval32_34
