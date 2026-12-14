import OrbitCover
import PriceFinal
import Upgrade
import Extend

/- Jasonodomjr2 with ChatGPT. The unconditional 35 upper bound and
   the remaining finite hypothesis for 32. -/
namespace Packing43
open Finset

theorem degreeSix : Cap33 := by
  intro B sz lin x
  exact Seeds.pointDegreeSix (Seeds.allSeeds Seeds.noClass5) B sz lin x

theorem no36 : ¬ HasBlocks 36 := upper35_of_cap degreeSix

theorem packing43_le35 :
    ∀ B : Fin 36 → Finset (Fin 43), (∀ i, (B i).card = 7) →
      (∀ i j, i ≠ j → ((B i).filter fun t => t ∈ B j).card ≤ 1) → False := by
  intro B sz lin
  apply no36
  refine ⟨B,sz,fun i j h => ?_⟩
  have t : (B i).filter (fun z => z ∈ B j) = B i ∩ B j := by ext z; simp
  rw [← t]
  exact lin i j h

theorem capacity35 : Bound 35 := upper (by decide) no36

theorem interval32_35 : HasBlocks 32 ∧ ¬ HasBlocks 36 ∧ Bound 35 ∧ ¬ Bound 31 :=
  ⟨exists32,no36,capacity35,bound31_false⟩

theorem no33_of_extension (hb : Normal.SearchB) : ¬ HasBlocks 33 := by
  rintro ⟨B,sz,lin⟩
  exact no33ByDegree (Normal.fromSearchB Normal.canEncode hb) B sz lin (degreeSix B sz lin)

theorem exact32_of_extension (hb : Normal.SearchB) :
    HasBlocks 32 ∧ ¬ HasBlocks 33 ∧ Bound 32 ∧ ¬ Bound 31 :=
  ⟨exists32,no33_of_extension hb,threshold32.mpr (no33_of_extension hb),bound31_false⟩

end Packing43
#print axioms Packing43.degreeSix
#print axioms Packing43.packing43_le35
#print axioms Packing43.interval32_35
#print axioms Packing43.exact32_of_extension
