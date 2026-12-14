import Step13
import Price13Final
import SixCover13
import DegreeSix

/- Jasonodomjr2 with ChatGPT. The 24-row array obstruction strengthened
   from ten to thirteen disjoint pairs. -/
namespace Packing43
open Finset Seeds Upgrade Upgrade.ThirtyFour

theorem fourteenMisses : No13 := no13_of_cases no13 noSix24Big

theorem pool34 (B : Fin 34 → Finset Pt)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) (x : Pt) (hx : x ∈ good B) :
    (pool B x).card ≤ 23 ∧ 5 ≤ q B x :=
  poolSmall B size linear (capTransfer B size linear degreeSix (by decide)) fourteenMisses x hx

end Packing43
#print axioms Packing43.fourteenMisses
#print axioms Packing43.pool34
