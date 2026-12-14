import Penalty34

namespace Packing43.Upgrade.ThirtyFour
open Finset
def zeroRows (B : Idx → Finset Pt) := univ.filter fun i => g B i = 0
def mult (B : Idx → Finset Pt) (x : Pt) := (zeroRows B ∩ pen B x).card
end Packing43.Upgrade.ThirtyFour
