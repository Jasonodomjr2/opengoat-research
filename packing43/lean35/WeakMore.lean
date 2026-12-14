import WeakDefs
namespace Packing43
open Finset

def isolatedLowMate (B : Blocks) (x : Pt) : Finset Pt :=
  (reg B ∩ neighborhood B x).filter fun y =>
    (neighborhood B x ∩ neighborhood B y).card = 1 ∧
    ((reg B ∩ neighborhood B x) ∩ neighborhood B y).card = 0

def lowWitness (B : Blocks) (x : Pt) (i : Ix) : Prop :=
  (j B x i = 3 ∧ 2 ≤ ((reg B ∩ neighborhood B x) ∩ B i).card) ∨
  (j B x i = 2 ∧ 3 ≤ ((reg B ∩ neighborhood B x) ∩ B i).card)

def nearLo5 (B : Blocks) (x : Pt) : Prop :=
  h B x ≤ 2 ∧ 4 ≤ (reg B ∩ neighborhood B x).card ∧
  (isolatedLowMate B x).card ≤ 1 ∧
  ∃ i, lowWitness B x i ∧
    ((reg B ∩ neighborhood B x).card = 4 → 0 < (isolatedLowMate B x).card →
      j B x i = 3 ∧ 3 ≤ ((reg B ∩ neighborhood B x) ∩ B i).card)

end Packing43
