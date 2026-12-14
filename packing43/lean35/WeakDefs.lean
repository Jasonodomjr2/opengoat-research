import Large
namespace Packing43
open Finset

def regTriAt (B : Blocks) (x : Pt) : Prop :=
  ∃ y ∈ reg B ∩ neighborhood B x, ∃ z ∈ reg B ∩ neighborhood B x,
    ∃ w ∈ reg B ∩ neighborhood B x, missed B y z ∧ missed B y w ∧ missed B z w

def nearHi (B : Blocks) (x : Pt) : Prop :=
  5 ≤ h B x ∧ (reg B ∩ neighborhood B x).card ≤ 1 ∧
  (∀ y ∈ reg B ∩ neighborhood B x, (neighborhood B x ∩ neighborhood B y).card = 1) ∧
  18 ≤ ∑ y ∈ neighborhood B x \ reg B, ((neighborhood B x \ reg B) ∩ neighborhood B y).card

def nearLo (B : Blocks) (x : Pt) : Prop :=
  h B x ≤ 2 ∧ 4 ≤ (reg B ∩ neighborhood B x).card ∧
  (∀ y ∈ reg B ∩ neighborhood B x, (neighborhood B x ∩ neighborhood B y).card = 1 →
      0 < ((reg B ∩ neighborhood B x) ∩ neighborhood B y).card) ∧
  ∃ i, j B x i = 3 ∧ 2 ≤ ((reg B ∩ neighborhood B x) ∩ B i).card

end Packing43
