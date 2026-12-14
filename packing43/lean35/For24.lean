import Base
namespace Packing43

def NoTwentyFour : Prop :=
  ∀ (B : Blocks) (S : Finset Ix) (x : Pt),
    (∀ i, (B i).card = 7) → (∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1) →
    S.card = 24 → arrayAt B S x → edges2 B S ≤ 20 → False

end Packing43
