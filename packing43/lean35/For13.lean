import Base
namespace Packing43

def No13 : Prop :=
  ∀ (B : Blocks) (S : Finset Ix) (x : Pt),
    (∀ i, (B i).card = 7) → (∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1) →
    S.card = 24 → arrayAt B S x → edges2 B S ≤ 26 → False

end Packing43
