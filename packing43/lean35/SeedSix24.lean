import Seeds
namespace Packing43.Seeds
open Finset

def misses24 (U : Finset Tail) : ℕ :=
  ∑ w ∈ U, (U.filter fun v => overlap w v = 0).card

structure SeedSix24 (D T : Finset Tail) : Prop where
  seedSize : D.card = 4
  restSize : T.card = 14
  separate : Disjoint D T
  good : ∀ w ∈ D ∪ T, valid false w
  sparse : ∀ w ∈ D ∪ T, ∀ v ∈ D ∪ T, w ≠ v → overlap w v ≤ 1
  deranged : ∀ w ∈ D, ∀ v ∈ D, w ≠ v → overlap w v = 0
  budget : ∃ g : Tail → Fin 6,
    (∀ w ∈ D ∪ T, ∀ v ∈ D ∪ T, w ≠ v → g w = g v → overlap w v = 0) ∧
    misses24 (D ∪ T) ≤ 20 + ∑ w ∈ D ∪ T, (((D ∪ T).filter fun v => g w = g v).card - 1)
end Packing43.Seeds
