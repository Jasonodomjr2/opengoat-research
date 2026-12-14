import Seeds

/- Jasonodomjr2 with ChatGPT. For 24 rows with no class of size six,
   normalize two classes of five in the same column. At most four
   other remaining rows can have any given row's first symbol. -/
namespace Packing43.Seeds
open Finset

def tailMisses (T : Finset Tail) :=
  ∑ w ∈ T, (T.filter fun v => overlap w v = 0).card

structure Seed24 (D T : Finset Tail) : Prop where
  seedSize : D.card = 5
  restSize : T.card = 14
  separate : Disjoint D T
  good : ∀ w ∈ D ∪ T, valid true w
  sparse : ∀ w ∈ D ∪ T, ∀ v ∈ D ∪ T, w ≠ v → overlap w v ≤ 1
  deranged : ∀ w ∈ D, ∀ v ∈ D, w ≠ v → overlap w v = 0
  four : 4 ≤ (D.filter Function.Injective).card
  budget : (∑ w ∈ T, cost D w) ≤ 10
  extra : 2 * (∑ w ∈ T, cost D w) + tailMisses T ≤ 76

end Packing43.Seeds
