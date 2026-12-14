import Defs24

/- Jasonodomjr2 with ChatGPT. For 24 rows with no class of size six,
   normalize two classes of five in the same column. At most four
   other remaining rows can have any given row's first symbol. -/
namespace Packing43.Seeds
open Finset


structure Seed13 (D T : Finset Tail) : Prop where
  seedSize : D.card = 5
  restSize : T.card = 14
  separate : Disjoint D T
  good : ∀ w ∈ D ∪ T, valid true w
  sparse : ∀ w ∈ D ∪ T, ∀ v ∈ D ∪ T, w ≠ v → overlap w v ≤ 1
  deranged : ∀ w ∈ D, ∀ v ∈ D, w ≠ v → overlap w v = 0
  four : 4 ≤ (D.filter Function.Injective).card
  budget : (∑ v ∈ D, excess v) + (∑ w ∈ T, cost D w) ≤ 13
  extra : 2 * ((∑ v ∈ D, excess v) + (∑ w ∈ T, cost D w)) + tailMisses T ≤ 78

end Packing43.Seeds
