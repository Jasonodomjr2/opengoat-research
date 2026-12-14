import MixedChart

namespace Packing43.Mixed
open Finset Seeds

def rareRow (w : TRow) := w.1 = 0 ∧ w.2 0 = 0

def gridMiss (D : Finset TRow) (w : TRow) :=
  (D.filter fun v => (chart w ∩ chart v).card = 0).card

structure GridSeed (D T : Finset TRow) : Prop where
  separate : Disjoint D T
  count : D.card + T.card = 18
  good : ∀ w ∈ D ∪ T, allowed w
  ordinary : ∀ w ∈ D, ¬ rareRow w
  deranged : ∀ w ∈ D, ∀ v ∈ D, w ≠ v → (chart w ∩ chart v).card = 0
  sparse : ∀ w ∈ D ∪ T, ∀ v ∈ D ∪ T, w ≠ v → (chart w ∩ chart v).card ≤ 1
  cut : (∑ w ∈ T, gridMiss D w) ≤ 3
  paint : ∃ g : TRow → Fin 3, ∀ w ∈ T, ∀ v ∈ T,
    ¬ rareRow w → ¬ rareRow v → w ≠ v → g w = g v → (chart w ∩ chart v).card = 0

def GridReject (stage : Array (List TRow)) : Prop :=
  ∀ E ∈ stage, ∀ T, GridSeed E.toFinset T → False

end Packing43.Mixed
