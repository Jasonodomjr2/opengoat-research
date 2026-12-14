import SparseCost
import SymTables

/- Jasonodomjr2 with ChatGPT. One full label class of permutation
   tails is D, and T contains the remaining tails. Its cut counts
   misses from T to D once. -/
namespace Packing43.Sparse
open Finset Seeds

structure Pure (D T : Finset Tail) (n b c : ℕ) : Prop where
  separate : Disjoint D T
  count : D.card + T.card = n
  perm : ∀ w ∈ D ∪ T, Function.Injective w
  deranged : ∀ w ∈ D, ∀ v ∈ D, w ≠ v → overlap w v = 0
  sparse : ∀ w ∈ D ∪ T, ∀ v ∈ D ∪ T, w ≠ v → overlap w v ≤ 1
  cut : (∑ w ∈ T, tailMiss D w) ≤ c
  budget : ∃ g : Tail → Fin 6, Labeled T g ∧
    2 * (∑ w ∈ T, tailMiss D w) + price T g ≤ 2 * b

def pureCut (k : ℕ) := if k = 3 then 2 else if k = 4 then 4 else 6

def PureCase (D T : Finset Tail) : Prop :=
  (Pure D T 15 6 (pureCut D.card)) ∨
  (4 ≤ D.card ∧ Pure D T 16 8 D.card)

def Reject (stage : Array (List Tail)) : Prop :=
  ∀ E ∈ stage, ∀ T, PureCase E.toFinset T → False

end Packing43.Sparse
