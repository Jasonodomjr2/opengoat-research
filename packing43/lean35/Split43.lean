import Paired43
import PureFinal

/- Jasonodomjr2 with ChatGPT. After the permutation certificates only
   the search in a grid with one split point is needed. -/
namespace Packing43
open Finset

theorem allPermutationsExcluded : Paired.ExcludeFive :=
  fun _ _ h c => Sparse.noPure h c

theorem exact32_of_grid (test : Paired.ExcludeGrid) :
    HasBlocks 32 ∧ ¬HasBlocks 33 ∧ Bound 32 ∧ ¬Bound 31 :=
  Paired.exact allPermutationsExcluded test

theorem packing43_le32_of_grid (test : Paired.ExcludeGrid) :
    ∀ B : Fin 33 → Finset (Fin 43), (∀ i, (B i).card = 7) →
      (∀ i j, i ≠ j → ((B i).filter fun t => t ∈ B j).card ≤ 1) → False := by
  intro B sz lin
  apply (exact32_of_grid test).2.1
  refine ⟨B,sz,fun i j h => ?_⟩
  have t : (B i).filter (fun z => z ∈ B j) = B i ∩ B j := by ext z; simp
  rw [← t]
  exact lin i j h

theorem maximum_of_grid (test : Paired.ExcludeGrid) :
    IsGreatest {m : ℕ | HasBlocks m} 32 := by
  have e := exact32_of_grid test
  refine ⟨e.1,?_⟩
  rintro n ⟨B,sz,lin⟩
  by_contra! bigger
  let f : Fin 33 ↪ Fin n := Fin.castLEEmb (by omega)
  exact e.2.1 ⟨fun i => B (f i),fun i => sz (f i),
    fun i j h => lin _ _ (f.injective.ne h)⟩

end Packing43
#print axioms Packing43.allPermutationsExcluded
#print axioms Packing43.exact32_of_grid
