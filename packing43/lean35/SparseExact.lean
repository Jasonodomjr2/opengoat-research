import Bound13
import NoMatching
import WeakSummary
import SparseDominance
import Penalty34

/- Jasonodomjr2 with ChatGPT.
   A necessary configuration at 34, and the remaining finite premise
   for the alternative proof of 32. -/
namespace Packing43
open Finset Upgrade Upgrade.ThirtyFour

theorem forcedDisjointPair (B : Fin 34 → Finset (Fin 43))
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Disjoint (B i) (B j) ∧ Disjoint (B i) (B k) := by
  have cap := capTransfer B size linear degreeSix (by decide)
  have test : NoTwentyFour := by
    intro A S x sz lin n arr cost
    exact fourteenMisses A S x sz lin n arr (by omega)
  have ex := excessLimit B size linear cap test
  by_contra bad
  refine Matching.noMatching B size linear cap ?_ ex fourteenMisses
  intro i
  by_contra many
  obtain ⟨j,hj,k,hk,ne⟩ := one_lt_card.mp (show 1 < g B i by omega)
  have dij := (mem_filter.mp hj).2
  have dik := (mem_filter.mp hk).2
  apply bad
  refine ⟨i,j,k,?_,?_,ne,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp dij),
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp dik)⟩
  · rintro rfl
    rw [inter_self,size] at dij
    exact (by decide : (7 : ℕ) ≠ 0) dij
  · rintro rfl
    rw [inter_self,size] at dik
    exact (by decide : (7 : ℕ) ≠ 0) dik

theorem no33_of_sparse (test : Sparse.Check) : ¬ HasBlocks 33 := by
  rintro ⟨B,sz,lin⟩
  exact weakSparse B sz lin (degreeSix B sz lin) test fourteenMisses

theorem exact32_of_minimal (test : Sparse.CheckMinimal) :
    HasBlocks 32 ∧ ¬ HasBlocks 33 ∧ Bound 32 ∧ ¬ Bound 31 := by
  have r := no33_of_sparse (Sparse.checkOfMinimal test)
  exact ⟨exists32,r,threshold32.mpr r,bound31_false⟩

end Packing43
#print axioms Packing43.forcedDisjointPair
#print axioms Packing43.no33_of_sparse
#print axioms Packing43.exact32_of_minimal
