import Final41
import T5Final41
/-
  Bridge41: what is left for the hypothesis `FivePencil` of Final41.lean.  (Jasonodomjr2 / Claude.)

  `ChartBridge` (obligation O3 of VERIFICATION_PLAN.md, NOT proved): in a 27-block packing without
  disjoint pairs, a block with five points of degree 5 yields catalogue rows `A`, `S4`, `S5` (the
  classes of three of those points, in the chart built from the classes of the other two) and a row
  `x` (any further block), with the incidence relations of `five_pencil_chart`.
  `fivePencil_of_bridge`: `ChartBridge` implies `FivePencil`, by the kernel-checked chart theorem.
  `A_41_12_7_of_bridge`: the exact value follows from `ChartBridge` and `NoCore`.
-/
namespace FortyOne
open Finset C41

def ChartBridge : Prop :=
  ∀ F : Fam P, Valid F → #F = 27 → ¬ (bad F).Nonempty →
    ∀ B ∈ F, 5 ≤ #(B.filter fun p => deg F p = 5) →
      ∃ (A S4 S5 : Finset ℕ) (x : ℕ),
        (∀ a ∈ A, a < 1944) ∧ (∀ r ∈ S4, r < 1944) ∧ (∀ r ∈ S5, r < 1944) ∧ x < 1944 ∧
        #A = 4 ∧ #S4 = 4 ∧ #S5 = 4 ∧
        (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ptsOf a &&& ptsOf a' = 0) ∧
        (∀ r ∈ S4, ∀ r' ∈ S4, r ≠ r' → ptsOf r &&& ptsOf r' = 0) ∧
        (∀ r ∈ S5, ∀ r' ∈ S5, r ≠ r' → ptsOf r &&& ptsOf r' = 0) ∧
        (∀ r ∈ S4, ∀ a ∈ A, Single (ptsOf r &&& ptsOf a)) ∧
        (∀ r ∈ S5, ∀ a ∈ A, Single (ptsOf r &&& ptsOf a)) ∧
        (∀ r ∈ S5, ∀ r' ∈ S4, Single (ptsOf r &&& ptsOf r')) ∧
        (∀ a ∈ A, Single (ptsOf x &&& ptsOf a)) ∧
        (∀ r ∈ S4, Single (ptsOf x &&& ptsOf r)) ∧
        (∀ r ∈ S5, Single (ptsOf x &&& ptsOf r))

theorem fivePencil_of_bridge (h : ChartBridge) : FivePencil := by
  intro F hv h27 hb B hB
  by_contra hc
  obtain ⟨A, S4, S5, x, hA, hS4, hS5, hx, cA, c4, c5, dA, d4, d5, mA4, mA5, m45, mxA, mx4, mx5⟩ :=
    h F hv h27 hb B hB (by omega)
  exact five_pencil_chart A S4 S5 x hA hS4 hS5 hx cA c4 c5 dA d4 d5 mA4 mA5 m45 mxA mx4 mx5

theorem A_41_12_7_of_bridge (hb : ChartBridge) (hC : NoCore) :
    IsGreatest {n : ℕ | ∃ C, BinaryCode C ∧ C.card = n} 26 :=
  A_41_12_7_of_computations (fivePencil_of_bridge hb) hC

#print axioms fivePencil_of_bridge
#print axioms A_41_12_7_of_bridge

end FortyOne
