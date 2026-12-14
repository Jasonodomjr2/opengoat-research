import NormalDefs
import Mathlib.Data.Fin.VecNotation

/- Jasonodomjr2 with ChatGPT.
   Explicit 20-row control for the sparse permutation search. -/
namespace Packing43.Control
open Finset Normal

def control : Fin 20 → Word :=
  ![![1, 0, 1, 2, 3, 4, 5],
    ![1, 1, 0, 3, 2, 5, 4],
    ![1, 2, 3, 4, 5, 0, 1],
    ![1, 3, 2, 5, 4, 1, 0],
    ![1, 4, 5, 0, 1, 3, 2],
    ![1, 5, 4, 1, 0, 2, 3],
    ![2, 0, 2, 1, 5, 3, 4],
    ![2, 1, 3, 0, 4, 2, 5],
    ![2, 2, 0, 5, 1, 4, 3],
    ![2, 3, 1, 4, 0, 5, 2],
    ![3, 0, 5, 4, 2, 1, 3],
    ![3, 1, 4, 5, 3, 0, 2],
    ![3, 4, 1, 3, 5, 2, 0],
    ![3, 5, 0, 2, 4, 3, 1],
    ![0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 1, 1, 1, 1],
    ![0, 2, 2, 2, 2, 2, 2],
    ![0, 3, 3, 3, 3, 3, 3],
    ![0, 4, 4, 4, 4, 4, 4],
    ![0, 5, 5, 5, 5, 5, 5]]

set_option maxHeartbeats 3000000 in
theorem controlValid :
    (∀ i j, i ≠ j → agreements (control i) (control j) ≤ 1) ∧
    (∀ i, control i 0 = 0 ↔ 14 ≤ i.val) ∧
    (∀ i, 14 ≤ i.val → ∀ c, tail (control i) c = tail (control i) 0) ∧
    (∀ i, i.val < 14 → ∀ j k, j ≠ k → tail (control i) j ≠ tail (control i) k) ∧
    (∑ i, (univ.filter fun j => agreements (control i) (control j) = 0).card) = 8 := by
  decide +kernel

end Packing43.Control
#print axioms Packing43.Control.controlValid
