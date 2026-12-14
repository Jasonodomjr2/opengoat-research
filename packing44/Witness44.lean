import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

/- Seven-element sets on 44 points. Jason Odom (Jasonodomjr2) with ChatGPT.
   The first 32 rows come from the 43-point witness. Each remaining row
   contains the new point 43. The two checks use kernel reduction. -/
namespace Packing44
open Finset

/-- An indexed family of seven-sets, with no repeated pair of points. -/
def HasBlocks (n m : ℕ) : Prop :=
  ∃ B : Fin m → Finset (Fin n), (∀ i, (B i).card = 7) ∧
    ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1

def witness : Fin 38 → Finset (Fin 44) := fun i => match i.val with
  | 0 => {3,8,14,20,26,32,38}
  | 1 => {4,9,15,21,27,33,39}
  | 2 => {1,8,11,21,23,31,35}
  | 3 => {2,9,12,19,24,32,36}
  | 4 => {5,8,17,19,29,33,41}
  | 5 => {6,9,18,20,30,31,42}
  | 6 => {1,3,6,19,22,27,28}
  | 7 => {2,4,7,20,23,25,29}
  | 8 => {3,10,18,21,25,36,41}
  | 9 => {4,11,16,19,26,34,42}
  | 10 => {1,13,16,20,24,39,41}
  | 11 => {2,14,17,21,22,37,42}
  | 12 => {0,15,18,19,23,38,40}
  | 13 => {5,11,15,20,28,36,37}
  | 14 => {6,12,13,21,29,34,38}
  | 15 => {7,10,14,19,30,35,39}
  | 16 => {0,3,7,9,11,13,17}
  | 17 => {4,8,13,22,30,36,40}
  | 18 => {0,8,12,25,28,39,42}
  | 19 => {1,9,10,26,29,37,40}
  | 20 => {5,9,16,22,25,35,38}
  | 21 => {7,8,18,24,27,34,37}
  | 22 => {2,3,5,31,34,39,40}
  | 23 => {0,4,6,32,35,37,41}
  | 24 => {3,12,16,23,30,33,37}
  | 25 => {4,10,17,24,28,31,38}
  | 26 => {2,13,18,26,28,33,35}
  | 27 => {0,14,16,27,29,31,36}
  | 28 => {1,15,17,25,30,32,34}
  | 29 => {5,10,13,23,27,32,42}
  | 30 => {6,11,14,24,25,33,40}
  | 31 => {7,12,15,22,26,31,41}
  | 32 => {0,5,21,24,26,30,43}
  | 33 => {1,7,33,36,38,42,43}
  | 34 => {2,6,8,10,15,16,43}
  | 35 => {9,14,23,28,34,41,43}
  | 36 => {11,18,22,29,32,39,43}
  | 37 => {12,17,20,27,35,40,43}
  | _ => ∅

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem exists38 : HasBlocks 44 38 := by
  refine ⟨witness, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

end Packing44
#print axioms Packing44.exists38
