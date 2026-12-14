import Smaller
import Orbit24
import Six24Reduce
import Pair24
import DegreeSix

namespace Packing43
open Finset Seeds

theorem no24_of_cases
    (five : ∀ E ∈ stage55, ∀ {T}, Seed24 E.toFinset T → False)
    (six : ∀ E ∈ stage64, ∀ {T}, SeedSix24 E.toFinset T → False) : NoTwentyFour := by
  have ex : ∀ D T, ¬ Seed24 D T := by
    intro D T seed
    obtain ⟨E,hE,U,p⟩ := reduce24 seed
    exact five E hE p
  intro B S x size linear rows arr budget
  exact no24Array ex B size linear S x arr rows budget
    (no24ofSix six B linear S x arr rows budget)

theorem no35_of_cases
    (five : ∀ E ∈ stage55, ∀ {T}, Seed24 E.toFinset T → False)
    (six : ∀ E ∈ stage64, ∀ {T}, SeedSix24 E.toFinset T → False) : ¬ HasBlocks 35 :=
  upper34_of_array degreeSix (no24_of_cases five six)

end Packing43
#print axioms Packing43.no35_of_cases
