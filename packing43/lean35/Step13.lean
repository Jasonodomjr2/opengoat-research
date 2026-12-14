import For13
import Orbit13
import Six24Reduce13
import Pair13
import Pool13

namespace Packing43
open Finset Seeds

theorem no13_of_cases
    (five : ∀ E ∈ stage55, ∀ {T}, Seed13 E.toFinset T → False)
    (six : ∀ E ∈ stage64, ∀ {T}, SeedSix24Big E.toFinset T → False) : No13 := by
  have ex : ∀ D T, ¬ Seed13 D T := by
    intro D T seed
    obtain ⟨E,hE,U,p⟩ := reduce13 seed
    exact five E hE p
  intro B S x size linear rows arr budget
  exact no13Array ex B size linear S x arr rows budget
    (no24ofSix13 six B linear S x arr rows budget)

end Packing43
#print axioms Packing43.no13_of_cases
