import Family46
import Kernel46

namespace Packing46.Review
set_option format.width 180
theorem maximum_packing :
    IsGreatest {m : ℕ | ∃ S : Finset (Finset (Fin 46)), S.card = m ∧
        (∀ B ∈ S, B.card = 7) ∧
        (∀ B ∈ S, ∀ C ∈ S, B ≠ C → (B ∩ C).card ≤ 1)} 45 :=
  transfer KernelContinuation.maximum_46_kernel
end Packing46.Review

#check Packing46.Review.maximum_packing
#print axioms Packing46.Review.maximum_packing
#check Packing46.KernelContinuation.maximum_46_kernel
#print axioms Packing46.KernelContinuation.maximum_46_kernel
#print Packing46.HasBlocks
