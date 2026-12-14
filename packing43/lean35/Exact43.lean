import Binary43
import Split43
import GridFinal

/- Jasonodomjr2 with ChatGPT.
   Local exact result via two finite certificates checked in the kernel.
   Neither the compiled forty-case proof nor an external program
   occurs in the imports of this module. -/
namespace Packing43
open Finset

theorem gridExcluded : Paired.ExcludeGrid :=
  fun _ _ sz s => Mixed.noMixed sz s

theorem packing43_le32 :
    ∀ B : Fin 33 → Finset (Fin 43), (∀ i, (B i).card = 7) →
      (∀ i j, i ≠ j → ((B i).filter fun t => t ∈ B j).card ≤ 1) → False :=
  packing43_le32_of_grid gridExcluded

theorem exact32 : HasBlocks 32 ∧ ¬HasBlocks 33 ∧ Bound 32 ∧ ¬Bound 31 :=
  exact32_of_grid gridExcluded

theorem maximum : IsGreatest {m : ℕ | HasBlocks m} 32 :=
  maximum_of_grid gridExcluded

theorem A43 : IsGreatest {m : ℕ | Binary.HasCode 43 12 7 m} 32 :=
  Binary.codeMaximum maximum

end Packing43
#check Packing43.A43
#check Packing43.exact32
#check Packing43.maximum
#check Packing43.packing43_le32
#print axioms Packing43.exists32
#print axioms Packing43.Sparse.noPure
#print axioms Packing43.Mixed.noMixed
#print axioms Packing43.packing43_le32
#print axioms Packing43.exact32
#print axioms Packing43.maximum
#print axioms Packing43.A43
