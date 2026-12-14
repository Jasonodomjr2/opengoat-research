import FourCommon

/- Jasonodomjr2 with ChatGPT.
   Reduced search when two disjoint regular pencils have four
   common missed points. The unique absent row in the second pencil
   uses the two first symbols 0 and v, and zero in every tail
   coordinate except α. -/
namespace Packing43
open Finset Normal

def FourSearch : Prop :=
  ∀ (a : Table) (S : Finset Ix), Normalized a S → (markSet a S).card = 5 →
    ∀ (α v : Fin 6), v ≠ 0 →
    ((S.card = 21 ∧ leave a S ≤ 24 ∧
       leave a (S \ markSet a S) ≤ 16) ∨
      (S.card = 20 ∧ leave a S ≤ 18 ∧ leave a (S \ markSet a S) ≤ 10)) →
    S.card ≤ (permutations a S).card + 9 →
    (∀ i ∈ S \ markSet a S, (if a i 0 = v then 1 else 0) +
      ((univ.erase α).filter fun j => tail (a i) j = 0).card ≤ 1) → False

end Packing43
