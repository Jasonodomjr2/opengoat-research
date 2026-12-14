import Retained
import For13
import High

/- Jasonodomjr2 with ChatGPT.
   The 24-row obstruction with 13 misses bounds every projection. -/
namespace Packing43
open Finset

theorem boundKept13 (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (cap : ∀ y, (pencil B y).card ≤ 6)
    (test : No13) (x : Pt) (hx : x ∈ reg B) :
    (kept B x).card ≤ 24 ∧ ((kept B x).card = 24 → 5 ≤ h B x) := by
  have arr := arrayAtKept B size linear x hx
  have e := keptEdgesSharp B size linear cap (disjointDefectIdentity B size linear cap) x hx
  have hbound : h B x ≤ 6 + defect B := by
    have sm : ∀ d : Fin 7, d.val ≤ 1 + d.val.choose 2 := by decide
    have v : (∑ y ∈ neighborhood B x, deficit B y) ≤
        ∑ y ∈ neighborhood B x, (1 + (deficit B y).choose 2) :=
      sum_le_sum fun y _ => sm ⟨_,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,sizeSix B size linear x hx] at v
    exact v.trans (Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ _)) _)
  constructor
  · by_contra bad
    obtain ⟨S,sub,c⟩ := exists_subset_card_eq (show 25 ≤ (kept B x).card by omega)
    have es := edges2Mono B sub
    obtain ⟨T,ts,tc,et⟩ := edges2_step B size S 26 (by omega) (by omega) (by omega)
    exact test B T x size linear (by omega) (arrayAtSubset B T x arr (ts.trans sub)) et
  · intro rows
    by_contra bad
    exact test B _ x size linear rows arr (by omega)

end Packing43
#print axioms Packing43.boundKept13
