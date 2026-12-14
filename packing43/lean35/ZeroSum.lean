import Multiplicity

/- Jasonodomjr2 with ChatGPT. Count universal rows using excess degrees. -/
namespace Packing43.Upgrade.ThirtyFour
open Finset Matching

theorem zeroSum (B : Idx → Finset Pt)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (cap : ∀ x, (pen B x).card ≤ 6)
    (excess : (∑ x, z B x) ≤ 1) (one : (∑ x, z B x) = 1) :
    (zeroRows B).card = 4 + ∑ i, (g B i - 1) := by
  have v : ∑ i, (g B i + if g B i = 0 then 1 else 0) =
      ∑ i, (1 + (g B i - 1)) := by
    exact sum_congr rfl fun i _ => by split <;> omega
  have := gTotal B size linear cap excess
  rw [sum_add_distrib,sum_add_distrib,← card_filter,sum_const,nsmul_eq_mul,Nat.cast_id,card_fin] at v
  unfold zeroRows
  omega

end Packing43.Upgrade.ThirtyFour
