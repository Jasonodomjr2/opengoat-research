import Bound34
import By23

/- Jasonodomjr2 with ChatGPT. The only two possible degree profiles at equality. -/
namespace Packing43
open Finset Upgrade Upgrade.ThirtyFour

def frequency34 (B : Fin 34 → Finset Pt) (k : ℕ) :=
  (univ.filter fun x => (pen B x).card = k).card

theorem profile34 (B : Fin 34 → Finset Pt)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) :
    (∀ x, 4 ≤ (pen B x).card ∧ (pen B x).card ≤ 6) ∧
    ((frequency34 B 4 = 0 ∧ frequency34 B 5 = 20 ∧ frequency34 B 6 = 23) ∨
     (frequency34 B 4 = 1 ∧ frequency34 B 5 = 18 ∧ frequency34 B 6 = 24)) := by
  have cap := capTransfer B size linear degreeSix (by decide)
  have extra := excessLimit B size linear cap noTwentyFour
  have rg : frequency34 B 6 = 23 + ∑ x, z B x := regCount B size cap
  have d : ∀ x, 4 ≤ (pen B x).card ∧ (pen B x).card ≤ 6 := by
    intro x
    have ze := (single_le_sum (f := z B) (fun _ _ => Nat.zero_le _) (mem_univ x)).trans extra
    unfold z at ze
    exact ⟨by omega,cap x⟩
  refine ⟨d,?_⟩
  have f4 : frequency34 B 4 = ∑ x, z B x := by
    rw [frequency34,card_filter]
    apply sum_congr rfl
    intro x _
    have := d x
    unfold z
    split <;> omega
  have total : frequency34 B 4 + frequency34 B 5 + frequency34 B 6 = 43 := by
    simp only [frequency34,card_filter,← sum_add_distrib]
    trans ∑ _x : Pt, 1
    · apply sum_congr rfl
      intro x _
      have := d x
      split_ifs <;> omega
    · simp [Pt]
  omega

end Packing43
#print axioms Packing43.profile34
#print axioms Packing43.upper33_of_search
