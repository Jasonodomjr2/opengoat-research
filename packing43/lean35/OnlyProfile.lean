import Profile34
import SparseExact
import ZeroEight
import NoEight

/- Jasonodomjr2 with ChatGPT. In a hypothetical example at 34, the
   degree-four profile cannot occur. -/
namespace Packing43
open Finset Upgrade Upgrade.ThirtyFour

theorem onlyProfile34 (B : Fin 34 → Finset (Fin 43))
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) :
    (∀ x, (pen B x).card = 5 ∨ (pen B x).card = 6) ∧
    frequency34 B 5 = 20 ∧ frequency34 B 6 = 23 ∧
    (∑ i, g B i) = 32 ∧ 1 ≤ (highRows B).card ∧ (highRows B).card ≤ 6 ∧
    ∀ i, g B i ≤ 4 := by
  have cap := capTransfer B size linear degreeSix (by decide)
  obtain ⟨ex,_,zero,_⟩ := constraints B size linear cap fourteenMisses
  have none : (∑ x, z B x) = 0 := by
    by_contra bad
    have one : (∑ x, z B x) = 1 := by omega
    exact noEight B size linear cap fourteenMisses one (mustEight B size linear cap fourteenMisses one)
      (fourLow B size linear cap fourteenMisses one)
  have d (x : Pt) : (pen B x).card = 5 ∨ (pen B x).card = 6 := by
    have t := single_le_sum (f := z B) (fun _ _ => Nat.zero_le _) (mem_univ x)
    unfold z at t none
    have := cap x
    omega
  have cnt : frequency34 B 6 = 23 := by
    have t := regCount B size cap
    rw [none,add_zero] at t
    exact t
  have cases := (profile34 B size linear).2
  have total := Matching.gTotal B size linear cap ex
  refine ⟨d,by omega,cnt,by omega,?_,zero none⟩
  by_contra bad
  refine Matching.noMatching B size linear cap ?_ ex fourteenMisses
  intro i
  by_contra many
  have : 0 < (highRows B).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  omega

end Packing43
#print axioms Packing43.onlyProfile34
