import NoMatching
import Penalty34

/- Jasonodomjr2 with ChatGPT. A row meeting every other row must
   avoid the exceptional point. Otherwise all its other points
   have total price 30, exhausting every disjoint pair. -/
namespace Packing43.Upgrade.ThirtyFour
open Finset Matching
variable (B : Idx → Finset Pt)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (cap : ∀ x, (pen B x).card ≤ 6)
    (test : No13)

include linear in
theorem allMeetTotal (i : Idx) (zero : g B i = 0) :
    ∑ x ∈ B i, q B x = ∑ k, g B k := by
  unfold q pen
  rw [weightedIncidences (B i) univ B (g B)]
  refine sum_congr rfl fun k _ => ?_
  by_cases e : i = k
  · subst k; simp [zero]
  have one : (B i ∩ B k).card = 1 := by
    have up := linear i k e
    have pos : (B i ∩ B k).card ≠ 0 := fun bad =>
      (card_ne_zero.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,bad⟩⟩) zero
    omega
  rw [one,one_mul]

include size linear cap test in
theorem noSpecialZero (i : Idx) (zero : g B i = 0) : charge B i = 0 := by
  obtain ⟨excess,budget,_⟩ := constraints B size linear cap test
  by_contra bad
  have c := chargeLimit B i
  have one : (∑ x, z B x) = 1 := by omega
  have six : (good B ∩ B i).card = 6 := by have := rowReg B size linear cap i; omega
  have total := allMeetTotal B linear i zero
  have gsum := gTotal B size linear cap excess
  have floor : ∑ _x ∈ good B ∩ B i, 5 ≤ ∑ x ∈ good B ∩ B i, q B x :=
    sum_le_sum fun x hx => (poolSmall B size linear cap test x (mem_inter.mp hx).1).2
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,six] at floor
  obtain ⟨e,ei,ez⟩ : ∃ e ∈ B i, z B e ≠ 0 := by
    by_contra! none
    exact bad (sum_eq_zero none)
  have en : e ∉ good B ∩ B i := by
    intro h
    exact ez (by rw [z,(mem_filter.mp (mem_inter.mp h).1).2])
  have eq : q B e = 0 := by
    have le := sum_le_sum_of_subset (f:=q B)
      (show insert e (good B ∩ B i) ⊆ B i from insert_subset ei inter_subset_right)
    rw [sum_insert en] at le
    omega
  have free (k : Idx) (pos : g B k ≠ 0) : charge B k = 0 := by
    have out : e ∉ B k := by
      intro h
      have le : g B k ≤ q B e :=
        single_le_sum (f:=g B) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,h⟩)
      omega
    have le := sum_le_sum_of_subset (f:=z B) (subset_erase.mpr ⟨subset_univ (B k),out⟩)
    have t := add_sum_erase univ (z B) (mem_univ e)
    unfold charge
    omega
  have le (k : Idx) (_ : k ∈ univ) : charge B k ≤ penalty B k := by
    have := (chargeLimit B k).trans excess
    by_cases h : g B k = 0
    · unfold penalty
      rw [h]
      split <;> omega
    rw [free k h]
    exact Nat.zero_le _
  have tc := totalCharge B excess
  have b := (sum_eq_sum_iff_of_le le).mp (by
    have := sum_le_sum le
    omega)
  apply noMatching B size linear cap _ excess test
  intro k
  by_contra h
  have t := b k (mem_univ k)
  have c := free k (by omega)
  rw [penalty,c,ite_eq_left rfl] at t
  have pos : 0 < g B k * (g B k - 1) := Nat.mul_pos (by omega) (by omega)
  omega

end Packing43.Upgrade.ThirtyFour
#print axioms Packing43.Upgrade.ThirtyFour.noSpecialZero
