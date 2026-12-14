import Penalty34

/- Jasonodomjr2 with ChatGPT. In the profile with one degree-four point,
   a block cannot be disjoint from three other blocks. -/
namespace Packing43.Upgrade.ThirtyFour
open Finset Matching
variable (B : Idx → Finset Pt)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (cap : ∀ x, (pen B x).card ≤ 6)
  (minq : ∀ x ∈ good B, 5 ≤ q B x)

include size linear cap minq in
theorem doubleLimit (one : (∑ x, z B x) = 1) (i : Idx) : g B i ≤ 2 := by
  by_contra bad
  have ex := one.le
  have upper := ((highLimit B size linear cap ex minq).2 one).2
  obtain ⟨c,price,plain⟩ := tripleCost B size linear cap ex minq one i (by omega)
  have three : g B i = 3 := by have := upper i; omega
  let U (k : Idx) : ℕ := if g B k = 0 then 1 else 0
  have balance (k : Idx) : g B k + U k = 1 + if k = i then 2 else 0 := by
    by_cases ki : k = i
    · subst k
      simp [U,three]
    have p := plain k ki
    have up := upper k
    have v : g B k = 0 ∨ g B k = 1 ∨ g B k = 2 ∨ g B k = 3 := by omega
    unfold penalty at p
    unfold U
    rcases v with v | v | v | v <;> simp [ki,v] at p ⊢
    all_goals split at p <;> omega
  have six : (∑ k, U k) = 6 := by
    have t := sum_congr (s₁ := univ) rfl fun k _ => balance k
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_fin,
      sum_ite_eq',ite_eq_left (mem_univ _)] at t
    have := gTotal B size linear cap ex
    omega

  let S := good B ∩ B i
  have n : S.card = 3 := by
    have := rowReg B size linear cap i
    unfold S
    omega
  have onPencil (x : Pt) (hx : x ∈ S) : (∑ k ∈ pen B x, U k) = 3 := by
    obtain ⟨xg,xi⟩ := mem_inter.mp hx
    have px : (pen B x).card = 6 := (mem_filter.mp xg).2
    have ix : i ∈ pen B x := mem_filter.mpr ⟨mem_univ _,xi⟩
    have t := sum_congr (s₁ := pen B x) rfl fun k _ => balance k
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,px,
      sum_ite_eq',ite_eq_left ix] at t
    have h := price x xg
    unfold q at h
    omega
  have count : (∑ x ∈ S, ∑ k ∈ pen B x, U k) = ∑ k, (S ∩ B k).card * U k :=
    weightedIncidences S univ B U
  rw [sum_congr rfl onPencil,sum_const,nsmul_eq_mul,Nat.cast_id,n] at count
  have le : ∑ k, (S ∩ B k).card * U k ≤ ∑ k, U k := by
    refine sum_le_sum ?_
    intro k _
    by_cases ik : i = k
    · subst k; simp [U,three]
    have bound : (S ∩ B k).card ≤ 1 :=
      (card_le_card (inter_subset_inter inter_subset_right Subset.rfl)).trans (linear i k ik)
    exact (Nat.mul_le_mul_right _ bound).trans (one_mul _).le
  omega

end Packing43.Upgrade.ThirtyFour
#print axioms Packing43.Upgrade.ThirtyFour.doubleLimit
