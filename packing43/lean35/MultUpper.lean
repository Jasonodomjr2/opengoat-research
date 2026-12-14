import Multiplicity

/- Jasonodomjr2 with ChatGPT. Pairs of universal blocks meeting at a regular
   point are bounded by the total disjointness degree above one. -/
namespace Packing43.Upgrade.ThirtyFour
open Finset
variable (B : Idx → Finset Pt)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (minq : ∀ x ∈ good B, 5 ≤ q B x)

include minq in
theorem multBound (x : Pt) (hx : x ∈ good B) :
    mult B x - 1 ≤ ∑ i ∈ pen B x, (g B i - 1) := by
  have t : (∑ i ∈ pen B x, (g B i + if g B i = 0 then 1 else 0)) =
      ∑ i ∈ pen B x, (1 + (g B i - 1)) := by
    refine sum_congr rfl ?_
    intro i _
    split <;> omega
  have h : ((pen B x).filter fun i => g B i = 0) = zeroRows B ∩ pen B x := by
    ext i
    simp [zeroRows,and_comm]
  have px : (pen B x).card = 6 := (mem_filter.mp hx).2
  rw [sum_add_distrib,sum_add_distrib,← card_filter,h,sum_const,nsmul_eq_mul,Nat.cast_id,px] at t
  have up := minq x hx
  unfold q at up
  unfold mult
  omega


include linear minq in
theorem multByRow (k : Idx) (hk : k ∈ zeroRows B) :
    (∑ x ∈ good B ∩ B k, (mult B x - 1)) ≤ ∑ i, (g B i - 1) := by
  let S := good B ∩ B k
  let D (i : Idx) := g B i - 1
  have t : (∑ x ∈ S, ∑ i ∈ pen B x, D i) = ∑ i, (S ∩ B i).card * D i :=
    weightedIncidences S univ B D
  have h : ∑ x ∈ S, (mult B x - 1) ≤ ∑ x ∈ S, ∑ i ∈ pen B x, D i :=
    sum_le_sum fun x hx => multBound B minq x (mem_inter.mp hx).1
  rw [t] at h
  refine h.trans (sum_le_sum ?_)
  intro i _
  by_cases ki : k = i
  · subst i; simp [D,(mem_filter.mp hk).2]
  have bound : (S ∩ B i).card ≤ 1 :=
    (card_le_card (inter_subset_inter inter_subset_right Subset.rfl)).trans (linear k i ki)
  exact (Nat.mul_le_mul_right _ bound).trans (one_mul _).le

include linear minq in
theorem multUpper : (∑ x ∈ good B, mult B x * (mult B x - 1)) ≤
    (zeroRows B).card * (∑ i, (g B i - 1)) := by
  have dual (k : Idx) : (good B).filter (fun x => k ∈ pen B x) = good B ∩ B k := by
    ext x
    simp [pen]
  have h := weightedIncidences (zeroRows B) (good B) (pen B) (fun x => mult B x - 1)
  simp only [dual] at h
  have bound := sum_le_sum fun k hk => multByRow B linear minq k hk
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at bound
  exact h.symm.le.trans bound

end Packing43.Upgrade.ThirtyFour
#print axioms Packing43.Upgrade.ThirtyFour.multUpper
