import Matching34
import Pool13

/- Jasonodomjr2 with ChatGPT. An exact budget for blocks disjoint from
   more than one other block. This argument uses the 24-row bound only. -/
namespace Packing43.Upgrade.ThirtyFour
open Finset Matching

variable (B : Idx → Finset Pt)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (cap : ∀ x, (pen B x).card ≤ 6)
  (excess : (∑ x, z B x) ≤ 1)
  (minq : ∀ x ∈ good B, 5 ≤ q B x)

/- Off the exceptional pencil the cost is g(g−1). On the pencil
   it is (g−1)², including cost one when g = 0. -/
def penalty (i : Idx) :=
  if charge B i = 0 then g B i * (g B i - 1) else g B i * g B i + 1 - 2 * g B i

def highRows := univ.filter fun i => 2 ≤ g B i

theorem chargeLimit (i : Idx) : charge B i ≤ ∑ x, z B x :=
  sum_le_sum_of_subset (subset_univ _)

include excess in
theorem totalCharge : (∑ i, charge B i) = 4 * ∑ x, z B x := by
  have eq := weightedIncidences (univ : Finset Idx) univ (pen B) (z B)
  have dual (i : Idx) : (univ.filter fun x => i ∈ pen B x) = B i := by ext x; simp [pen]
  simp only [univ_inter,dual] at eq
  unfold charge
  rw [eq,mul_sum]
  refine sum_congr rfl ?_
  intro x _
  by_cases h : 5 ≤ (pen B x).card
  · simp [z,Nat.sub_eq_zero_of_le h]
  rw [show (pen B x).card = 4 by have := loDeg B excess x; omega]

include size linear cap excess in
theorem penaltyRow (i : Idx) :
    (good B ∩ B i).card * g B i + penalty B i = 4 * g B i + charge B i := by
  have r := rowReg B size linear cap i
  have c := (chargeLimit B i).trans excess
  have bound : g B i ≤ 6 := by omega
  have table : ∀ d : Fin 7, ∀ b : Fin 2,
      (5 + b.val - d.val) * d.val +
      (if b.val = 0 then d.val * (d.val - 1) else d.val * d.val + 1 - 2 * d.val) =
      4 * d.val + b.val ∨ 5 + b.val < d.val := by decide
  rw [show (good B ∩ B i).card = 5 + charge B i - g B i by omega]
  exact (table ⟨_,Nat.lt_succ_of_le bound⟩ ⟨_,Nat.lt_succ_of_le c⟩).resolve_right
    (show ¬ 5 + charge B i < g B i by omega)

include size linear cap excess minq in
theorem penaltyBudget :
    (∑ x ∈ good B, (q B x - 5)) + (∑ i, penalty B i) + 9 * (∑ x, z B x) = 13 := by
  have price := sum_congr (s₁ := univ) rfl fun i _ => penaltyRow B size linear cap excess i
  have count : (∑ x ∈ good B, q B x) = ∑ i, (good B ∩ B i).card * g B i :=
    weightedIncidences (good B) univ B (g B)
  have used : (∑ x ∈ good B, (q B x - 5 + 5)) = ∑ x ∈ good B, q B x :=
    sum_congr rfl fun x hx => Nat.sub_add_cancel (minq x hx)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,regCount B size cap] at used
  rw [sum_add_distrib,← count,sum_add_distrib,← mul_sum,totalCharge B excess] at price
  have := gTotal B size linear cap excess
  omega


private theorem penArithmetic : ∀ d : Fin 7, ∀ b : Fin 2, ∀ s : Fin 2, b.val ≤ s.val →
    let p := if b.val = 0 then d.val * (d.val - 1) else d.val * d.val + 1 - 2 * d.val
    ((if 2 ≤ d.val then 2 - s.val else 0) ≤ p) ∧
    ((p + 9 * s.val ≤ 13) →
      d.val + s.val ≤ 4 ∧ (s.val = 1 → 3 ≤ d.val → b.val = 1 ∧ p = 4)) := by
  decide

include size linear cap excess in
private theorem penRowBounds (i : Idx) :
    (if 2 ≤ g B i then 2 - (∑ x, z B x) else 0) ≤ penalty B i ∧
    (penalty B i + 9 * (∑ x, z B x) ≤ 13 →
      g B i + (∑ x, z B x) ≤ 4 ∧
      ((∑ x, z B x) = 1 → 3 ≤ g B i → charge B i = 1 ∧ penalty B i = 4)) := by
  have r := rowReg B size linear cap i
  have c := (chargeLimit B i).trans excess
  have up : g B i ≤ 6 := by omega
  exact penArithmetic ⟨_,Nat.lt_succ_of_le up⟩ ⟨_,Nat.lt_succ_of_le c⟩
    ⟨_,Nat.lt_succ_of_le excess⟩ (chargeLimit B i)

include size linear cap excess minq in
theorem highLimit :
    ((∑ x, z B x) = 0 → (highRows B).card ≤ 6 ∧ ∀ i, g B i ≤ 4) ∧
    ((∑ x, z B x) = 1 → (highRows B).card ≤ 4 ∧ ∀ i, g B i ≤ 3) := by
  have budget := penaltyBudget B size linear cap excess minq
  have lim : ∀ i, g B i + (∑ x, z B x) ≤ 4 := by
    intro i
    have := single_le_sum (f := penalty B) (fun i _ => Nat.zero_le _) (mem_univ i)
    exact ((penRowBounds B size linear cap excess i).2 (by omega)).1
  have h := sum_le_sum (s := univ) fun i _ => (penRowBounds B size linear cap excess i).1
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  change (highRows B).card * (2 - (∑ x, z B x)) ≤ ∑ i, penalty B i at h
  constructor <;> intro hs <;> rw [hs] at h <;>
    exact ⟨by omega,fun i => by have := lim i; omega⟩


include size linear cap excess minq in
theorem tripleCost (one : (∑ x, z B x) = 1) (i : Idx) (big : 3 ≤ g B i) :
    charge B i = 1 ∧ (∀ x ∈ good B, q B x = 5) ∧
      (∀ j, j ≠ i → penalty B j = 0) := by
  have budget := penaltyBudget B size linear cap excess minq
  have le := single_le_sum (f := penalty B) (fun i _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨c,p⟩ := ((penRowBounds B size linear cap excess i).2 (by omega)).2 one big
  refine ⟨c,?_,?_⟩
  · intro x hx
    have := single_le_sum (f := fun y => q B y - 5) (fun i _ => Nat.zero_le _) hx
    have := minq x hx
    omega
  intro j ji
  have h := single_le_sum (f := penalty B) (fun k _ => Nat.zero_le _)
    (show j ∈ univ.erase i from mem_erase.mpr ⟨ji,mem_univ _⟩)
  have := add_sum_erase univ (penalty B) (mem_univ i)
  omega


/- The 24-row bound with thirteen disjoint
    pairs gives both the excess restriction and the exact budget. -/
include size linear cap in
theorem constraints (test : No13) :
    (∑ x, z B x) ≤ 1 ∧
    ((∑ x ∈ good B, (q B x - 5)) + (∑ i, penalty B i) + 9 * (∑ x, z B x) = 13) ∧
    ((∑ x, z B x) = 0 → (highRows B).card ≤ 6 ∧ ∀ i, g B i ≤ 4) ∧
    ((∑ x, z B x) = 1 → (highRows B).card ≤ 4 ∧ ∀ i, g B i ≤ 3) := by
  have floor : ∀ x ∈ good B, 5 ≤ q B x :=
    fun x hx => (poolSmall B size linear cap test x hx).2
  have ex : (∑ x, z B x) ≤ 1 := by
    by_contra bad
    obtain ⟨x,hx,small⟩ := cheap4 B size linear cap (by omega)
    have := floor x hx
    omega
  exact ⟨ex,penaltyBudget B size linear cap ex floor,highLimit B size linear cap ex floor⟩

end Packing43.Upgrade.ThirtyFour
#print axioms Packing43.Upgrade.ThirtyFour.constraints
#print axioms Packing43.Upgrade.ThirtyFour.tripleCost
