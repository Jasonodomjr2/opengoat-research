import NoSpecialZero
import MultUpper
import Double34
import ZeroSum

/- Jasonodomjr2 with ChatGPT.
   A sharp second-moment bound applies to the rows meeting all others.
   Each such row contains five regular points. -/
namespace Packing43.Upgrade.ThirtyFour
open Finset Matching
variable (B : Idx → Finset Pt)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (cap : ∀ x, (pen B x).card ≤ 6)
    (test : No13)
    (one : (∑ x, z B x) = 1)

def absent := (good B).filter fun x => mult B x = 0

include size linear cap test in
theorem regularMult : (∑ x ∈ good B, mult B x) = (zeroRows B).card * 5 := by
  have dual (k : Idx) : (good B).filter (fun x => k ∈ pen B x) = good B ∩ B k := by
    ext x; simp [pen]
  have h := weightedIncidences (zeroRows B) (good B) (pen B) (fun _ => 1)
  simp only [dual,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  have eq : ∑ i ∈ zeroRows B, (good B ∩ B i).card = ∑ _i ∈ zeroRows B, 5 := by
    refine sum_congr rfl fun i hi => ?_
    have zero := (mem_filter.mp hi).2
    have a := rowReg B size linear cap i
    have b := noSpecialZero B size linear cap test i zero
    omega
  rw [eq,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  exact h.symm

include size linear cap test one in
theorem zeroCases :
    ((zeroRows B).card = 5 ∧ (absent B).card ≤ 1) ∨
    (((zeroRows B).card = 6 ∨ (zeroRows B).card = 8) ∧ (absent B).card = 0) := by
  have excess : (∑ x, z B x) ≤ 1 := one.le
  have minq : ∀ x ∈ good B, 5 ≤ q B x :=
    fun x hx => (poolSmall B size linear cap test x hx).2
  have d := doubleLimit B size linear cap minq one
  have eq := zeroSum B size linear cap excess one
  have count : (highRows B).card = ∑ i, (g B i - 1) := by
    rw [highRows,card_filter]
    refine sum_congr rfl fun i _ => ?_
    have := d i
    split <;> omega
  have h := ((highLimit B size linear cap excess minq).2 one).1
  have pos : 0 < (highRows B).card := by
    by_contra none
    apply noMatching B size linear cap _ excess test
    intro i
    by_contra bad
    exact none (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
  have hi := multUpper B linear minq
  have lo : (∑ x ∈ good B, (2 * mult B x + if mult B x = 0 then 2 else 0)) ≤
      ∑ x ∈ good B, (mult B x * (mult B x - 1) + 2) := by
    refine sum_le_sum fun x _ => ?_
    have le : mult B x ≤ 6 := (card_le_card (inter_subset_right)).trans (cap x)
    have t : ∀ n : Fin 7, 2*n.val + (if n.val = 0 then 2 else 0) ≤ n.val*(n.val-1)+2 := by decide
    exact t ⟨_,Nat.lt_succ_of_le le⟩
  rw [sum_add_distrib,←mul_sum,regularMult B size linear cap test,←sum_filter,sum_const,
    nsmul_eq_mul,Nat.cast_id,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,
    regCount B size cap,one] at lo
  unfold absent
  rw [←count] at eq hi
  have cases : (highRows B).card = 1 ∨ (highRows B).card = 2 ∨
      (highRows B).card = 3 ∨ (highRows B).card = 4 := by omega
  rcases cases with e|e|e|e <;> rw [e] at hi <;> omega

end Packing43.Upgrade.ThirtyFour
#print axioms Packing43.Upgrade.ThirtyFour.zeroCases
