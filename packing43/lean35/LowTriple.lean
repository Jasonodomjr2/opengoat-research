import NoSpecialZero
import Multiplicity

/- Jasonodomjr2 with ChatGPT. Every universal block in the second
   profile contains a point on at least three universal blocks. -/
namespace Packing43.Upgrade.ThirtyFour
open Finset Matching
variable (B : Idx → Finset Pt)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ x, (pen B x).card ≤ 6)
  (test : No13)
  (one : (∑ x, z B x) = 1)

include size linear cap one in
theorem lowPositive (y : Pt) (yg : y ∉ good B) (deg : (pen B y).card = 5) :
    1 ≤ q B y := by
  have t := weightedIncidences (good B) (pen B y) B (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at t
  have a : (∑ x ∈ good B, ((pen B y).filter fun i => x ∈ B i).card)
      ≤ ∑ _x ∈ good B, 1 := by
    refine sum_le_sum ?_
    intro x hx
    have e : ((pen B y).filter fun i => x ∈ B i) = pen B y ∩ pen B x := by
      ext i; simp [pen]
    rw [e]
    exact Matching.dualLinear B linear y x (fun eq => yg (eq.symm ▸ hx))
  rw [t,sum_const,nsmul_eq_mul,Nat.cast_id,regCount B size cap,one] at a
  have lo : ∑ _i ∈ pen B y, 5 ≤ ∑ i ∈ pen B y, ((good B ∩ B i).card + g B i) :=
    sum_le_sum fun i _ => by rw [rowReg B size linear cap i]; omega
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,deg,sum_add_distrib] at lo
  unfold q
  omega

include size linear cap test one in
theorem lowTriple (i : Idx) (zero : g B i = 0) :
    ∃ y ∈ B i, y ∉ good B ∧ (pen B y).card = 5 ∧ 3 ≤ mult B y ∧ 1 ≤ q B y ∧ q B y ≤ 2 := by
  have charge0 := noSpecialZero B size linear cap test i zero
  have five : (good B ∩ B i).card = 5 := by have := rowReg B size linear cap i; omega
  have total := allMeetTotal B linear i zero
  have gsum := gTotal B size linear cap one.le
  obtain ⟨y,yi,yg,low⟩ : ∃ y ∈ B i, y ∉ good B ∧ q B y ≤ 2 := by
    by_contra bad
    have h : ∑ x ∈ B i, (3 + if x ∈ good B then 2 else 0) ≤ ∑ x ∈ B i, q B x := by
      refine sum_le_sum ?_
      intro x hx
      split
      · next h => exact (poolSmall B size linear cap test x h).2
      next h =>
        by_contra t
        exact bad ⟨x,hx,h,by omega⟩
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,size,sum_ite_mem _ _ (fun _ => 2),
      inter_comm,sum_const,nsmul_eq_mul,Nat.cast_id,five] at h
    omega

  have deg : (pen B y).card = 5 := by
    have le : z B y ≤ charge B i := single_le_sum (f:=z B) (fun _ _ => Nat.zero_le _) yi
    unfold z at le
    have h := cap y
    have ne : (pen B y).card ≠ 6 := fun eq => yg (mem_filter.mpr ⟨mem_univ _,eq⟩)
    omega
  refine ⟨y,yi,yg,deg,?_,lowPositive B size linear cap one y yg deg,low⟩
  have a : ∑ _k ∈ pen B y, 1 ≤ ∑ k ∈ pen B y, (g B k + if g B k = 0 then 1 else 0) :=
    sum_le_sum fun k _ => by split <;> omega
  have e : ((pen B y).filter fun k => g B k = 0) = zeroRows B ∩ pen B y := by
    ext k; simp [zeroRows,and_comm]
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,deg,sum_add_distrib,← card_filter,e] at a
  unfold mult
  unfold q at low
  omega

end Packing43.Upgrade.ThirtyFour
#print axioms Packing43.Upgrade.ThirtyFour.lowTriple
