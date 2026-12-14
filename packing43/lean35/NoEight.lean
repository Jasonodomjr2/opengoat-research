import EightShape
import Double34
import ZeroSum

/- Jasonodomjr2 with ChatGPT. Eight universal blocks leave no room for
   the last block through a point already on four universal blocks. -/
namespace Packing43.Upgrade.ThirtyFour
open Finset Matching
variable (B : Idx → Finset Pt)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ x, (pen B x).card ≤ 6)
  (test : No13)
  (one : (∑ x, z B x) = 1)
  (eight : (zeroRows B).card = 8)

def debt (x : Pt) := ∑ i ∈ pen B x, charge B i

theorem multEq (shape : ∀ i, g B i - 1 = charge B i) (x : Pt) :
    q B x + mult B x = (pen B x).card + debt B x := by
  have t : (∑ i ∈ pen B x, (g B i + if g B i = 0 then 1 else 0)) =
      ∑ i ∈ pen B x, (1 + charge B i) := by
    refine sum_congr rfl ?_
    intro i _
    rw [← shape]
    split <;> omega
  have h : ((pen B x).filter fun i => g B i = 0) = zeroRows B ∩ pen B x := by
    ext i
    simp [zeroRows,and_comm]
  rw [sum_add_distrib,sum_add_distrib,← card_filter,h,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at t
  exact t

include linear one in
theorem debtBound (x : Pt) (zx : z B x = 0) : debt B x ≤ 1 := by
  have eq := weightedIncidences (pen B x) univ (pen B) (z B)
  have dual (i : Idx) : (univ.filter fun y => i ∈ pen B y) = B i := by ext y; simp [pen]
  simp only [dual] at eq
  unfold debt charge
  rw [eq,← one]
  refine sum_le_sum ?_
  intro y _
  by_cases xy : x = y
  · subst y; simp [zx]
  exact (Nat.mul_le_mul_right _ (Matching.dualLinear B linear x y xy)).trans (one_mul _).le


include one in
theorem rowDebt (k : Idx) (gk : g B k = 1) : 3 ≤ ∑ x ∈ B k, debt B x := by
  have eq : (∑ x ∈ B k, debt B x) = ∑ i, (B k ∩ B i).card * charge B i :=
    weightedIncidences (B k) univ B (charge B)
  have lo : ∑ i, charge B i ≤ ∑ i, ((B k ∩ B i).card * charge B i +
      if (B k ∩ B i).card = 0 then 1 else 0) := by
    refine sum_le_sum ?_
    intro i _
    have := (chargeLimit B i).trans one.le
    split
    · omega
    next h =>
      have := Nat.mul_le_mul_right (charge B i) (show 1 ≤ (B k ∩ B i).card by omega)
      omega
  rw [sum_add_distrib,← eq,← card_filter,totalCharge B one.le] at lo
  unfold g at gk
  rw [gk] at lo
  omega

include linear in
theorem rowMult (k : Idx) (gk : 1 ≤ g B k) :
    (∑ x ∈ B k, mult B x) ≤ (zeroRows B).card := by
  have eq := weightedIncidences (B k) (zeroRows B) B (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at eq
  have dual (x : Pt) : ((zeroRows B).filter fun i => x ∈ B i) = zeroRows B ∩ pen B x := by
    ext i; simp [pen]
  simp only [dual] at eq
  have hi : (∑ i ∈ zeroRows B, (B k ∩ B i).card) ≤ ∑ _i ∈ zeroRows B, 1 := by
    refine sum_le_sum ?_
    intro i hi
    have := (mem_filter.mp hi).2
    exact linear k i (by rintro rfl; omega)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,← eq] at hi
  exact hi


include size linear cap test one eight in
theorem noEight (w : ∃ y ∉ good B, 4 ≤ mult B y ∧ 1 ≤ q B y ∧ (pen B y).card = 5) : False := by
  obtain ⟨shape,prices⟩ := eightShape B size linear cap test one eight
  obtain ⟨y,yg,my,qy,dy⟩ := w
  obtain ⟨k,ky,gk⟩ : ∃ k ∈ pen B y, 1 ≤ g B k := by
    by_contra bad
    have h : q B y = 0 := sum_eq_zero (by
      intro k hk
      by_contra hk'
      exact bad ⟨k,hk,by omega⟩)
    omega
  let S := good B ∩ B k
  have n : S.card = 4 := by
    have := rowReg B size linear cap k
    have := shape k
    unfold S
    omega
  have yi : y ∈ B k := (mem_filter.mp ky).2
  have ys : y ∉ S := fun h => yg (mem_inter.mp h).1
  have sub : insert y S ⊆ B k := insert_subset yi inter_subset_right
  have t := (sum_le_sum_of_subset (f:=mult B) sub).trans (rowMult B linear k gk)
  have reg (x : Pt) (hx : x ∈ S) : mult B x = 1 + debt B x := by
    have xg := (mem_inter.mp hx).1
    have e := multEq B shape x
    rw [prices x xg,show (pen B x).card = 6 from (mem_filter.mp xg).2] at e
    omega
  rw [sum_insert ys,sum_congr rfl reg,sum_add_distrib,sum_const,nsmul_eq_mul,
    Nat.cast_id,n,eight] at t
  have dz : ∑ x ∈ S, debt B x = 0 := by omega

  have ck : charge B k = 0 := by
    obtain ⟨x,xs⟩ := card_pos.mp (show 0 < S.card by omega)
    have h := single_le_sum (f:=debt B) (fun _ _ => Nat.zero_le _) xs
    have u : charge B k ≤ debt B x := single_le_sum (f:=charge B) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨mem_univ _,(mem_inter.mp xs).2⟩)
    omega
  have kk : g B k = 1 := by have := shape k; omega
  have yfree : debt B y = 0 := by
    have inZ : zeroRows B ∩ pen B y ⊆ (pen B y).erase k := by
      intro i hi
      obtain ⟨iz,iy⟩ := mem_inter.mp hi
      have z := (mem_filter.mp iz).2
      exact mem_erase.mpr ⟨by rintro rfl; omega,iy⟩
    have eq := eq_of_subset_of_card_le inZ (by
      rw [card_erase_of_mem ky,dy]
      exact my)
    apply sum_eq_zero
    intro i hi
    by_cases ik : i = k
    · exact ik ▸ ck
    have iz : i ∈ zeroRows B ∩ pen B y := by rw [eq]; exact mem_erase.mpr ⟨ik,hi⟩
    rw [← shape,show g B i = 0 from (mem_filter.mp (mem_inter.mp iz).1).2]
    decide
  have bound : ∑ x ∈ B k \ insert y S, debt B x ≤ ∑ _x ∈ B k \ insert y S, 1 := by
    refine sum_le_sum ?_
    intro x hx
    have le : z B x ≤ charge B k :=
      single_le_sum (f:=z B) (fun _ _ => Nat.zero_le _) (mem_sdiff.mp hx).1
    exact debtBound B linear one x (by omega)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_sdiff_of_subset sub,size,
    card_insert_of_notMem ys,n] at bound
  have eq := sum_sdiff (f:=debt B) sub
  rw [sum_insert ys,yfree,dz] at eq
  have := rowDebt B one k kk
  omega

end Packing43.Upgrade.ThirtyFour
#print axioms Packing43.Upgrade.ThirtyFour.noEight
