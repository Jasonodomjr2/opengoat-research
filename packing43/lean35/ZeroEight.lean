import ZeroCases
import LowTriple

namespace Packing43.Upgrade.ThirtyFour
open Finset Matching
variable (B : Idx → Finset Pt)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (cap : ∀ x, (pen B x).card ≤ 6)
    (test : No13)
    (one : (∑ x, z B x) = 1)

include size linear in
theorem rowMultForSparse (i : Idx) :
    (∑ x ∈ B i, mult B x) ≤ (zeroRows B).card + if g B i = 0 then 6 else 0 := by
  have dual (k : Idx) : (B i).filter (fun x => k ∈ pen B x) = B i ∩ B k := by
    ext x; simp [pen]
  have h := weightedIncidences (zeroRows B) (B i) (pen B) (fun _ => 1)
  simp only [dual,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  have eq : (∑ k ∈ zeroRows B, (B i ∩ B k).card) ≤
      ∑ k ∈ zeroRows B, (1 + if k = i then 6 else 0) := by
    refine sum_le_sum fun k _ => ?_
    by_cases e : k = i
    · subst k; simp [size]
    rw [ite_eq_right e,add_zero]; exact linear i k (Ne.symm e)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,sum_ite_eq'] at eq
  simp only [zeroRows,mem_filter,mem_univ,true_and] at eq
  exact h.symm.le.trans eq

include size linear cap test one in
theorem mustEight : (zeroRows B).card = 8 := by
  have cases := zeroCases B size linear cap test one
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (zeroRows B).card by omega)
  obtain ⟨y,_,ng,deg,three,pos,small⟩ := lowTriple B size linear cap test one i (mem_filter.mp hi).2
  obtain ⟨j,hj,p⟩ : ∃ j ∈ pen B y, g B j ≠ 0 := by
    by_contra! bad
    have eq : q B y = 0 := sum_eq_zero bad
    omega
  have t : (∑ k ∈ pen B y, (g B k + if g B k = 0 then 1 else 0)) =
      ∑ k ∈ pen B y, (1 + (g B k - 1)) :=
    sum_congr rfl fun k _ => by split <;> omega
  have e : ((pen B y).filter fun k => g B k = 0) = zeroRows B ∩ pen B y := by
    ext k; simp [zeroRows,and_comm]
  rw [sum_add_distrib,← card_filter,e,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,deg] at t
  change q B y + mult B y = _ at t
  have extra := single_le_sum (f:=fun k => g B k - 1) (fun _ _ => Nat.zero_le _) hj
  have used : 5 * 1 + (g B j - 1) ≤ q B y + mult B y := (Nat.add_le_add_left extra _).trans t.ge
  have up := rowMultForSparse B size linear j
  rw [ite_eq_right p] at up
  let R := good B ∩ B j
  have bound : R.card ≤ (∑ x ∈ R, mult B x) + (absent B).card := by
    have h : ∑ _x ∈ R, 1 ≤ ∑ x ∈ R, (mult B x + if mult B x = 0 then 1 else 0) :=
      sum_le_sum fun _ _ => by split <;> omega
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,sum_add_distrib,←card_filter] at h
    exact h.trans (Nat.add_le_add_left (card_le_card
      (filter_subset_filter _ (show R ⊆ good B from inter_subset_left))) _)
  have low := sum_le_sum_of_subset (f:=mult B)
    (show insert y R ⊆ B j from insert_subset (mem_filter.mp hj).2 inter_subset_right)
  rw [sum_insert (show y ∉ R from fun h => ng (mem_inter.mp h).1)] at low
  have rg : R.card + g B j = 5 + charge B j := rowReg B size linear cap j
  omega

#print axioms mustEight

include size linear cap test one in
theorem fourLow :
    ∃ y ∉ good B, 4 ≤ mult B y ∧ 1 ≤ q B y ∧ (pen B y).card = 5 := by
  have eight := mustEight B size linear cap test one
  have low : (∑ x ∈ good B, (4 * mult B x)) ≤
      ∑ x ∈ good B, (mult B x * mult B x + 2 + mult B x) := by
    refine sum_le_sum fun x _ => ?_
    have le : mult B x ≤ 6 := (card_le_card (inter_subset_right)).trans (cap x)
    have t : ∀ n : Fin 7, 4*n.val ≤ n.val*n.val+2+n.val := by decide
    exact t ⟨_,Nat.lt_succ_of_le le⟩
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,
    regCount B size cap,one,regularMult B size linear cap test,eight] at low
  have dual (k : Idx) : (good B).filter (fun x => k ∈ pen B x) = good B ∩ B k := by
    ext x; simp [pen]
  have eq := weightedIncidences (zeroRows B) (good B) (pen B) (mult B)
  simp only [dual] at eq
  have lower : 72 ≤ ∑ i ∈ zeroRows B, ∑ x ∈ good B ∩ B i, mult B x := by
    rw [eq]
    exact le_trans (show 72 ≤ ∑ x ∈ good B, mult B x * mult B x by omega) le_rfl
  have each (i : Idx) (hi : i ∈ zeroRows B) : (∑ x ∈ good B ∩ B i, mult B x) ≤ 9 := by
    have minq : ∀ x ∈ good B, 5 ≤ q B x :=
      fun x hx => (poolSmall B size linear cap test x hx).2
    have lim := multByRow B linear minq i hi
    have eq := zeroSum B size linear cap one.le one
    have z := (mem_filter.mp hi).2
    have reg := rowReg B size linear cap i
    have no := noSpecialZero B size linear cap test i z
    have h : (∑ x ∈ good B ∩ B i, mult B x) ≤ ∑ x ∈ good B ∩ B i, (mult B x - 1 + 1) :=
      sum_le_sum fun _ _ => by omega
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at h
    omega
  have tight := (sum_eq_sum_iff_of_le each).mp (le_antisymm (sum_le_sum each)
    (by rw [sum_const,nsmul_eq_mul,Nat.cast_id,eight]; exact lower))
  by_contra bad
  let T := univ.filter fun x => x ∉ good B ∧ mult B x = 3
  have single (i : Idx) (hi : i ∈ zeroRows B) : (T ∩ B i).card = 1 := by
    have z := (mem_filter.mp hi).2
    obtain ⟨y,yi,yg,deg,three,pos,_⟩ := lowTriple B size linear cap test one i z
    have lo : 0 < (T ∩ B i).card := by
      have not4 : ¬ 4 ≤ mult B y := fun h => bad ⟨y,yg,h,pos,deg⟩
      exact card_pos.mpr ⟨y,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,yg,by omega⟩,yi⟩⟩
    have up := rowMultForSparse B size linear i
    rw [eight,ite_eq_left z] at up
    have d : Disjoint (good B ∩ B i) (T ∩ B i) :=
      disjoint_left.mpr fun x hx ht => (mem_filter.mp (mem_inter.mp ht).1).2.1 (mem_inter.mp hx).1
    have b := sum_le_sum_of_subset (f:=mult B)
      (show (good B ∩ B i) ∪ (T ∩ B i) ⊆ B i from union_subset inter_subset_right inter_subset_right)
    have tv : ∑ x ∈ T ∩ B i, mult B x = ∑ _x ∈ T ∩ B i, 3 :=
      sum_congr rfl fun x hx => (mem_filter.mp (mem_inter.mp hx).1).2.2
    rw [sum_union d,tight i hi,tv,sum_const,nsmul_eq_mul,Nat.cast_id] at b
    omega
  have tv : ∑ x ∈ T, mult B x = ∑ _x ∈ T, 3 :=
    sum_congr rfl fun x hx => (mem_filter.mp hx).2.2
  have dualT (k : Idx) : T.filter (fun x => k ∈ pen B x) = T ∩ B k := by
    ext x; simp [pen]
  have e := weightedIncidences (zeroRows B) T (pen B) (fun _ => 1)
  simp only [dualT,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at e
  rw [sum_congr rfl single,sum_const,nsmul_eq_mul,Nat.cast_id,eight] at e
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at tv
  unfold mult at tv
  omega

end Packing43.Upgrade.ThirtyFour
#print axioms Packing43.Upgrade.ThirtyFour.fourLow
