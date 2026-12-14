import WeakTriangle
import WeakMore

namespace Packing43
open Finset
namespace Low
variable (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
    (few : (exc B).card ≤ 2)
    (x : Pt) (hx : x ∈ reg B)
    (tri : ¬ regTriAt B x)

set_option quotPrecheck false
local notation "N" => neighborhood B x
local notation "A" => (reg B ∩ N)
local notation "L" => (N \ A)

local notation "J" => (univ.filter fun i => j B x i = 2)
local notation "F" => (isolatedLowMate B x)
variable (low : h B x ≤ 2) (tight : h B x + delta B x ≤ 5)

include size linear degree hx in
theorem lowTripleCount (y : Pt) (hy : y ∈ N) :
    2 * ((J).filter fun i => y ∈ B i).card + (N ∩ neighborhood B y).card ≤ 5 := by
  have m := localIncidences B linear N y hy
  rw [filterMiss, sizeSix B size linear x hx, ite_eq_right (missIrr B degree y)] at m
  have t : (∑ i ∈ pencil B y, (N ∩ B i).card) =
      ∑ i ∈ pencil B y, (j B x i + 1) := by
    refine sum_congr rfl ?_
    intro i hi
    have ny : x ∉ B i := fun xi => meeting B i xi (mem_filter.mp hi).2 (mem_filter.mp hy).2
    exact (Nat.sub_add_cancel (offPencil B size linear x hx i ny)).symm
  have lower : (∑ _i ∈ (J).filter (fun i => y ∈ B i), (2 : ℕ)) ≤
      ∑ i ∈ pencil B y, j B x i := by
    refine le_trans (sum_le_sum (g := j B x)
      (fun i hi => le_of_eq (mem_filter.mp (mem_filter.mp hi).1).2.symm)) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
      (fun _ _ _ => Nat.zero_le _)
  rw [t, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at m
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] at lower
  omega

theorem tripleTotal (tiny : ∀ i, j B x i ≤ 2) : (J).card = delta B x := by
  rw [card_filter, deltaAll]
  refine sum_congr rfl ?_
  intro i _
  have := tiny i
  split <;> omega

include size linear degree hx tri low in
theorem tripleRegularBound (nz : 1 ≤ (L).card) (tiny : ∀ i, j B x i ≤ 2) :
    ∀ y ∈ L, (A ∩ neighborhood B y).card ≤ 1 := by
  intro y hy
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨aa, ya⟩ := mem_inter.mp ha
  obtain ⟨ba, yb⟩ := mem_inter.mp hb
  by_contra ne
  have ca := (mem_filter.mp ya).2
  have cb := (mem_filter.mp yb).2
  exact triangleForcesFour B size linear degree x hx tri low nz tiny a b y
    ⟨aa,ba,hy,localLink B size linear degree x y (mem_sdiff.mp hy).1 a aa b ba ne ca cb,ca,cb⟩


include size linear degree tri in
theorem matchingAcross (i : Ix) :
    cut B A A + 2 * (A ∩ B i).card ≤ 2 * (A).card := by
  let D := A \ B i
  let I := A ∩ B i
  have s : D ∪ I = A := sdiff_union_inter _ _
  have d : Disjoint D I := disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_inter.mp b).2
  have z : cut B I I = 0 := by
    refine sum_eq_zero ?_
    intro y hy
    rw [card_eq_zero]
    refine eq_empty_of_forall_notMem ?_
    intro v hv
    obtain ⟨t,m⟩ := mem_inter.mp hv
    exact meeting B i (mem_inter.mp hy).2 (mem_inter.mp t).2 (mem_filter.mp m).2
  have t := cutSplit B A D I d s
  rw [z] at t
  have u := cutSum B A D I d s D
  rw [swapCut B A D, swapCut B I D] at u
  have v := cutBound B D A 1 fun y hy =>
    localMatch B size linear degree x tri y (mem_sdiff.mp hy).1
  have h : D.card + I.card = (A).card := card_sdiff_add_card_inter _ _
  change cut B A A + 2*I.card ≤ _
  omega

include size linear degree hx in
theorem triplesAtLow :
    2 * (∑ i ∈ J, (L ∩ B i).card) + cut B L N ≤ (L).card * 5 := by
  have v := sum_le_sum (s := L) fun y hy =>
    lowTripleCount B size linear degree x hx y (mem_sdiff.mp hy).1
  have t := weightedIncidences L J B (fun _ => 1)
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at v t
  rw [t] at v
  exact v

theorem noOwnerCost (bad : ¬ ∃ i ∈ J, 3 ≤ (A ∩ B i).card) :
    (J).card ≤ ∑ i ∈ J, (L ∩ B i).card := by
  have lo : (∑ _i ∈ J, (1 : ℕ)) ≤ ∑ i ∈ J, (L ∩ B i).card := by
    refine sum_le_sum ?_
    intro i hi
    have v := card_union_le (L ∩ B i) (A ∩ B i)
    rw [← union_inter_distrib_right, sdiff_union_of_subset inter_subset_right] at v
    have h : (N ∩ B i).card - 1 = 2 := (mem_filter.mp hi).2
    by_contra m
    exact bad ⟨i,hi,by omega⟩
  simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using lo


theorem isolateCost : (F).card ≤ cut B A L := by
  have sub : F ⊆ A := filter_subset _ _
  have pos (y : Pt) (hy : y ∈ F) : 1 ≤ (L ∩ neighborhood B y).card := by
    obtain ⟨_,one,zero⟩ := mem_filter.mp hy
    have h := card_union_le (L ∩ neighborhood B y) (A ∩ neighborhood B y)
    rw [← union_inter_distrib_right, sdiff_union_of_subset inter_subset_right] at h
    omega
  have s := (sum_le_sum pos).trans (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => Nat.zero_le _))
  simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using! s

include size linear degree hx tri low tight in
theorem tripleOwner (nz : 1 ≤ (L).card) (tiny : ∀ i, j B x i ≤ 2) :
    (F).card ≤ 1 ∧ (A).card = 5 ∧ ∃ i ∈ J, 3 ≤ (A ∩ B i).card := by
  have regBound := tripleRegularBound B size linear degree x hx tri low nz tiny
  have mixed := cutBound B L A 1 regBound
  have matched := cutBound B A A 1 (localMatch B size linear degree x tri)
  have single := cutSimple B degree L
  have pieces := cutSplit B N L A sdiff_disjoint (sdiff_union_of_subset inter_subset_right)
  have d := pairEq B size linear degree x hx
  rw [chooseSmall B x tiny] at d
  obtain ⟨s,h⟩ := lowCount B size linear degree x hx
  have total := tripleTotal B x tiny
  have add := cutSum B N L A sdiff_disjoint (sdiff_union_of_subset inter_subset_right) L
  rw [swapCut B N L, swapCut B A L] at add
  have l1 : (L).card = 1 := by
    by_contra bad
    have l2 : (L).card = 2 := by omega
    rw [l2] at single
    have none : ¬ ∃ i ∈ J, 3 ≤ (A ∩ B i).card := by
      rintro ⟨i, _, u⟩
      have := matchingAcross B size linear degree x tri i
      omega
    have need := noOwnerCost B x none
    have allTwo (y : Pt) (hy : y ∈ L) : (N ∩ neighborhood B y).card ≤ 2 := by
      have e := card_union_le (L ∩ neighborhood B y) (A ∩ neighborhood B y)
      rw [← union_inter_distrib_right, sdiff_union_of_subset inter_subset_right] at e
      have sub : L ∩ neighborhood B y ⊆ (L).erase y := by
        intro z hz
        obtain ⟨lz, mz⟩ := mem_inter.mp hz
        exact mem_erase.mpr ⟨fun eq => missIrr B degree y (eq ▸ (mem_filter.mp mz).2),lz⟩
      have lt := card_le_card sub
      rw [card_erase_of_mem hy] at lt
      have := regBound y hy
      omega
    have full : (∑ y ∈ L, (N ∩ neighborhood B y).card) = ∑ _y ∈ L, (2 : ℕ) := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id]
      change cut B L N = _
      omega
    have one (y : Pt) (hy : y ∈ L) : ((J).filter fun i => y ∈ B i).card ≤ 1 := by
      have u := (sum_eq_sum_iff_of_le allTwo).mp full y hy
      have v := lowTripleCount B size linear degree x hx y (mem_sdiff.mp hy).1
      omega
    have w := weightedIncidences L J B (fun _ => 1)
    have v := sum_le_sum one
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at w v
    rw [w] at v
    omega
  rw [l1] at single
  have f := isolateCost B x
  rw [swapCut B A L] at f
  refine ⟨by omega, by omega, ?_⟩
  by_contra bad
  have no := noOwnerCost B x bad
  have charge := triplesAtLow B size linear degree x hx
  omega

end Low
end Packing43

