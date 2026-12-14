import WeakOwners
import WeakFinish
import WeakMore

/- Jasonodomjr2 with ChatGPT. One exception is harmless when
   each pair has at most one common regular neighbor. -/
namespace Packing43.Weak
open Finset
variable (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
    (quad : noQuad B)
    (eitherKind : ∀ x ∈ reg B, nearHi B x ∨ nearLo5 B x)

def badLow := (low B).filter fun x =>
  (reg B ∩ neighborhood B x).card = 4 ∧ 0 < (isolatedLowMate B x).card

include degree eitherKind in
theorem lowAdjacent (x : Pt) (hx : x ∈ low B) :
    3 ≤ (low B ∩ neighborhood B x).card ∧
    (x ∉ badLow B → 4 ≤ (low B ∩ neighborhood B x).card) := by
  have xr := (mem_filter.mp hx).1
  have xl := (eitherKind x xr).resolve_left (fun t => by
    have := t.1; have := (mem_filter.mp hx).2; omega)
  have sub : reg B ∩ neighborhood B x ⊆
      (low B ∩ neighborhood B x) ∪ isolatedLowMate B x := by
    intro y hy
    obtain ⟨yr,yn⟩ := mem_inter.mp hy
    rcases eitherKind y yr with high | lo
    · apply mem_union_right
      apply mem_filter.mpr
      have xny : x ∈ reg B ∩ neighborhood B y :=
        mem_inter.mpr ⟨xr,mem_filter.mpr ⟨mem_univ _,missSym B x y (mem_filter.mp yn).2⟩⟩
      have n := high.2.2.1 x xny
      rw [inter_comm] at n
      refine ⟨hy,n,?_⟩
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨z,hz⟩ := card_pos.mp pos
      obtain ⟨z1,z2⟩ := mem_inter.mp hz
      have xz := card_le_one.mp high.2.1 x xny z (mem_inter.mpr ⟨(mem_inter.mp z1).1,z2⟩)
      have mm := (mem_filter.mp (mem_inter.mp z1).2).2
      rw [← xz] at mm
      exact missIrr B degree x mm
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨yr,lo.1⟩,yn⟩)
  have c := (card_le_card sub).trans (card_union_le _ _)
  have := xl.2.1
  have := xl.2.2.1
  refine ⟨by omega,?_⟩
  intro hbad
  by_contra t
  exact hbad (mem_filter.mpr ⟨hx,by omega,by omega⟩)

include size linear degree quad eitherKind in
theorem strongConclusion (lc : (low B).card ≤ 9) (bc : (badLow B).card ≤ 1) : False := by
  apply impossibleHigh B size linear degree
  intro a ha
  apply (eitherKind a ha).resolve_right
  intro t
  have al : a ∈ low B := mem_filter.mpr ⟨ha,t.1⟩
  have many := (lowAdjacent B degree eitherKind a al).1.trans (card_le_card inter_subset_left)
  obtain ⟨x,xh⟩ := card_pos.mp (show 0 < (low B \ badLow B).card from by
    have := le_card_sdiff (badLow B) (low B); omega)
  obtain ⟨xl,xg⟩ := mem_sdiff.mp xh
  have xr := (mem_filter.mp xl).1
  have four := (lowAdjacent B degree eitherKind x xl).2 xg
  let P := (low B ∩ neighborhood B x) \ badLow B
  let T := (low B).erase x
  have p : 3 ≤ P.card := by
    have := le_card_sdiff (badLow B) (low B ∩ neighborhood B x)
    unfold P
    omega
  have cv : (∑ y ∈ P, (T ∩ neighborhood B y).card) =
      ∑ z ∈ T, (P ∩ neighborhood B z).card := by
    simp only [← filterMiss,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun y _ =>
      if_congr ⟨missSym B y z, missSym B z y⟩ rfl rfl
  have lo : ∑ _y ∈ P, 3 ≤ ∑ y ∈ P, (T ∩ neighborhood B y).card := by
    refine sum_le_sum ?_
    intro y hy
    obtain ⟨hy',yg⟩ := mem_sdiff.mp hy
    obtain ⟨yl,yn⟩ := mem_inter.mp hy'
    have fy := (lowAdjacent B degree eitherKind y yl).2 yg
    have sub : (low B ∩ neighborhood B y).erase x ⊆ T ∩ neighborhood B y := by
      intro z hz
      obtain ⟨ne,hz'⟩ := mem_erase.mp hz
      obtain ⟨r,m⟩ := mem_inter.mp hz'
      exact mem_inter.mpr ⟨mem_erase.mpr ⟨ne,r⟩,m⟩
    have b := card_le_card sub
    rw [card_erase_of_mem (show x ∈ low B ∩ neighborhood B y from mem_inter.mpr ⟨xl,mem_filter.mpr ⟨mem_univ _,
      missSym B x y (mem_filter.mp yn).2⟩⟩)] at b
    omega
  have hi : ∑ z ∈ T, (P ∩ neighborhood B z).card ≤ ∑ _z ∈ T, 1 := by
    refine sum_le_sum ?_
    intro z hz
    have hz' := mem_erase.mp hz
    refine le_trans (card_le_card (inter_subset_inter ?_ (Subset.refl _))) (uniqueRegularCommon B size linear quad x xr z
      (mem_filter.mp hz'.2).1 hz'.1.symm)
    intro y hy
    obtain ⟨l,n⟩ := mem_inter.mp (mem_sdiff.mp hy).1
    exact mem_inter.mpr ⟨(mem_filter.mp l).1,n⟩
  have tt : T.card = (low B).card - 1 := card_erase_of_mem xl
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,cv] at lo
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at hi
  omega

include size linear degree quad eitherKind in
theorem finish5 (few : (exc B).card ≤ 2) : False :=
  strongConclusion B size linear degree quad eitherKind
    (lowCard5 B size linear degree few eitherKind) (onlyOne B size linear degree few eitherKind)

end Packing43.Weak
#print axioms Packing43.Weak.finish5
