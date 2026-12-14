import WeakMore
import WeakTriangle

/- Jasonodomjr2 with ChatGPT.
   When a four-point block contains both low points, an isolated
   regular point would leave at most three missed pairs. -/
namespace Packing43.Low
open Finset
variable (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
    (x : Pt) (hx : x ∈ reg B) (tri : ¬ regTriAt B x)

set_option quotPrecheck false
local notation "N" => neighborhood B x
local notation "A" => (reg B ∩ N)
local notation "L" => (N \ A)

include size linear degree hx tri in
theorem fourIsolated
    (low : h B x ≤ 2) (tight : h B x + delta B x ≤ 5)
    (i : Ix) (ji : j B x i = 3)
    (four : (reg B ∩ neighborhood B x).card = 4)
    (two : ((reg B ∩ neighborhood B x) ∩ B i).card ≤ 2) :
    (isolatedLowMate B x).card = 0 := by
  by_contra bad
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
  obtain ⟨ya,one,zero⟩ := mem_filter.mp hy
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (N ∩ neighborhood B y).card by omega)
  obtain ⟨zn,zym⟩ := mem_inter.mp hz
  have yz := (mem_filter.mp zym).2
  have zl : z ∈ L := mem_sdiff.mpr ⟨zn,fun za =>
    (card_ne_zero.mpr ⟨z,mem_inter.mpr ⟨za,zym⟩⟩) zero⟩
  have cnt := lowCount B size linear degree x hx
  have six := sizeSix B size linear x hx
  have four' : (N ∩ B i).card = 4 := by unfold j at ji; omega
  let J := N \ B i
  let K := N ∩ B i
  have jc : J.card = 2 := by
    have := card_sdiff_add_card_inter N (B i)
    unfold J
    omega
  have ja : J ⊆ A := by
    have eq : A \ B i = J := by
      refine eq_of_subset_of_card_le (sdiff_subset_sdiff inter_subset_right (Subset.refl _)) ?_
      have := card_sdiff_add_card_inter A (B i)
      omega
    rw [← eq]
    exact sdiff_subset
  have zi : z ∈ B i := by
    by_contra m
    exact (mem_sdiff.mp zl).2 (ja (mem_sdiff.mpr ⟨zn,m⟩))
  have yj : y ∈ J := mem_sdiff.mpr ⟨(mem_inter.mp ya).2,fun yi => meeting B i yi zi yz⟩
  have lone : cut B (J.erase y) N ≤ (J.erase y).card * 2 := by
    refine cutBound B (J.erase y) N 2 ?_
    intro w hw
    obtain ⟨wy,wj⟩ := mem_erase.mp hw
    have wa := ja wj
    have no : z ∉ neighborhood B w := by
      intro h
      have yw := localLink B size linear degree x z zn y ya w wa wy.symm
        (missSym B _ _ yz) (missSym B _ _ (mem_filter.mp h).2)
      exact (card_ne_zero.mpr ⟨w,mem_inter.mpr ⟨wa,mem_filter.mpr ⟨mem_univ _,yw⟩⟩⟩) zero
    have sub : N ∩ neighborhood B w ⊆ (A ∩ neighborhood B w) ∪ (L).erase z := by
      intro v hv
      obtain ⟨vn,vw⟩ := mem_inter.mp hv
      by_cases a : v ∈ A
      · exact mem_union_left _ (mem_inter.mpr ⟨a,vw⟩)
      · exact mem_union_right _ (mem_erase.mpr
          ⟨fun eq => no (eq ▸ vw),mem_sdiff.mpr ⟨vn,a⟩⟩)
    have q := (card_le_card sub).trans (card_union_le _ _)
    rw [card_erase_of_mem zl] at q
    have := localMatch B size linear degree x tri w wa
    omega
  rw [card_erase_of_mem yj,jc] at lone
  have dis : Disjoint J K := disjoint_left.mpr (fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).2)
  have uni : J ∪ K = N := by
    ext v
    simp only [J,K,mem_union,mem_sdiff,mem_inter]
    by_cases h : v ∈ B i <;> simp [h]
  have empty : cut B K K = 0 := by
    refine sum_eq_zero fun u hu => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro v hv
    obtain ⟨vk,vm⟩ := mem_inter.mp hv
    exact meeting B i (mem_inter.mp hu).2 (mem_inter.mp vk).2 (mem_filter.mp vm).2
  have upper : cut B J N ≤ 3 := by
    unfold cut at lone ⊢
    rw [← sum_erase_add _ _ yj,one]
    omega
  have main := cutSplit B N J K dis uni
  have sum := cutSum B N J K dis uni J
  rw [swapCut B N J,swapCut B K J] at sum
  have p := pairEq B size linear degree x hx
  rw [tightPrice B x i ji (by omega)] at p
  omega

end Packing43.Low
#print axioms Packing43.Low.fourIsolated
