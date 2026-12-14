import Retained
/- Jasonodomjr2 with ChatGPT. Intersections between two regular pencils. -/
namespace Packing43
open Finset
variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ y, (pencil B y).card ≤ 6)
include size linear in
theorem keptHits (x : Pt) (hx : x ∈ reg B) (i : Ix) (hi : i ∈ kept B x)
    (k : Ix) (hk : k ∈ pencil B x) : (B i ∩ B k).card = 1 := by
  obtain ⟨ho, hz⟩ := mem_filter.mp hi
  have hle := linear i k (by rintro rfl; exact (mem_sdiff.mp ho).2 hk)
  rw [jCount B size linear x hx i ho] at hz
  by_contra hne
  have : 0 < ((pencil B x).filter fun q => (B i ∩ B q).card = 0).card :=
    card_pos.mpr ⟨k, mem_filter.mpr ⟨hk, by omega⟩⟩
  omega

include size linear in
theorem completeLower (S : Finset Ix) (y : Pt) (hy : y ∈ reg B) :
    S.card + (kept B y).card ≤
      27 + (cls B S y).card + (completeRows B S (cls B S y)).card := by
  let C := cls B S y
  have sub : C ⊆ S := filter_subset _ _
  have small : (S \ C) ∪ kept B y ⊆ off B y := by
    intro i hi
    rcases mem_union.mp hi with hs | hk
    · obtain ⟨his, hni⟩ := mem_sdiff.mp hs
      exact mem_sdiff.mpr ⟨mem_univ _, fun hp => hni (mem_filter.mpr ⟨his, (mem_filter.mp hp).2⟩)⟩
    · exact (mem_filter.mp hk).1
  have meet : (S \ C) ∩ kept B y ⊆ completeRows B S C := by
    intro i hi
    obtain ⟨hs, hk⟩ := mem_inter.mp hi
    refine mem_filter.mpr ⟨hs, ?_⟩
    intro k hkc
    have hp : k ∈ pencil B y := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hkc).2⟩
    rw [keptHits B size linear y hy i hk k hp]
    decide
  have hu := card_le_card small
  rw [offCard B y hy] at hu
  have hm := card_le_card meet
  have hi := card_union_add_card_inter (S \ C) (kept B y)
  have hd := card_sdiff_add_card_eq_card sub
  change S.card + (kept B y).card ≤ 27 + C.card + (completeRows B S C).card
  omega

include size linear in
theorem activeClass (S : Finset Ix) (hs : 21 ≤ S.card) (y : Pt) (hy : y ∈ reg B)
    (ny : 21 ≤ (kept B y).card) (forbid : ¬ keyClass B S y) :
    (cls B S y).card ≤ 4 := by
  have := completeLower B size linear S y hy
  unfold keyClass at forbid
  omega
end Packing43
