import Bounds46

namespace Packing46.CaseB
open Finset

/-- Any six prescribed lines through the point a and five more prescribed lines
avoiding a that together cover the whole point set forbid a 46-line packing. -/
theorem forbidden_cover {F : Family 46} (sz : Regular F) (lin : Linear F)
    {a : P} {U : Family 6} {V : Family 5}
    (hu : ∀ i, a ∈ U i) (hv : ∀ j, a ∉ V j)
    (cov : ∀ x : P, (∃ i, x ∈ U i) ∨ ∃ j, x ∈ V j)
    (inU : ∀ i, ∃ k, F k = U i) (inV : ∀ j, ∃ k, F k = V j) : False := by
  classical
  choose f hf using inU
  obtain ⟨k, hk, hkf⟩ : ∃ k ∈ pencil F a, k ∉ univ.image f := by
    by_contra! bad
    have sub : pencil F a ⊆ univ.image f := fun k h => bad k h
    have limit := (card_le_card sub).trans card_image_le
    rw [regular_dual sz lin a, card_univ, Fintype.card_fin] at limit
    omega
  have ha := (mem_filter.mp hk).2
  have hku (i) : k ≠ f i := by
    intro eq
    exact hkf (mem_image.mpr ⟨i, mem_univ _, eq.symm⟩)
  have small (j) : (F k ∩ V j).card ≤ 1 := by
    obtain ⟨l, hl⟩ := inV j
    have ne : k ≠ l := by
      intro e
      rw [e, hl] at ha
      exact hv j ha
    rw [← hl]
    exact lin k l ne
  have sub : (F k).erase a ⊆ univ.biUnion (fun j => F k ∩ V j) := by
    intro x hx
    obtain ⟨ne, h⟩ := mem_erase.mp hx
    rcases cov x with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [← hf i] at hi
      have ha' := hu i
      rw [← hf i] at ha'
      exact False.elim (ne (card_le_one_iff.mp (lin k (f i) (hku i))
        (mem_inter.mpr ⟨h, hi⟩) (mem_inter.mpr ⟨ha, ha'⟩)))
    · exact mem_biUnion.mpr ⟨j, mem_univ _, mem_inter.mpr ⟨h, hj⟩⟩
  have cap : ((F k).erase a).card ≤ ∑ _ : Fin 5, 1 :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun j _ => small j))
  rw [card_erase_of_mem ha, sz] at cap
  simp at cap

end Packing46.CaseB

#print axioms Packing46.CaseB.forbidden_cover
