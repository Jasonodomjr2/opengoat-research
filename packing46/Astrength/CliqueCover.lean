import Bounds46

namespace Packing46.CaseA.Cover
open Finset

/-- The five lines through center a are U. The other lines W witness that
each of the five sets V j is a clique of already covered pairs.
One exceptional point b is allowed to remain uncovered. -/
structure Cert where
  a : P
  b : P
  U : Family 5
  V : Family 5
  W : List (Finset P)

def Good (d : Cert) : Prop :=
  d.a ≠ d.b ∧ (∀ i, d.a ∈ d.U i) ∧ (∀ l ∈ d.W, d.a ∉ l) ∧
  (∀ x : P, x = d.b ∨ (∃ i, x ∈ d.U i) ∨ ∃ j, x ∈ d.V j) ∧
  (∀ j, ∀ x ∈ d.V j, ∀ y ∈ d.V j, x ≠ y →
    ∃ l ∈ d.W, x ∈ l ∧ y ∈ l)

instance (d : Cert) : Decidable (Good d) := by unfold Good; infer_instance

def Present (F : Family 46) (d : Cert) : Prop :=
  (∀ i, ∃ k, F k = d.U i) ∧ (∀ l ∈ d.W, ∃ k, F k = l)

/-- In a 46-line packing there are seven lines through a. At least one
must avoid b and be absent from U. Its other six points must be taken
from five cliques, each contributing at most one point. -/
theorem forbidden {F : Family 46} (sz : Regular F) (lin : Linear F)
    {d : Cert} (good : Good d) (present : Present F d) : False := by
  classical
  obtain ⟨ne, hu, hw, cov, pairs⟩ := good
  obtain ⟨inU, inW⟩ := present
  choose f hf using inU
  have bd := (linear_dual lin d.a d.b ne)
  obtain ⟨k, hk, outside⟩ : ∃ k ∈ pencil F d.a,
      k ∉ univ.image f ∪ (pencil F d.a ∩ pencil F d.b) := by
    by_contra! bad
    have sub : pencil F d.a ⊆ univ.image f ∪ (pencil F d.a ∩ pencil F d.b) :=
      fun k h => bad k h
    have limit := (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le bd))
    rw [regular_dual sz lin d.a, card_univ, Fintype.card_fin] at limit
    omega
  have ha := (mem_filter.mp hk).2
  have hb : d.b ∉ F k := by
    intro h
    exact outside (mem_union_right _ (mem_inter.mpr ⟨hk, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
  have hku (i) : k ≠ f i := by
    intro eq
    exact outside (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, eq.symm⟩))
  have small (j) : (F k ∩ d.V j).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hxk, hxv⟩ := mem_inter.mp hx
    obtain ⟨hyk, hyv⟩ := mem_inter.mp hy
    by_contra hxy
    obtain ⟨l, hl, hxl, hyl⟩ := pairs j x hxv y hyv hxy
    obtain ⟨q, hq⟩ := inW l hl
    have hn : k ≠ q := by
      intro e
      rw [e, hq] at ha
      exact hw l hl ha
    rw [← hq] at hxl hyl
    exact hxy (card_le_one_iff.mp (lin k q hn)
      (mem_inter.mpr ⟨hxk, hxl⟩) (mem_inter.mpr ⟨hyk, hyl⟩))
  have sub : (F k).erase d.a ⊆ univ.biUnion (fun j => F k ∩ d.V j) := by
    intro x hx
    obtain ⟨hxa, h⟩ := mem_erase.mp hx
    rcases cov x with rfl | ⟨i, hi⟩ | ⟨j, hj⟩
    · exact False.elim (hb h)
    · rw [← hf i] at hi
      have ha' := hu i
      rw [← hf i] at ha'
      exact False.elim (hxa (card_le_one_iff.mp (lin k (f i) (hku i))
        (mem_inter.mpr ⟨h, hi⟩) (mem_inter.mpr ⟨ha, ha'⟩)))
    · exact mem_biUnion.mpr ⟨j, mem_univ _, mem_inter.mpr ⟨h, hj⟩⟩
  have cap : ((F k).erase d.a).card ≤ ∑ _ : Fin 5, 1 :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun j _ => small j))
  rw [card_erase_of_mem ha, sz] at cap
  simp at cap

end Packing46.CaseA.Cover
#print axioms Packing46.CaseA.Cover.forbidden
