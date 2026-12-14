import Pairs
import High
import Large
import Local
import Packing43

/- Jasonodomjr2 with ChatGPT. All finite hypotheses remain explicit. -/
namespace Packing43
open Finset

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ y, (pencil B y).card ≤ 6)

include size linear cap in
theorem localLimit (test : lemmaB) (x : Pt) (hx : x ∈ reg B) :
    h B x + delta B x ≤ 4 := by
  by_contra bad
  have c := keptCard B size linear cap x hx
  have total := disjointDefectIdentity B size linear cap
  have bound := keptEdges B size linear cap total x hx
  obtain ⟨S, sub, rows, bd⟩ := trimEdges B size _ bound 23 (by decide) (by omega)
  have arr := arrayAtSubset B S x (arrayAtKept B size linear x hx) sub
  obtain ⟨y, key⟩ := highClass B S x size linear rows arr (by omega)
  exact forbidKey B size linear cap test x hx S sub bd (by omega) y key

include cap in
theorem degreeRange (few : defect B ≤ 2) (x : Pt) :
    4 ≤ (pencil B x).card ∧ (pencil B x).card ≤ 6 := by
  have t := single_le_sum (f := fun y => (deficit B y).choose 2)
    (fun y _ => Nat.zero_le _) (mem_univ x)
  have small : (deficit B x).choose 2 ≤ 2 := t.trans few
  have tab : ∀ n : Fin 7, (6 - n.val).choose 2 ≤ 2 → 4 ≤ n.val := by decide
  exact ⟨tab ⟨_, Nat.lt_succ_of_le (cap x)⟩ small, cap x⟩

theorem fewExceptional (few : defect B ≤ 2) : (exc B).card ≤ 2 := by
  have t : (∑ y : Pt, if (pencil B y).card = 4 then 1 else 0) ≤ defect B := by
    refine sum_le_sum ?_
    intro y _
    split
    · rename_i hy; rw [deficit, hy]; decide
    · exact Nat.zero_le _
  rw [← card_filter] at t
  exact t.trans few

include size linear in
theorem lastCount (degree : ∀ x, 4 ≤ (pencil B x).card ∧ (pencil B x).card ≤ 6)
    (noFour : noQuad B) (links : Large.Links B (reg B)) : False := by
  have small : ∀ x ∈ reg B, (reg B ∩ neighborhood B x).card ≤ 2 := by
    intro x hx
    let A := reg B ∩ neighborhood B x
    rcases A.eq_empty_or_nonempty with hA | ⟨y, hy⟩
    · change A.card ≤ 2; rw [hA]; decide
    have sub : A.erase y ⊆ A.filter (missed B y) := by
      intro z hz
      obtain ⟨hne, hm⟩ := mem_erase.mp hz
      obtain ⟨zreg, zn⟩ := mem_inter.mp hm
      obtain ⟨yreg, yn⟩ := mem_inter.mp hy
      refine mem_filter.mpr ⟨hm, (links y yreg z zreg (Ne.symm hne)).2 ?_⟩
      exact card_pos.mpr ⟨x, mem_inter.mpr ⟨
        mem_filter.mpr ⟨mem_univ _, missSym B x y (mem_filter.mp yn).2⟩,
        mem_filter.mpr ⟨mem_univ _, missSym B x z (mem_filter.mp zn).2⟩⟩⟩
    have one := (card_le_card sub).trans (regularMatching B size linear degree noFour x hx y hy)
    rw [card_erase_of_mem hy] at one
    change A.card ≤ 2
    omega
  have u := Large.smallCliques B size linear (Subset.refl _) links small
  have v := regularCount B size degree
  omega

include size linear cap in
theorem eliminateWhenNoQuad (test : lemmaB) (noFour : noQuad B) : False := by
  have lim := localLimit B size linear cap test
  have low := largeDefectBound B size linear cap lim (highPair B size linear cap test)
  have deg := degreeRange B cap low
  have many := keptLower B size linear deg (fewExceptional B low) noFour
  refine lastCount B size linear deg noFour ?_
  intro x hx y hy xy
  exact activePair B size linear cap test x hx (many x hx) y hy xy (many y hy)
end Packing43
#print axioms Packing43.eliminateWhenNoQuad
