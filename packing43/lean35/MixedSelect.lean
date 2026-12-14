import MixedCuts
import MixedCount
import MixedPressure
import MixedTrim

/- Jasonodomjr2 with ChatGPT. Extract an 18-row instance, retaining
   all five or six rows through a common center with at most three
   disjoint pairs across this class. -/
namespace Packing43.Mixed
open Finset
variable (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (cap : ∀ z, (pencil B z).card ≤ 6)
    (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B)
    (m : missed B x y)
    (four : (neighborhood B x ∩ neighborhood B y).card = 4)
    (u v : Pt) (spec : Special B x y u v)

include size linear cap hx hy m four spec in
theorem fewCostClasses (f : (∑ z ∈ core B x y, deficit B z) = 1) :
    ∃ A ⊆ core B x y, A.card = 3 ∧ ∀ z ∈ A, 5 ≤ (rows B x y u v ∩ pencil B z).card := by
  obtain ⟨t,tc,dt,regs⟩ := lowCore B cap x y f
  obtain ⟨j,hj,zero⟩ := rareExists B size linear cap x hx y hy m four f t tc dt regs
  obtain ⟨uj,vj⟩ := rareBoth B size linear x hx y hy u v spec j hj zero
  refine ⟨(core B x y).erase t,erase_subset _ _,?_,?_⟩
  · rw [card_erase_of_mem tc, show (core B x y).card = 4 from four]
  intro a ha
  have r : (pencil B a).card = 6 := (mem_filter.mp (regs ha)).2
  obtain ⟨ne,ac⟩ := mem_erase.mp ha
  have lo : 5 ≤ (pencil B a \ pencil B t).card := by
    have eq := card_sdiff_add_card_inter (pencil B a) (pencil B t)
    have atMost := dualLinear B linear a t ne
    omega
  refine lo.trans (card_le_card ?_)
  intro i hi
  obtain ⟨ia,it⟩ := mem_sdiff.mp hi
  have na : a ∈ B i := (mem_filter.mp ia).2
  have nt : t ∉ B i := fun h => it (mem_filter.mpr ⟨mem_univ _,h⟩)
  have one : (core B x y ∩ B i).card = 1 := by
    have eq : (core B x y).erase t ∩ B i = core B x y ∩ B i := by
      ext z
      simp only [mem_erase,mem_inter]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => nt (e ▸ h.2),h.1⟩,h.2⟩⟩
    have small := uniqueRegular B size linear x hx y m t regs i
    rw [eq] at small
    exact le_antisymm small (card_pos.mpr ⟨a,mem_inter.mpr ⟨ac,na⟩⟩)
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨coreOuter B x y a ac ia,.inr ⟨one,?_⟩⟩,ia⟩
  rintro ⟨ui,vi⟩
  have ij : i ≠ j := fun e => by rw [e,zero] at one; contradiction
  exact spec.ne (card_le_one.mp (linear i j ij) u (mem_inter.mpr ⟨ui,uj⟩)
    v (mem_inter.mpr ⟨vi,vj⟩))

include size linear cap hx hy m four spec in
theorem chooseCore :
    ∃ z ∈ core B x y, ∃ S ⊆ rows B x y u v, S.card = 18 ∧
      ((S ∩ pencil B z).card = 5 ∨ (S ∩ pencil B z).card = 6) ∧
      pairMiss B (S ∩ pencil B z) S ≤ 3 := by
  let C := core B x y
  let R := rows B x y u v
  have c6 : ∀ z, (part B R z).card ≤ 6 :=
    fun z => (card_le_card inter_subset_right).trans (cap z)
  obtain ⟨many,n⟩ := rowCount B size linear cap x hx y hy m four u v spec
  have pick : ∃ z ∈ C, ((part B R z).card = 5 ∨ (part B R z).card = 6) ∧
      pairMiss B (part B R z) R + 15 ≤ R.card := by
    by_cases good : ∀ z ∈ C, (part B R z).card ≤ 5
    · have bot : R.card = 18 → 3 ≤ (big B C R).card := by
        intro rb
        have pos := corePositive B size linear cap x hx y hy m four
        have f : (∑ z ∈ core B x y, deficit B z) = 1 := by unfold R at rb; omega
        obtain ⟨A,ac,a,large⟩ := fewCostClasses B size linear cap x hx y hy m four u v spec f
        rw [←a]
        exact card_le_card (fun z hz => mem_filter.mpr ⟨ac hz,le_antisymm (good z (ac hz)) (large z hz)⟩)
      have budget : edges2 B R + 62 ≤ 4 * R.card := by
        have cost := rowCost B size linear cap hx hy m four spec
        unfold R
        omega
      have unique : ∀ i ∈ R, (C ∩ B i).card ≤ 1 := by
        intro i hi
        rcases (mem_filter.mp hi).2 with e|e
        · exact e.le.trans (by decide)
        · exact e.1.le
      obtain ⟨z,hz,sz,cut⟩ := pickClass B C R four (rareBound B size linear x hx y hy u v spec)
        unique good many budget bot (fun z hz w hw ne =>
          pairBound B size linear cap hx hy m four spec z w (mem_filter.mp hz).1
            (mem_filter.mp hw).1 ne (mem_filter.mp hz).2 (mem_filter.mp hw).2)
      exact ⟨z,hz,.inl sz,cut⟩
    · push Not at good
      obtain ⟨z,hz,big⟩ := good
      have sz : (part B R z).card = 6 := by have := c6 z; omega
      have cut : pairMiss B (part B R z) R ≤ 3 := sixBound B size linear cap hx hy m four spec z hz sz
      change 18 ≤ R.card at many
      exact ⟨z,hz,.inr sz,by omega⟩
  obtain ⟨z,hz,sz,cut⟩ := pick
  obtain ⟨S,sub,pres,ns,c⟩ := trimCut B (show part B R z ⊆ R from inter_subset_left)
    (partMiss B R z) (c6 z) many cut
  have e : S ∩ pencil B z = part B R z :=
    Subset.antisymm (inter_subset_inter sub Subset.rfl) (subset_inter pres inter_subset_right)
  exact ⟨z,hz,S,sub,ns,by rw [e]; exact sz,by rw [e]; exact c⟩

end Packing43.Mixed
#print axioms Packing43.Mixed.chooseCore
