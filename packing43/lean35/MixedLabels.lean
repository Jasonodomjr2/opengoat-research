import MixedEncoding

/- Jasonodomjr2 with ChatGPT. Encode a core point by a label 0 to 3.
   Label 4 is reserved for a row avoiding the entire core. -/
namespace Packing43.Mixed
open Finset Seeds

variable (B : Blocks) (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (x y u v : Pt) (coreCard : (core B x y).card = 4) (G : Grid B x y u v)

include coreCard in
theorem makeLabels :
    ∃ (tag : Pt → Fin 5) (g : Ix → Fin 5),
    Set.InjOn tag (core B x y) ∧ (∀ z ∈ core B x y, tag z ≠ 4) ∧
    (∀ i ∈ rows B x y u v, g i = 4 ↔ (core B x y ∩ B i).card = 0) ∧
    ∀ z ∈ core B x y, ∀ i ∈ rows B x y u v, g i = tag z ↔ z ∈ B i := by
  classical
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥(core B x y) = 4 by simpa)
  let tag : Pt → Fin 5 := fun z => if hz : z ∈ core B x y then (e ⟨z,hz⟩).castSucc else 4
  have inj : Set.InjOn tag (core B x y) := by
    intro z hz w hw h
    simp only [tag,dite_eq_left (show z ∈ core B x y from hz),dite_eq_left (show w ∈ core B x y from hw)] at h
    exact congrArg Subtype.val (e.injective (Fin.castSucc_injective _ h))
  have ne (z : Pt) (hz : z ∈ core B x y) : tag z ≠ 4 := by
    simp only [tag,dite_eq_left hz]
    exact Fin.castSucc_ne_last _
  have one (i : Ix) : ∃ a : Fin 5, i ∈ rows B x y u v →
      (a = 4 ↔ (core B x y ∩ B i).card = 0) ∧
        ∀ z ∈ core B x y, a = tag z ↔ z ∈ B i := by
    by_cases hi : i ∈ rows B x y u v
    · rcases (mem_filter.mp hi).2 with rare | norm
      · refine ⟨4,fun _ => ⟨iff_of_true rfl rare,?_⟩⟩
        intro z hz
        refine iff_of_false (ne z hz).symm ?_
        exact fun h => (card_ne_zero.mpr ⟨z,mem_inter.mpr ⟨hz,h⟩⟩) rare
      obtain ⟨c,hc⟩ := card_eq_one.mp norm.1
      have cm : c ∈ core B x y ∩ B i := by rw [hc]; exact mem_singleton_self c
      obtain ⟨cx,ci⟩ := mem_inter.mp cm
      refine ⟨tag c,fun _ => ⟨iff_of_false (ne c cx) (by omega),?_⟩⟩
      intro z hz
      constructor
      · intro h
        exact (inj cx hz h) ▸ ci
      · intro h
        have mem : z ∈ core B x y ∩ B i := mem_inter.mpr ⟨hz,h⟩
        rw [hc,mem_singleton] at mem
        exact congrArg tag mem.symm
    exact ⟨0,fun h => (hi h).elim⟩
  choose g hg using one
  exact ⟨tag,g,inj,ne,fun i hi => (hg i hi).1,fun z hz i hi => (hg i hi).2 z hz⟩

include size linear coreCard G in
theorem encode : ∃ f g, Encoding B x y u v f g := by
  classical
  obtain ⟨tag,g,inj,tn,rare,decode⟩ := makeLabels B x y u v coreCard
  have fits (i : Ix) : ∃ r, i ∈ rows B x y u v → G.Fit i r := by
    by_cases h : i ∈ rows B x y u v
    · obtain ⟨r,hr⟩ := G.fit i h
      exact ⟨r,fun _ => hr⟩
    exact ⟨(0,id),fun hi => (h hi).elim⟩
  choose f fit using fits
  have share (i : Ix) (hi : i ∈ rows B x y u v) (j : Ix) (hj : j ∈ rows B x y u v)
      (ne : i ≠ j) : g i = g j ↔ ∃ z ∈ core B x y, z ∈ B i ∧ z ∈ B j := by
    constructor
    · intro eq
      by_cases ri : (core B x y ∩ B i).card = 0
      · have rj := (rare j hj).mp (eq.symm.trans ((rare i hi).mpr ri))
        obtain ⟨ui,vi⟩ := G.rare i hi ri
        obtain ⟨uj,vj⟩ := G.rare j hj rj
        exact False.elim ((not_lt.mpr (linear i j ne)) (one_lt_card.mpr
          ⟨u,mem_inter.mpr ⟨ui,uj⟩,v,mem_inter.mpr ⟨vi,vj⟩,G.spec.ne⟩))
      obtain ⟨z,hz⟩ := card_ne_zero.mp ri
      obtain ⟨zc,zi⟩ := mem_inter.mp hz
      exact ⟨z,zc,zi,(decode z zc j hj).mp (eq.symm.trans ((decode z zc i hi).mpr zi))⟩
    · rintro ⟨z,hz,zi,zj⟩
      exact ((decode z hz i hi).mpr zi).trans ((decode z hz j hj).mpr zj).symm
  have eqs (i : Ix) (hi : i ∈ rows B x y u v) (j : Ix) (hj : j ∈ rows B x y u v) :
      (chart (f i) ∩ chart (f j)).card = ((B i ∩ B j) \ core B x y).card := by
    rw [(fit i hi).charted,(fit j hj).charted,G.coded_inter hi hj]
  refine ⟨f,g,⟨?_,fun i hi => (fit i hi).good,
    fun i hi => (rare i hi).trans (fit i hi).rare,rare,fun i hi => (fit i hi).left,
    fun i hi => (fit i hi).right,⟨tag,inj,fun z hz => ⟨tn z hz,decode z hz⟩⟩,share,?_⟩⟩
  · intro i hi j hj eq
    by_contra ne
    have total := card_sdiff_add_card_inter (B i) (core B x y)
    rw [size,inter_comm] at total
    have a := eqs i hi j hj
    have b := eqs i hi i hi
    rw [←eq] at a
    rw [inter_self (s := B i)] at b
    have lt : ((B i ∩ B j) \ core B x y).card ≤ 1 :=
      (card_le_card sdiff_subset).trans (linear i j ne)
    rcases (mem_filter.mp hi).2 with h|h <;> omega
  · intro i hi j hj ne
    rw [eqs i hi j hj,←card_sdiff_add_card_inter (B i ∩ B j) (core B x y)]
    congr 1
    have lt : ((B i ∩ B j) ∩ core B x y).card ≤ 1 :=
      (card_le_card inter_subset_left).trans (linear i j ne)
    have eq : 0 < ((B i ∩ B j) ∩ core B x y).card ↔ g i = g j := by
      rw [share i hi j hj ne,card_pos]
      constructor
      · rintro ⟨z,hz⟩
        exact ⟨z,(mem_inter.mp hz).2,mem_inter.mp (mem_inter.mp hz).1⟩
      · rintro ⟨z,hz,zi,zj⟩
        exact ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨zi,zj⟩,hz⟩⟩
    split <;> omega

end Packing43.Mixed
#print axioms Packing43.Mixed.encode
