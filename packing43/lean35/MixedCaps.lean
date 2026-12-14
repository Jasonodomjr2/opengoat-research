import MixedRename
import GridSeed

/- Jasonodomjr2 with ChatGPT. A class can contain at most five
   ordinary permutations, and at most one row through each side of
   the opening. Renaming both axes transports the entire seed. -/
namespace Packing43.Mixed
open Finset Seeds

variable {D T : Finset TRow}

theorem GridSeed.orbitGood (seed : GridSeed D T) : Orbit.Good D := by
  refine ⟨fun w hw => seed.good w (mem_union_left _ hw),?_,?_⟩
  · exact fun w hw e a => seed.ordinary w hw ⟨e,a⟩
  · intro w hw v hv ne
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (seed.deranged w hw v hv ne))

theorem rename_rare (f p : Perm) (fz : f 0 = 0) (pz : p 0 = 0) (r : TRow) :
    rareRow (renameT f p r) ↔ rareRow r := by
  unfold rareRow
  rw [renameT_type]
  by_cases t : r.1 = 0
  · rw [renameT,ite_eq_right (show r.1 ≠ 2 by omega)]
    exact and_congr_right (fun _ => rename_zero_iff f p fz pz _)
  simp [t]

theorem GridSeed.rename (seed : GridSeed D T) (f p : Perm) (fz : f 0 = 0) (pz : p 0 = 0) :
    GridSeed (D.image (renameT f p)) (T.image (renameT f p)) := by
  have inj := renameT_inj f p
  constructor
  · rw [disjoint_iff_inter_eq_empty,← image_inter _ _ inj,
      disjoint_iff_inter_eq_empty.mp seed.separate,image_empty]
  · rw [card_image_of_injective _ inj,card_image_of_injective _ inj]
    exact seed.count
  · rw [←image_union]
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact rename_allowed f p fz pz (seed.good v hv)
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact fun h => seed.ordinary v hv ((rename_rare f p fz pz _).mp h)
  · intro w hw v hv ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    rw [rename_inter f p fz pz]
    exact seed.deranged _ ha _ hb (fun e => ne (congrArg _ e))
  · rw [←image_union]
    intro w hw v hv ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    rw [rename_inter f p fz pz]
    exact seed.sparse _ ha _ hb (fun e => ne (congrArg _ e))
  · rw [sum_image inj.injOn]
    apply le_trans _ seed.cut
    refine sum_le_sum fun w _ => ?_
    rw [gridMiss,filter_image,card_image_of_injective _ inj]
    simp only [rename_inter f p fz pz,gridMiss]
    exact le_rfl
  · obtain ⟨g,paint⟩ := seed.paint
    let G := Function.extend (renameT f p) g (fun _ => 0)
    have eq (w : TRow) : G (renameT f p w) = g w := inj.extend_apply _ _ w
    refine ⟨G,?_⟩
    intro w hw v hv nw nv ne e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    rw [eq,eq] at e
    rw [rename_inter f p fz pz]
    exact paint a ha b hb (fun h => nw ((rename_rare f p fz pz _).mpr h))
      (fun h => nv ((rename_rare f p fz pz _).mpr h)) (fun h => ne (congrArg _ h)) e

namespace Orbit

theorem reject {stage : Array (List TRow)}
    (seed : GridSeed D T) (reach : Reaches D stage) (test : GridReject stage) : False := by
  obtain ⟨E,he,f,p,fz,pz,_,eq⟩ := reach
  apply test E he (T.image (renameT f p))
  rw [eq]
  exact seed.rename f p fz pz

theorem caps (seed : GridSeed D T) :
    count D 0 ≤ 5 ∧ count D 1 ≤ 1 ∧ count D 2 ≤ 1 ∧
      count D 0 + count D 1 + count D 2 = D.card := by
  have good := seed.orbitGood
  refine ⟨?_,?_,?_,?_⟩
  · let P := D.filter fun w => w.1 = 0
    let col := fun w : TRow => w.2 0
    have row (w : TRow) (hw : w ∈ P) : loc 0 (col w) ∈ chart w := by
      obtain ⟨wd,t⟩ := mem_filter.mp hw
      rw [chart,ite_eq_left t,ite_eq_right (good.nr w wd t)]
      exact mem_insert_self _ _
    have inj : Set.InjOn col P := by
      intro a ha b hb he
      by_contra ne
      exact disjoint_left.mp (good.dis _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1 ne)
        (row _ ha) (he.symm ▸ row _ hb)
    have sub : P.image col ⊆ univ.erase 0 := by
      intro i hi
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
      obtain ⟨wd,t⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨good.nr w wd t,mem_univ _⟩
    have b := card_le_card sub
    rw [card_image_of_injOn inj,card_erase_of_mem (mem_univ _),card_fin] at b
    exact b
  · apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ad,ta⟩ := mem_filter.mp ha
    obtain ⟨bd,tb⟩ := mem_filter.mp hb
    by_contra ne
    exact disjoint_left.mp (good.dis _ ad _ bd ne)
      (show 37 ∈ chart a by simp [chart,ta]) (by simp [chart,tb])
  · apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ad,ta⟩ := mem_filter.mp ha
    obtain ⟨bd,tb⟩ := mem_filter.mp hb
    by_contra ne
    exact disjoint_left.mp (good.dis _ ad _ bd ne)
      (show 36 ∈ chart a by simp [chart,ta]) (by simp [chart,tb])
  · have e : D.card = ∑ k : Fin 3, count D k :=
      card_eq_sum_card_fiberwise (f:=Prod.fst) (fun _ _ => mem_univ _)
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide] at e
    simpa [Nat.add_assoc] using e.symm

end Orbit
end Packing43.Mixed
#print axioms Packing43.Mixed.Orbit.caps
#print axioms Packing43.Mixed.Orbit.reject
