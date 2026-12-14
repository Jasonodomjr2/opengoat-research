import GridDiscount
import GridBand

/- Jasonodomjr2 with ChatGPT. Two specified cells can be shared by
   at most one selected row. Each pair of cells in a certificate
   therefore gives one unit of capacity for a set of inexpensive rows. -/
namespace Packing43.Mixed
open Finset Seeds

variable {D T : Finset TRow} (h : GridSeed D T)

include h in
private theorem oneFiber (s : Finset TRow) (sub : s ⊆ T) (u : ℕ) :
    (s.filter fun w => (fiberBit u).testBit (idNum w) = true).card ≤ 1 := by
  apply card_le_one.mpr
  intro w hw v hv
  obtain ⟨sw,bw⟩ := mem_filter.mp hw
  obtain ⟨sv,bv⟩ := mem_filter.mp hv
  unfold fiberBit at bw bv
  split at bw
  · simp at bw
  next ne =>
    rw [ite_eq_right ne] at bv
    have mw : w ∈ D ∪ T := mem_union_right _ (sub sw)
    have mv : v ∈ D ∪ T := mem_union_right _ (sub sv)
    rw [Nat.testBit_and, Bool.and_eq_true, MCell_ok _ w (h.good _ mw),
      MCell_ok _ w (h.good _ mw)] at bw
    rw [Nat.testBit_and, Bool.and_eq_true, MCell_ok _ v (h.good _ mv),
      MCell_ok _ v (h.good _ mv)] at bv
    by_contra bad
    have eq : firstCell u = secondCell u :=
      card_le_one.mp (h.sparse w mw v mv bad) _ (mem_inter.mpr ⟨bw.1,bv.1⟩)
        _ (mem_inter.mpr ⟨bw.2,bv.2⟩)
    exact ne (beq_iff_eq.mpr (congrArg Fin.val eq))

include h in
theorem bands_ok (s : Finset TRow) (sub : s ⊆ T) (q data : ℕ) :
    (s.filter fun w => (bands q data).testBit (idNum w) = true).card ≤ q := by
  induction q generalizing data with
  | zero => simp [bands]
  | succ q ih =>
    have eq : (s.filter fun w => (bands (q+1) data).testBit (idNum w) = true) =
        (s.filter fun w => (fiberBit (data % 2048)).testBit (idNum w) = true) ∪
        (s.filter fun w => (bands q (data / 2048)).testBit (idNum w) = true) := by
      ext w
      simp only [bands,Nat.testBit_or,Bool.or_eq_true,mem_filter,mem_union,and_or_left]
    rw [eq,Nat.add_comm q]
    exact (card_union_le _ _).trans (Nat.add_le_add (oneFiber h s sub _) (ih _))

include h in
theorem bandLimit_ok {s : Finset TRow} (sub : s ⊆ T) (m : ℕ)
    (hm : ∀ w ∈ s, m.testBit (idNum w) = true)
    (L : List TRow) (hL : L.toFinset = D) (nd : L.Nodup) (k q data : ℕ) :
    s.card * (k+1) ≤ (∑ w ∈ s, gridMiss D w) + bandLimit L m k q data := by
  let H := s.filter fun w => gridMiss D w ≤ k
  let W := H.filter fun w => ¬ (bands q data).testBit (idNum w) = true
  have hsub : H ⊆ T := (filter_subset _ _).trans sub
  have wsub : W ⊆ T := (filter_subset _ _).trans hsub
  have wcnt : W.card ≤ thin 18 ((m &&& atMost k (L.map der)) &&& (usable ^^^ bands q data)) := by
    have small := card_le_card wsub
    apply gridThin_ok h wsub _ _ (by have := h.count; omega)
    intro w hw
    have aw := h.good w (mem_union_right _ (wsub hw))
    obtain ⟨hs,nb⟩ := mem_filter.mp hw
    obtain ⟨hs,bd⟩ := mem_filter.mp hs
    rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,usable_ok w aw,
      Bool.eq_false_iff.mpr nb,hm w hs,(cheap_ok h w (sub hs) L hL nd k).mpr bd]
    rfl
  have hc : H.card ≤ W.card + q := by
    have t := bands_ok h H hsub q data
    have sum := card_filter_add_card_filter_not
      (s:=H) (fun w => (bands q data).testBit (idNum w) = true)
    unfold W
    omega
  have high : (∑ w ∈ s, min (gridMiss D w) k) + s.card ≤
      (∑ w ∈ s, gridMiss D w) + H.card := by
    have num : s.card = ∑ _w ∈ s, (1:ℕ) := by simp
    unfold H
    rw [num,card_filter,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    split <;> omega
  have := cap_ok h sub m hm L hL nd k
  rw [Nat.mul_succ,bandLimit]
  omega

end Packing43.Mixed
#print axioms Packing43.Mixed.bandLimit_ok
