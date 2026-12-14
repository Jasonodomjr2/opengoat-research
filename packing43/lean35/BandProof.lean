import Price13Search
namespace Packing43.Seeds.Box13
open Finset

private theorem oneFiber {D T : Finset Tail} (h : Seed13 D T) (s : Finset Tail)
    (sub : s ⊆ T) (u : ℕ) :
    (s.filter fun w => (fiberBit u).testBit (encode w) = true).card ≤ 1 := by
  apply card_le_one.mpr
  intro w hw v hv
  obtain ⟨sw,bw⟩ := mem_filter.mp hw
  obtain ⟨sv,bv⟩ := mem_filter.mp hv
  unfold fiberBit at bw bv
  split at bw
  · simp at bw
  next ne =>
    rw [ite_eq_right ne] at bv
    rw [Nat.testBit_and, Bool.and_eq_true, M_spec, M_spec] at bw bv
    by_contra bad
    have cap := h.sparse w (mem_union_right _ (sub sw)) v (mem_union_right _ (sub sv)) bad
    have eq : firstPlace u = secondPlace u :=
      card_le_one.mp cap (firstPlace u) (mem_filter.mpr ⟨mem_univ _,bw.1.trans bv.1.symm⟩)
        (secondPlace u) (mem_filter.mpr ⟨mem_univ _,bw.2.trans bv.2.symm⟩)
    exact ne (beq_iff_eq.mpr (congrArg Fin.val eq))

theorem bands_ok {D T : Finset Tail} (h : Seed13 D T) (s : Finset Tail)
    (sub : s ⊆ T) (us : List ℕ) :
    (s.filter fun w => (bands us).testBit (encode w) = true).card ≤ us.length := by
  induction us with
  | nil => simp [bands]
  | cons u us ih =>
    have eq : (s.filter fun w => (bands (u::us)).testBit (encode w) = true) =
        (s.filter fun w => (fiberBit u).testBit (encode w) = true) ∪
        (s.filter fun w => (bands us).testBit (encode w) = true) := by
      ext w
      simp only [bands,Nat.testBit_or,Bool.or_eq_true,mem_filter,mem_union,and_or_left]
    rw [eq, List.length_cons, Nat.add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add (oneFiber h s sub u) ih)

end Packing43.Seeds.Box13
