import ColoringLanguage
import PEqualNP.Outside.L_lib_25639

namespace OpenGoat.CompactColoring
open PEqualNP.Library PEqualNP.UniformTemplate
open PEqualNP.Outside.L_lib_25639
open Words
abbrev Bits := List Bool

/-- Serialize row j in order of the smaller endpoint i, for i < j. -/
def serialize (n : Nat) (edge : Nat → Nat → Bool) : Bits :=
  header n ((List.range n).flatMap fun j => (List.range j).map fun i => edge i j)

/-- A graph whose order and edge queries are polynomial-time computable can be
written in the verifier's encoding in polynomial time, including the header. -/
theorem serialize_time {size : Bits → Nat} {edge : Bits → Nat → Nat → Bool}
    (hn : N id size) (he : EdgeOK edge) :
    ComputableInPolyTime id id (fun x => serialize (size x) (edge x)) := by
  apply realize
  apply wApp hn
  apply wApp (wK [false])
  apply wRange (f := fun j x => (List.range j).map (fun i => edge x i j)) hn
  apply bMap (n := fun y : Nat × Bits => y.1)
      (f := fun i y => edge y.2 i y.1) wIndex
  exact he (wLift (wLift (wId (e := id)))) wIndex (wLift wIndex)

private theorem triangular_order (n m : Nat) :
    (List.range n).flatMap (fun j => (List.range j).map (fun i => m.testBit (slots j+i))) =
      (List.range (slots n)).map m.testBit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih,slots_next,List.range_add]
    simp [List.map_map, Function.comp_def]

theorem serialize_eq {n m : Nat} {e : Nat → Nat → Bool}
    (h : ∀ j < n, ∀ i < j, e i j = adj m i j) : serialize n e = graphWord n m := by
  unfold serialize graphWord
  congr 1
  rw [← triangular_order]
  apply List.flatMap_congr
  intro j hj
  apply List.map_congr_left
  intro i hi
  have ij := List.mem_range.mp hi
  exact (h j (List.mem_range.mp hj) i ij).trans (adj_ordered m ij)

private theorem layout_edge (c : Micro.Code) (p q : Polynomial Nat) (x : Bits)
    (j : Nat) (hj : j < Cook.graphSize c p q x) (i : Nat) (hi : i < j) :
    Cook.edgeAt c p q x i j = adj (ClauseGrid.mask (Cook.layoutFormula c p q x)) i j := by
  simp only [Cook.edgeAt,min_eq_left hi.le,max_eq_right hi.le,bne_iff_ne.mpr hi.ne,Bool.and_true]
  exact Bool.eq_iff_iff.mpr (ClauseGrid.graphMask_spec _ _ i j hi hj).symm

theorem graph_NPHard : NPHard graphLanguage := by
  intro L hL
  obtain ⟨c,p,q,h⟩ := Cook.np_grid hL
  refine ⟨fun x => serialize (Cook.graphSize c p q x) (Cook.edgeAt c p q x),
    serialize_time (graphTime c p q) (edgeTime c p q), ?_⟩
  intro x
  change x ∈ L ↔ serialize (Cook.graphSize c p q x) (Cook.edgeAt c p q x) ∈ graphLanguage
  rw [serialize_eq (layout_edge c p q x), canonical_iff]
  exact h x

/-- Both halves use OpenGoat's machine-based definitions of NP and many-one reduction. -/
theorem graph_NPComplete : NPComplete graphLanguage := ⟨graph_in_NP, graph_NPHard⟩

theorem graph_in_P_iff : graphLanguage ∈ P ↔ P = NP := by
  constructor
  · rintro ⟨d,hd,ht⟩
    apply Set.Subset.antisymm Inclusion.pSubsetNP
    intro L hL
    obtain ⟨f,hf,hr⟩ := graph_NPHard L hL
    exact ⟨fun x => d (f x),fun x => (hr x).trans (hd (f x)),Machines.cpt_comp hf ht⟩
  · intro h; rw [h]; exact graph_in_NP

theorem positive_NPComplete : NPComplete positiveLanguage := by
  refine ⟨positive_in_NP, ?_⟩
  intro L hL
  obtain ⟨c,p,q,h⟩ := Cook.np_grid hL
  refine ⟨fun x => serialize (Cook.graphSize c p q x) (Cook.edgeAt c p q x),
    serialize_time (graphTime c p q) (edgeTime c p q), ?_⟩
  intro x
  change x ∈ L ↔ 0 < count (serialize _ _) ∧ serialize _ _ ∈ graphLanguage
  rw [serialize_eq (layout_edge c p q x), canonical_iff]
  simp only [graphWord, count_header]
  have hn : 0 < Cook.graphSize c p q x := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [and_iff_right hn]
  exact h x

end OpenGoat.CompactColoring
