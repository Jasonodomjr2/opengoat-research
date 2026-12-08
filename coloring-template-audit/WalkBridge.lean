import CompactReduction
import PEqualNP.Outside.L_lib_27714

namespace OpenGoat.ColoringWalks
open PEqualNP.Library PEqualNP.UniformTemplate OpenGoat.CompactColoring
open PEqualNP.Outside.L_lib_25639

abbrev EdgeList := List (Nat × Nat)
def Step (E : EdgeList) (u v : Nat) : Prop := (u,v) ∈ E ∨ (v,u) ∈ E
def Signs (E : EdgeList) (d : Nat → Nat → ℤ) : Prop :=
  ∀ e ∈ E, (d e.1 e.2 = 1 ∨ d e.1 e.2 = -1) ∧ d e.2 e.1 = - d e.1 e.2
def Balanced (E : EdgeList) (d : Nat → Nat → ℤ) (s : Nat) : Prop :=
  ∀ p : Nat → Nat, p s = p 0 → (∀ i < s, Step E (p i) (p (i+1))) →
    (3 : ℤ) ∣ ∑ i ∈ Finset.range s, d (p i) (p (i+1))
def LocalSigns (E : EdgeList) (cap : Nat) : Prop :=
  ∃ d, Signs E d ∧ ∀ s ≤ cap, Balanced E d s
def GlobalSigns (E : EdgeList) : Prop :=
  ∃ d, Signs E d ∧ ∀ s, Balanced E d s

theorem signs_iff (E : EdgeList) :
    GlobalSigns E ↔ ∃ col : Nat → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 :=
  (PEqualNP.Outside.L_lib_27714 E).symm

def edgeList (n m : Nat) : EdgeList :=
  (List.range n).flatMap fun v => ((List.range v).filter fun u => adj m u v).map fun u => (u,v)

theorem mem_edges {n m u v : Nat} :
    (u,v) ∈ edgeList n m ↔ u < v ∧ v < n ∧ adj m u v = true := by
  simp [edgeList, List.mem_flatMap, List.mem_map, List.mem_filter, and_assoc, and_left_comm,
    and_comm]

theorem mask_signs (n m : Nat) :
    GlobalSigns (edgeList n m) ↔ threeCol n m = true := by
  rw [signs_iff]
  constructor
  · rintro ⟨c,h⟩
    apply PEqualNP.Outside.L_lib_25473_aux.C.encode_col (fun i => (c i).val) (fun i _ => (c i).isLt)
    intro u hu v hv e he
    have hc : c u = c v := Fin.ext he
    rcases lt_trichotomy u v with lt | rfl | gt
    · exact h (u,v) (mem_edges.mpr ⟨lt,hv,e⟩) hc
    · simp [adj] at e
    · exact h (v,u) (mem_edges.mpr ⟨gt,hu,(adj_swap m v u).trans e⟩) hc.symm
  · intro h
    obtain ⟨c, bound, proper⟩ := PEqualNP.Outside.L_lib_25473_aux.C.decode_col h
    refine ⟨fun i => ⟨c i % 3, Nat.mod_lt _ (by decide)⟩,?_⟩
    rintro ⟨u,v⟩ he eq
    obtain ⟨lt,hv,e⟩ := mem_edges.mp he
    apply proper u (lt.trans hv) v hv e
    simpa [Nat.mod_eq_of_lt (bound u (lt.trans hv)), Nat.mod_eq_of_lt (bound v hv)] using congrArg Fin.val eq

/-- The exact signed-walk proposal as a language of compact graph words. -/
def signedLanguage : Language Bool := {x | ∃ n m, m < 2^slots n ∧
  x = graphWord n m ∧ GlobalSigns (edgeList n m)}

theorem signed_eq_compact : signedLanguage = graphLanguage := by
  ext x
  rw [encoded_language]
  change (∃ n m, m < 2^slots n ∧ x = graphWord n m ∧ GlobalSigns (edgeList n m)) ↔ _
  simp only [mask_signs]

theorem signed_NPComplete : NPComplete signedLanguage := signed_eq_compact.symm ▸ graph_NPComplete
theorem signed_in_P_iff : signedLanguage ∈ P ↔ P = NP := signed_eq_compact.symm ▸ graph_in_P_iff

/-- Serialize an ordinary list of sorted endpoint pairs into the published input format. -/
def compactOfEdges (n : Nat) (E : EdgeList) : List Bool :=
  serialize n (fun u v => decide ((u,v) ∈ E))

theorem compactOfEdges_iff (n : Nat) (E : EdgeList)
    (bounds : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    compactOfEdges n E ∈ graphLanguage ↔ GlobalSigns E := by
  let edge := fun u v => decide ((u,v) ∈ E)
  let m := ClauseGrid.graphMask n edge
  have spec (u v : Nat) (hu : u < v) (hv : v < n) : adj m u v = true ↔ (u,v) ∈ E := by
    simpa [m,edge] using ClauseGrid.graphMask_spec n edge u v hu hv
  have eqBits : compactOfEdges n E = graphWord n m := by
    apply serialize_eq
    intro v hv u hu
    exact Bool.eq_iff_iff.mpr (by simpa using (spec u v hu hv).symm)
  rw [eqBits, canonical_iff, ← mask_signs, signs_iff, signs_iff]
  have same (e : Nat × Nat) : e ∈ edgeList n m ↔ e ∈ E := by
    obtain ⟨u,v⟩ := e
    rw [mem_edges]
    exact ⟨fun ⟨hu,hv,h⟩ => (spec u v hu hv).mp h, fun h =>
      ⟨(bounds _ h).1,(bounds _ h).2,(spec u v (bounds _ h).1 (bounds _ h).2).mpr h⟩⟩
  simp only [same]

end OpenGoat.ColoringWalks
