import SearchSound
import TestFinite
import Lift
import Witness
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace OpenGoat.ModThree
open PEqualNP.MetaComplexity OpenGoat.GateElimination OpenGoat.ModThree.Finite

/-- Complementing the four input bits gives both hard residues from one truth table. -/
theorem hardFour (invert : Bool) (C : BinaryCircuit)
    (hc : Computes 4 (if invert then 1 else 0) C) : 7 ≤ C.size := by
  by_contra! h
  have small : C.gates.length ≤ 4+2 := by change C.gates.length < 7 at h; omega
  have cv : Cover (columnsAt invert) inputs := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    exact ⟨a,List.mem_cons_of_mem 0 ha,invert,rfl⟩
  obtain ⟨p,hp⟩ := output_target invert C hc
  have fit := search_complete (xs := inputs) (ws := columnsAt invert) (by decide) cv C.gates 4 small C.output p
  change search (flip p (evalWords invert C)) 4 inputs = true at fit
  rw [←hp,four_false] at fit
  contradiction

/-- Every MOD3 residue, with either output polarity, needs at least 2n−1 gates for n ≥ 5. -/
theorem modThree_floor_five {n : ℕ} (hn : 5 ≤ n) (r : Fin 3) (C : BinaryCircuit)
    (hc : Computes n r C) : 2*n-1 ≤ C.size := by
  apply liftPair _ hn r C hc
  intro s D hs hd
  have split : ∀ s : Fin 3, s ≠ 2 → s = 0 ∨ s = 1 := by decide
  rcases split s hs with rfl|rfl
  · exact hardFour false D hd
  · exact hardFour true D hd

theorem count_mod_three_floor_five {n s : ℕ} (hn : 5 ≤ n) (r : Fin 3) (p : Bool)
    (h : HasBinarySize n (fun x =>
      decide ((List.ofFn x).count true % 3 = r.val) ^^ p) s) : 2*n-1 ≤ s := by
  obtain ⟨C,hs,hc⟩ := h
  apply Nat.le_trans (modThree_floor_five hn r C _) hs
  refine ⟨p,fun x => ?_⟩
  rw [hc]
  simp only [target,weight_eq_count]
  cases p <;> cases decide ((List.ofFn x).count true % 3 = r.val) <;> rfl

/-- Koolkao's finite-set and shift convention, with the improved right-hand side. -/
theorem shifted_floor {n t s : ℕ} (hn : 5 ≤ n) (ht : t < 3)
    (h : HasBinarySize n (fun x =>
      decide (((Finset.univ.filter (fun j : Fin n => x j = true)).card + t) % 3 = 0)) s) :
    2*n ≤ s+1 := by
  obtain ⟨C,hs,hc⟩ := h
  let r : Fin 3 := ⟨(3-t)%3,Nat.mod_lt _ (by decide)⟩
  have real : Computes n r C := by
    refine ⟨false,fun x => ?_⟩
    have hw : (Finset.univ.filter (fun j : Fin n => x j = true)).card = weight x := by
      rw [Finset.card_filter,weight]
      apply Finset.sum_congr rfl
      intro j _
      cases x j <;> rfl
    change C.eval (List.ofFn x) = decide (weight x % 3 = r.val)
    rw [hc x]
    change decide (((Finset.univ.filter (fun j : Fin n => x j = true)).card + t) % 3 = 0) = _
    rw [hw]
    apply decide_eq_decide.mpr
    have tt : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases tt with rfl|rfl|rfl <;> dsimp [r] <;> omega
  have lower := modThree_floor_five hn r C real
  omega

/-- The universal floor is attained for residue one at n = 5. -/
theorem exact_five_one :
    (∃ C : BinaryCircuit, Computes 5 1 C ∧ C.size = 9) ∧
    (∀ C : BinaryCircuit, Computes 5 1 C → 9 ≤ C.size) :=
  ⟨⟨nineGate,nineGate_correct,nineGate_size⟩,fun C hc => modThree_floor_five (by decide) 1 C hc⟩

end OpenGoat.ModThree
