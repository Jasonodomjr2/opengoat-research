import RunSearch
import RunBasics

/- Jasonodomjr2 with ChatGPT. A list of candidates may contain several
   copies of a row. Charging one entry per required row suffices for a
   lower bound on the length, available count and rebate total. -/
namespace Packing43.Run
open Finset Sparse

private theorem chargeList {Q : Finset T} {cand : List Item}
    (f : T → ℕ) (r : Item → ℕ)
    (cover : ∀ w ∈ Q, ∃ i ∈ cand, i.row.val = w ∧ f w ≤ r i) :
    ∑ w ∈ Q, f w ≤ (cand.map r).sum := by
  induction cand generalizing Q with
  | nil =>
    have empty : Q = ∅ := eq_empty_of_forall_notMem fun w hw => by
      obtain ⟨i,hi,_⟩ := cover w hw
      contradiction
    simp [empty]
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons]
    by_cases h : i.row.val ∈ Q ∧ f i.row.val ≤ r i
    · rw [← add_sum_erase _ _ h.1]
      refine Nat.add_le_add h.2 (ih ?_)
      intro w hw
      obtain ⟨ne,hw⟩ := mem_erase.mp hw
      obtain ⟨j,hj,eq,lb⟩ := cover w hw
      rcases List.mem_cons.mp hj with rfl|hm
      · exact (ne eq.symm).elim
      · exact ⟨j,hm,eq,lb⟩
    · refine le_trans (ih ?_) (Nat.le_add_left _ _)
      intro w hw
      obtain ⟨j,hj,eq,lb⟩ := cover w hw
      rcases List.mem_cons.mp hj with rfl|hm
      · subst w
        exact (h ⟨hw,lb⟩).elim
      · exact ⟨j,hm,eq,lb⟩

private theorem availList (cand : List Item) :
    (cand.map fun i => if i.here then 1 else 0).sum = available cand := by
  induction cand <;> simp_all [available]

private theorem rebateList (t : ℕ) (cand : List Item) :
    (cand.map fun i => t - i.low).sum = rebate t cand := by
  induction cand <;> simp_all [rebate]

theorem enough_ok {Q L P : Finset T} {g : T → Fin 6} {cand : List Item}
    (cover : ∀ w ∈ Q, ∃ i ∈ cand, i.row = pack w ∧ i.full = tailMiss P w ∧
      i.low ≤ misses P g w ∧ (w ∈ L → i.here = true))
    (sub : L ⊆ Q) {b : ℕ} (cheap : (∑ w ∈ Q, misses P g w) ≤ b) :
    enough cand Q.card L.card b = true := by
  simp only [enough,Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨⟨?_,.inr ?_⟩,?_⟩
  · have t : ∑ _w ∈ Q, (1 : ℕ) ≤ (cand.map fun _ => 1).sum := by
      apply chargeList
      intro w hw
      obtain ⟨i,hi,eq,_⟩ := cover w hw
      exact ⟨i,hi,congrArg W.val eq,le_rfl⟩
    simpa using t
  · have t : ∑ _w ∈ L, (1 : ℕ) ≤ available cand := by
      rw [← availList]
      apply chargeList
      intro w hw
      obtain ⟨i,hi,eq,_,_,here⟩ := cover w (sub hw)
      exact ⟨i,hi,congrArg W.val eq,by simp [here hw]⟩
    simpa using t
  · intro t _
    have need := cheapestBound t (misses P g) (Subset.refl Q)
    refine need.trans (Nat.add_le_add cheap ?_)
    rw [← rebateList]
    apply chargeList
    intro w hw
    obtain ⟨i,hi,eq,_,low,_⟩ := cover w hw
    exact ⟨i,hi,congrArg W.val eq,Nat.sub_le_sub_left low t⟩

end Packing43.Run
#print axioms Packing43.Run.enough_ok
