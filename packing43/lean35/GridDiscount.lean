import GridPlan
import GridThin
import MixedMasksProof

/- Jasonodomjr2 with ChatGPT. A candidate of cost c below threshold t
   saves t−c units. Count the masks for costs at most 0,...,t−1 to
   bound all savings, even for candidates not ultimately chosen. -/
namespace Packing43.Mixed
open Finset Seeds

variable {D T : Finset TRow} (h : GridSeed D T)

include h in
theorem gridThin_ok {s : Finset TRow} (sub : s ⊆ T) (k m : ℕ)
    (small : s.card ≤ k) (hm : ∀ w ∈ s, m.testBit (idNum w) = true) :
    s.card ≤ thin k m :=
  countBits s (fun _ hw _ hv => idNum_inj (h.good _ (mem_union_right _ (sub hw)))
    (h.good _ (mem_union_right _ (sub hv)))) k m small hm

private theorem low_ok (n : ℕ) (xs : List ℕ) (w : TRow) (aw : allowed w) :
    (atMost n xs).testBit (idNum w) = true ↔
      xs.countP (fun x => x.testBit (idNum w)) ≤ n := by
  induction xs generalizing n with
  | nil => simp only [atMost, usable, allRows_ok w aw, List.countP_nil, Nat.zero_le]
  | cons x xs ih =>
    rw [atMost, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, usable, allRows_ok w aw, List.countP_cons]
    cases n <;> cases h : x.testBit (idNum w) <;>
      simp [Bool.or_eq_true, Nat.zero_testBit, ih]; omega

include h in
theorem cheap_ok (w : TRow) (hw : w ∈ T) (L : List TRow)
    (hL : L.toFinset = D) (nd : L.Nodup) (k : ℕ) :
    (atMost k (L.map der)).testBit (idNum w) = true ↔ gridMiss D w ≤ k := by
  have aw := h.good w (mem_union_right _ hw)
  rw [low_ok _ _ w aw,List.countP_map,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter,hL,gridMiss]
  have eq : D.filter (fun x => (der x).testBit (idNum w) = true) =
      D.filter (fun x => (chart w ∩ chart x).card = 0) := by
    refine filter_congr fun x hx => ?_
    rw [inter_comm]
    exact der_ok x w (h.good x (mem_union_left _ hx)) aw
  simp only [Function.comp_apply,eq]

include h in
theorem cap_ok {s : Finset TRow} (sub : s ⊆ T) (m : ℕ)
    (hm : ∀ w ∈ s, m.testBit (idNum w) = true)
    (L : List TRow) (hL : L.toFinset = D) (nd : L.Nodup) (t : ℕ) :
    s.card * t ≤ (∑ w ∈ s, min (gridMiss D w) t) + discount L m t := by
  induction t with
  | zero => simp
  | succ k ih =>
    let H := s.filter fun w => gridMiss D w ≤ k
    have hsub : H ⊆ T := (filter_subset _ _).trans sub
    have small := card_le_card hsub
    have hc : H.card ≤ thin 18 (m &&& atMost k (L.map der)) := by
      apply gridThin_ok h hsub _ _ (by have := h.count; omega)
      intro w hw
      obtain ⟨hw,bd⟩ := mem_filter.mp hw
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hm w hw,(cheap_ok h w (sub hw) L hL nd k).mpr bd⟩
    have plus (w : TRow) : min (gridMiss D w) (k+1) =
        min (gridMiss D w) k + if gridMiss D w ≤ k then 0 else 1 := by
      split <;> omega
    have sum : (∑ w ∈ s, if gridMiss D w ≤ k then 0 else 1 : ℕ) + H.card = s.card := by
      unfold H
      rw [card_filter, ← sum_add_distrib]
      convert sum_const_nat (s:=s) (m:=1) (f:=fun w =>
        (if gridMiss D w ≤ k then 0 else 1) +
        (if gridMiss D w ≤ k then 1 else 0)) (by intro w _; split <;> simp) using 1
      simp
    simp_rw [plus]
    rw [sum_add_distrib, discount, Nat.mul_succ]
    omega

end Packing43.Mixed
#print axioms Packing43.Mixed.cap_ok
