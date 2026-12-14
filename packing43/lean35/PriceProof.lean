import PriceSearch

namespace Packing43.Seeds
open Finset

variable {D : List Tail} {T : Finset Tail} (h : SeedCase true D.toFinset T) (hn : D.Nodup)

include h hn in
theorem load_bound (s : Finset Tail) (sub : s ⊆ T) (m : ℕ)
    (cover : ∀ w ∈ s, m.testBit (encode w) = true) (k : ℕ) :
    s.card * k ≤ (∑ w ∈ s, min (cost D.toFinset w) k) + load D m k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let H := s.filter fun w => cost D.toFinset w ≤ k
    have small : H.card ≤ 16 :=
      le_trans (card_le_card (show H ⊆ T from (filter_subset _ _).trans sub)) h.restSize.le
    have hc : H.card ≤ thin 16 (m &&& affordable D k) := by
      apply thin_ok H _ _ small
      intro w hw
      obtain ⟨hw,bd⟩ := mem_filter.mp hw
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨cover w hw, affordable_ok h hn k w (sub hw) bd⟩
    have plus (w : Tail) : min (cost D.toFinset w) (k+1) =
        min (cost D.toFinset w) k + if cost D.toFinset w ≤ k then 0 else 1 := by
      split <;> omega
    have sum : (∑ w ∈ s, if cost D.toFinset w ≤ k then 0 else 1 : ℕ) + H.card = s.card := by
      unfold H
      rw [card_filter, ← sum_add_distrib]
      convert sum_const_nat (s:=s) (m:=1) (f:=fun w =>
        (if cost D.toFinset w ≤ k then 0 else 1) +
        (if cost D.toFinset w ≤ k then 1 else 0)) (by intro w _; split <;> simp) using 1
      simp
    simp_rw [plus]
    rw [sum_add_distrib, load, Nat.mul_succ]
    omega

private theorem erase_bit_ok (m : ℕ) (v w : Tail) (h : m.testBit (encode w) = true)
    (ne : v ≠ w) : (eraseBit m v).testBit (encode w) = true := by
  have neq : encode v ≠ encode w := fun e => ne (encode_inj e)
  rw [eraseBit, Nat.testBit_and, Nat.testBit_xor, allWords_ok, h,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_false neq]
  rfl

include h hn in
theorem audit_sound (p : Plan) (s : Finset Tail) (sub : s ⊆ T) (m n b : ℕ)
    (cover : ∀ w ∈ s, m.testBit (encode w) = true)
    (count : s.card = n) (rem : ∑ w ∈ s, cost D.toFinset w ≤ b) (test : audit D p m n b = true) :
    False := by
  induction p generalizing s m n b with
  | few =>
    have bd := thin_ok s 16 m ((card_le_card sub).trans h.restSize.le) cover
    rw [audit, decide_eq_true_eq] at test
    omega
  | price k =>
    have bd := load_bound h hn s sub m cover k
    have le : (∑ w ∈ s, min (cost D.toFinset w) k) ≤ b :=
      le_trans (sum_le_sum fun _ _ => min_le_left _ _) rem
    rw [audit, decide_eq_true_eq, ← count] at test
    omega
  | split v c yes no iy ineg =>
    rw [audit, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true,
      beq_iff_eq, decide_eq_true_eq] at test
    obtain ⟨⟨charge, pos⟩, neg⟩ := test
    by_cases hv : v ∈ s
    · have price : c ≤ cost D.toFinset v := by
        by_contra bad
        have ev := affordable_ok h hn (c-1) v (sub hv) (by omega)
        rcases charge with a|a
        · omega
        · simp [ev] at a
      have eq := add_sum_erase s (cost D.toFinset) hv
      have sb : s.erase v ⊆ T := (erase_subset _ _).trans sub
      refine iy (s.erase v) sb (m &&& compat v) (n-1) (b-c) ?_ ?_ ?_ ?_
      · intro w hw
        obtain ⟨ne,hw⟩ := mem_erase.mp hw
        rw [Nat.testBit_and, Bool.and_eq_true, compat_ok]
        exact ⟨cover w hw, h.sparse v (mem_union_right _ (sub hv)) w
          (mem_union_right _ (sub hw)) ne.symm⟩
      · rw [card_erase_of_mem hv, count]
      · omega
      · exact pos.resolve_left (by omega)
    · apply ineg s sub (eraseBit m v) n b _ count rem neg
      intro w hw
      exact erase_bit_ok _ _ _ (cover w hw) (by rintro rfl; contradiction)

include h in
theorem noFive (p : Plan) (len : D.length = 5) (test : verifyFive D p = true) : False := by
  have sz : D.toFinset.card = D.length := by rw [h.seedSize, len]; rfl
  have nd : D.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m := (D : Multiset Tail))).mp sz
  refine audit_sound h nd p T (Subset.refl _) _ _ _ ?_ h.restSize (seedBudgetFast h nd) test
  intro w hw
  rw [Nat.testBit_and, Bool.and_eq_true, common_ok]
  have mw := mem_union_right D.toFinset hw
  refine ⟨allowed_ok w (h.good w mw), ?_⟩
  intro v hv
  have mv := List.mem_toFinset.mpr hv
  exact (compat_ok v w).mpr (h.sparse v (mem_union_left _ mv) w mw
    (by rintro rfl; exact disjoint_left.mp h.separate mv hw))
end Packing43.Seeds
