import BandProof

namespace Packing43.Seeds.Box13
open Finset

private theorem zeroes_count (w : Tail) :
    (sixPlaces.map fun i => M i 0).countP (fun x => x.testBit (encode w)) = zeroes w := by
  have six : sixPlaces.toFinset = univ := by decide
  have nd : sixPlaces.Nodup := by decide
  rw [List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (nd.filter _), List.toFinset_filter, six]
  unfold zeroes
  congr 1
  exact filter_congr fun i _ => M_spec w i 0

private theorem missed_count (D : List Tail) (hn : D.Nodup) (w : Tail) :
    (D.map derange).countP (fun x => x.testBit (encode w)) =
      (D.toFinset.filter fun x => overlap w x = 0).card := by
  rw [List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hn.filter _), List.toFinset_filter]
  congr 1
  apply filter_congr
  intro x _
  have h : overlap w x = overlap x w := by
    unfold overlap
    congr 1
    exact filter_congr (fun _ _ => eq_comm)
  rw [h]
  exact derange_ok x w

theorem affordable_ok {D : List Tail} {T : Finset Tail} (h : Seed13 D.toFinset T)
    (hn : D.Nodup) (n : ℕ) (w : Tail) (hw : w ∈ T) (hc : cost D.toFinset w ≤ n) :
    (affordable D n).testBit (encode w) = true := by
  rw [affordable, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true,
    common_ok, atMost_ok, List.countP_append, zeroes_count, missed_count D hn]
  have m := mem_union_right D.toFinset hw
  refine ⟨⟨allowed_ok w (h.good w m), ?_⟩, ?_⟩
  · intro x hx
    have hx' := List.mem_toFinset.mpr hx
    apply (compat_ok x w).mpr
    exact h.sparse x (mem_union_left _ hx') w m
      (by rintro rfl; exact disjoint_left.mp h.separate hx' hw)
  · unfold cost excess at hc
    omega

variable {D : List Tail} {T : Finset Tail} (h : Seed13 D.toFinset T) (hn : D.Nodup)

include h hn in
theorem load_bound (s : Finset Tail) (sub : s ⊆ T) (m : ℕ)
    (cover : ∀ w ∈ s, m.testBit (encode w) = true) (k : ℕ) :
    s.card * k ≤ (∑ w ∈ s, min (cost D.toFinset w) k) + load D m k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let H := s.filter fun w => cost D.toFinset w ≤ k
    have small : H.card ≤ 16 :=
      le_trans (card_le_card (show H ⊆ T from (filter_subset _ _).trans sub)) (show T.card ≤ 16 by rw [h.restSize]; decide)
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

theorem fastMiss_ok (picked : List Tail) (hp : picked.Nodup) :
    fastMiss picked = tailMisses picked.toFinset := by
  have one (w : Tail) : picked.countP (fun v => (derange w).testBit (encode v)) =
      (picked.toFinset.filter fun v => overlap w v = 0).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hp.filter _),
      List.toFinset_filter]
    congr 1
    exact filter_congr fun v _ => derange_ok w v
  rw [fastMiss, tailMisses, List.sum_toFinset _ hp]
  simp_rw [one]

include h hn in
theorem band_bound (s : Finset Tail) (sub : s ⊆ T) (m : ℕ)
    (cover : ∀ w ∈ s, m.testBit (encode w) = true) (us : List ℕ) :
    s.card * 2 ≤ (∑ w ∈ s,cost D.toFinset w) + bandCost D m us := by
  let H0 := s.filter fun w => cost D.toFinset w ≤ 0
  let H1 := s.filter fun w => cost D.toFinset w ≤ 1
  let P (w : Tail) := (bands us).testBit (encode w) = true
  have sm : s.card ≤ 16 := (card_le_card sub).trans (by rw[h.restSize];decide)
  have h0 : H0.card ≤ thin 16 (m &&& affordable D 0) := by
    apply thin_ok H0 _ _ ((card_le_card (filter_subset _ _)).trans sm)
    intro w hw
    obtain ⟨mw,price⟩ := mem_filter.mp hw
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨cover w mw,affordable_ok h hn _ w (sub mw) price⟩
  have shr : H1 ⊆ s := filter_subset _ _
  have h1a : (H1.filter P).card ≤ us.length := bands_ok h H1 (shr.trans sub) us
  have h1b : (H1.filter fun w => ¬ P w).card ≤ thin 16 ((m &&& affordable D 1) &&& (allWords ^^^ bands us)) := by
    apply thin_ok _ _ _ ((card_le_card ((filter_subset _ _).trans shr)).trans sm)
    intro w hw
    obtain ⟨mw,ne⟩ := mem_filter.mp hw
    obtain ⟨mw,price⟩ := mem_filter.mp mw
    rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨cover w mw,affordable_ok h hn _ w (sub mw) price⟩, ?_⟩
    unfold P at ne
    rw [Nat.testBit_xor,allWords_ok]
    cases e : (bands us).testBit (encode w)
    · rfl
    · contradiction
  have eq := card_filter_add_card_filter_not (s:=H1) P
  have bound : s.card*2 ≤ (∑ w ∈ s,cost D.toFinset w)+H0.card+H1.card := by
    unfold H0 H1
    rw [card_filter,card_filter,←sum_add_distrib,←sum_add_distrib]
    calc
      _ = ∑ _w ∈ s,(2:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun w _ => by split <;> split <;> omega
  unfold bandCost
  omega

include h hn in
theorem audit_sound (p : Plan13) (s : Finset Tail) (sub : s ⊆ T) (m n b : ℕ)
    (picked : List Tail) (hp : picked.Nodup) (eqp : picked.toFinset = T \ s)
    (prev : 13 ≤ b + (∑ v ∈ D.toFinset, excess v) + ∑ w ∈ picked.toFinset, cost D.toFinset w)
    (cover : ∀ w ∈ s, m.testBit (encode w) = true)
    (count : s.card = n) (rem : ∑ w ∈ s, cost D.toFinset w ≤ b)
    (test : audit13 D p m n b picked = true) : False := by
  induction p generalizing s m n b picked with
  | extra =>
    rw [audit13, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, fastMiss_ok picked hp] at test
    have e : s = ∅ := card_eq_zero.mp (count.trans test.1)
    rw [e, sdiff_empty] at eqp
    rw [eqp] at prev test
    have := h.extra
    omega
  | few =>
    have bd := thin_ok s 16 m ((card_le_card sub).trans (show T.card ≤ 16 by rw [h.restSize]; decide)) cover
    rw [audit13, decide_eq_true_eq] at test
    omega
  | band fields =>
    have bd := band_bound h hn s sub m cover fields
    rw [audit13, decide_eq_true_eq, ← count] at test
    omega
  | price k =>
    have bd := load_bound h hn s sub m cover k
    have le : (∑ w ∈ s, min (cost D.toFinset w) k) ≤ b :=
      le_trans (sum_le_sum fun _ _ => min_le_left _ _) rem
    rw [audit13, decide_eq_true_eq, ← count] at test
    omega
  | split v c yes no iy ineg =>
    rw [audit13, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true,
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
      refine iy (s.erase v) sb (m &&& compat v) (n-1) (b-c) (v :: picked) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact List.nodup_cons.mpr ⟨fun hz =>
          ((mem_sdiff.mp (eqp ▸ List.mem_toFinset.mpr hz)).2 hv), hp⟩
      · rw [List.toFinset_cons, eqp]
        ext w
        simp only [mem_insert, mem_sdiff, mem_erase]
        by_cases e : w = v
        · subst w; simp [sub hv]
        · simp [e]
      · have fresh : v ∉ picked.toFinset := by rw [eqp]; exact fun h => (mem_sdiff.mp h).2 hv
        rw [List.toFinset_cons, sum_insert fresh]
        omega
      · intro w hw
        obtain ⟨ne,hw⟩ := mem_erase.mp hw
        rw [Nat.testBit_and, Bool.and_eq_true, compat_ok]
        exact ⟨cover w hw, h.sparse v (mem_union_right _ (sub hv)) w
          (mem_union_right _ (sub hw)) ne.symm⟩
      · rw [card_erase_of_mem hv, count]
      · omega
      · exact pos.resolve_left (by omega)
    · apply ineg s sub (eraseBit m v) n b picked hp eqp prev _ count rem neg
      intro w hw
      exact erase_bit_ok _ _ _ (cover w hw) (by rintro rfl; contradiction)

include h in
theorem noFive (p : Plan13) (len : D.length = 5) (test : verify13 D p = true) : False := by
  have sz : D.toFinset.card = D.length := by rw [h.seedSize, len]
  have nd : D.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m := (D : Multiset Tail))).mp sz
  have exc : (D.map excessFast).sum = ∑ v ∈ D.toFinset,excess v := by
    rw [List.sum_toFinset _ nd, show excessFast = excess from funext excessFast_eq]
  have budget := h.budget
  refine audit_sound h nd p T (Subset.refl _) _ _ (13 - (D.map excessFast).sum) []
    (by simp) (by simp) ?_ ?_ h.restSize (by omega) test
  · simp only [List.toFinset_nil,sum_empty]; omega
  intro w hw
  rw [Nat.testBit_and, Bool.and_eq_true, common_ok]
  have mw := mem_union_right D.toFinset hw
  refine ⟨allowed_ok w (h.good w mw), ?_⟩
  intro v hv
  have mv := List.mem_toFinset.mpr hv
  exact (compat_ok v w).mpr (h.sparse v (mem_union_left _ mv) w mw
    (by rintro rfl; exact disjoint_left.mp h.separate mv hw))
end Packing43.Seeds.Box13
