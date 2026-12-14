import WedgeProof

/- Jasonodomjr2 with ChatGPT.
   A threshold t yields a lower bound on the cut by counting the
   available tails at each cost strictly below t. The reserved paths
   force further missed pairs within the selected tails. -/
namespace Packing43.Sparse.Packing
open Finset Seeds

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

variable {D : List Tail} {T : Finset Tail} {n b c : ℕ}
    (h : Pure D.toFinset T n b c) (cap : T.card ≤ 16) (hn : D.Nodup)

include cap hn in
theorem load_bound (s : Finset Tail) (sub : s ⊆ T) (m : ℕ)
    (cover : ∀ w ∈ s, m.testBit (encode w) = true) (k : ℕ) :
    s.card * k ≤ (∑ w ∈ s, min (tailMiss D.toFinset w) k) + discount D m k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let H := s.filter fun w => tailMiss D.toFinset w ≤ k
    have small : H.card ≤ 16 :=
      le_trans (card_le_card (show H ⊆ T from (filter_subset _ _).trans sub)) cap
    have hc : H.card ≤ thin 16 (m &&& atMost k (D.map derange)) := by
      apply thin_ok H _ _ small
      intro w hw
      obtain ⟨hw,bd⟩ := mem_filter.mp hw
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨cover w hw, (atMost_ok _ _ _).mpr (by rw [missed_count D hn]; exact bd)⟩
    have plus (w : Tail) : min (tailMiss D.toFinset w) (k+1) =
        min (tailMiss D.toFinset w) k + if tailMiss D.toFinset w ≤ k then 0 else 1 := by
      split <;> omega
    have sum : (∑ w ∈ s, if tailMiss D.toFinset w ≤ k then 0 else 1 : ℕ) + H.card = s.card := by
      unfold H
      rw [card_filter, ← sum_add_distrib]
      convert sum_const_nat (s:=s) (m:=1) (f:=fun w =>
        (if tailMiss D.toFinset w ≤ k then 0 else 1) +
        (if tailMiss D.toFinset w ≤ k then 1 else 0)) (by intro w _; split <;> simp) using 1
      simp
    simp_rw [plus]
    rw [sum_add_distrib, discount, Nat.mul_succ]
    omega

private theorem erase_bit_ok (m : ℕ) (v w : Tail) (h : m.testBit (encode w) = true)
    (ne : v ≠ w) : (eraseBit m v).testBit (encode w) = true := by
  have neq : encode v ≠ encode w := fun e => ne (encode_inj e)
  rw [eraseBit, Nat.testBit_and, Nat.testBit_xor, allWords_ok, h,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_false neq]
  rfl

include h hn cap in
theorem audit_sound (p : Plan) (s : Finset Tail) (sub : s ⊆ T)
    (m r : ℕ) (L : List Tail) (nd : L.Nodup) (past : L.toFinset = T \ s)
    (count : s.card = r) (cover : ∀ w ∈ s, m.testBit (encode w) = true)
    (test : audit D b c p m r L = true) : False := by
  induction p generalizing s m r L with
  | few =>
    have bd := thin_ok s 16 m ((card_le_card sub).trans cap) cover
    rw [audit,decide_eq_true_eq] at test
    omega
  | leaf t q data =>
    have bd := load_bound cap hn s sub m cover t
    have bound : (∑ w ∈ s, min (tailMiss D.toFinset w) t) ≤
        ∑ w ∈ T, tailMiss D.toFinset w := by
      exact le_trans (sum_le_sum fun _ _ => min_le_left _ _) (sum_le_sum_of_subset sub)
    rw [count] at bd
    simp only [audit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
    rcases test with cheap|⟨bad,forced⟩
    · have := h.cut
      omega
    obtain ⟨g,lab,budget⟩ := h.budget
    have inT : L.toFinset ⊆ T := past ▸ sdiff_subset
    have charge := wedges_ok lab nd inT q data forced
    omega
  | split v yes no iy ino =>
    rw [audit,Bool.and_eq_true] at test
    by_cases hv : v ∈ s
    · refine iy (s.erase v) ((erase_subset _ _).trans sub) (m &&& compat v) (r-1)
        (v :: L) ?_ ?_ ?_ ?_ test.1
      · exact List.nodup_cons.mpr ⟨fun hz =>
          ((mem_sdiff.mp (past ▸ List.mem_toFinset.mpr hz)).2 hv), nd⟩
      · rw [List.toFinset_cons, past]
        ext w
        simp only [mem_insert, mem_sdiff, mem_erase]
        by_cases e : w = v
        · subst w; simp [sub hv]
        · simp [e]
      · rw [card_erase_of_mem hv,count]
      · intro w hw
        obtain ⟨ne,hw⟩ := mem_erase.mp hw
        rw [Nat.testBit_and,Bool.and_eq_true,compat_ok]
        exact ⟨cover w hw,h.sparse v (mem_union_right _ (sub hv))
          w (mem_union_right _ (sub hw)) ne.symm⟩
    · refine ino s sub (eraseBit m v) r L nd past count ?_ test.2
      intro w hw
      exact erase_bit_ok _ _ _ (cover w hw) (by rintro rfl; contradiction)

include h hn in
theorem exclude (p : Plan) (small : n ≤ 16) (test : verify D n b c p = true) : False := by
  have size := h.count
  have eq : D.toFinset.card = D.length := List.toFinset_card_of_nodup hn
  refine audit_sound h (by omega) hn p T (Subset.refl _) (candidates D) _ []
    (by simp) (by simp) (by omega) ?_ test
  intro w hw
  rw [candidates,Nat.testBit_and,Bool.and_eq_true,common_ok]
  have m := mem_union_right D.toFinset hw
  refine ⟨allowed_ok w (fun _ _ e => .inl (h.perm w m e)),?_⟩
  intro v hv
  have mv := List.mem_toFinset.mpr hv
  exact (compat_ok v w).mpr (h.sparse v (mem_union_left _ mv) w m
    (by rintro rfl; exact disjoint_left.mp h.separate mv hw))

end Packing43.Sparse.Packing
#print axioms Packing43.Sparse.Packing.exclude

