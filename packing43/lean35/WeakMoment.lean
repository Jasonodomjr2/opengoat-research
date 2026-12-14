import WeakDefs

/- Jasonodomjr2 with ChatGPT.
   Exact pair counts in a six-point neighborhood and the local excess. -/
namespace Packing43
open Finset
variable (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (cap : ∀ x, (pencil B x).card ≤ 6)
    (pos : ∀ x, 1 ≤ (pencil B x).card)

theorem outsideZero (x : Pt) (i : Ix) (hi : i ∉ off B x) : j B x i = 0 := by
  have xi : x ∈ B i := by
    by_contra hn
    exact hi (mem_sdiff.mpr ⟨mem_univ _, fun h => hn (mem_filter.mp h).2⟩)
  rw [j, onPencil B x i xi, Nat.zero_sub]

theorem deltaAll (x : Pt) : delta B x = ∑ i, (j B x i - 1) := by
  apply sum_subset (subset_univ _)
  intro i _ hi
  rw [outsideZero B x i hi, Nat.zero_sub]

theorem deltaPoint (x : Pt) (i : Ix) : j B x i ≤ delta B x + 1 := by
  have h : j B x i - 1 ≤ delta B x := by
    rw [deltaAll]
    exact single_le_sum (f := fun k => j B x k - 1) (fun _ _ => Nat.zero_le _) (mem_univ _)
  omega

theorem deltaOne (x : Pt) (e : 1 ≤ delta B x) : ∃ i, 2 ≤ j B x i := by
  by_contra bad
  have : delta B x = 0 := by
    refine sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le ?_
    by_contra h
    exact bad ⟨i, by omega⟩
  omega

theorem deltaTwo (x : Pt) (e : delta B x = 2) :
    (∃ i, 3 ≤ j B x i) ∨ (∃ i k, i ≠ k ∧ 2 ≤ j B x i ∧ 2 ≤ j B x k) := by
  obtain ⟨i, hi⟩ := deltaOne B x (by omega)
  by_cases h : 3 ≤ j B x i
  · exact Or.inl ⟨i, h⟩
  right
  by_contra bad
  have z : (∑ k ∈ univ.erase i, (j B x k - 1)) = 0 := by
    refine sum_eq_zero fun k hk => Nat.sub_eq_zero_of_le ?_
    by_contra m
    exact bad ⟨i,k,(mem_erase.mp hk).1.symm,hi,by omega⟩
  rw [deltaAll, ← sum_erase_add _ _ (mem_univ i), z] at e
  omega


theorem chooseDelta (x : Pt) (e : delta B x ≤ 2) :
    (∑ i, (j B x i).choose 2) ≤ delta B x + (if delta B x = 2 then 1 else 0) := by
  by_cases high : ∃ i, 3 ≤ j B x i
  · obtain ⟨i, hi⟩ := high
    have d := deltaPoint B x i
    have eq : j B x i = 3 := by omega
    have tot := deltaAll B x
    rw [← sum_erase_add _ _ (mem_univ i)] at tot
    have z : (∑ k ∈ univ.erase i, (j B x k - 1)) = 0 := by omega
    have zc : (∑ k ∈ univ.erase i, (j B x k).choose 2) = 0 := by
      refine sum_eq_zero fun k hk => Nat.choose_eq_zero_of_lt ?_
      have := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z k hk
      omega
    rw [← sum_erase_add _ _ (mem_univ i), zc, eq, show delta B x = 2 by omega]
    decide
  · apply le_trans _ (Nat.le_add_right _ _)
    rw [deltaAll]
    apply sum_le_sum
    intro i _
    have c : j B x i ≤ 2 := by
      by_contra m
      exact high ⟨i, by omega⟩
    have t : ∀ n : Fin 3, n.val.choose 2 ≤ n.val - 1 := by decide
    exact t ⟨_,Nat.lt_succ_of_le c⟩

include size linear pos in
theorem weakPairs (S : Finset Pt) :
    (∑ y ∈ S, (S ∩ neighborhood B y).card) +
      2 * (∑ i, (S ∩ B i).card.choose 2) + S.card = S.card*S.card := by
  let c (i : Ix) := (S ∩ B i).card
  have e : (∑ y ∈ S, ((∑ i ∈ pencil B y, c i) +
      (S ∩ neighborhood B y).card + 1)) = ∑ y ∈ S, (S.card + (pencil B y).card) := by
    refine sum_congr rfl ?_
    intro y hy
    have m : ¬ missed B y y := by rw [missed, inter_self]; exact Nat.ne_of_gt (pos y)
    simpa only [filterMiss, m, ite_false, Nat.add_zero] using! localIncidences B linear S y hy
  have db : (∑ y ∈ S, ∑ i ∈ pencil B y, c i) = ∑ i, c i*c i :=
    weightedIncidences S univ B c
  have ct : (∑ y ∈ S, (pencil B y).card) = ∑ i, c i := by
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      using! weightedIncidences S univ B (fun _ => 1)
  have ck : (∑ i, c i*c i) = ∑ i, (2*(S ∩ B i).card.choose 2 + c i) := by
    refine sum_congr rfl ?_
    intro i _
    have t : ∀ n : Fin 8, n.val*n.val = 2*n.val.choose 2 + n.val := by decide
    exact t ⟨c i, Nat.lt_succ_of_le ((card_le_card inter_subset_right).trans (size i).le)⟩
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, db, ct, ck,
    sum_add_distrib, ← mul_sum] at e
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, Ix, Pt] at e ⊢
  omega


include size linear cap pos in
theorem weakPairIdentity (x : Pt) (hx : x ∈ reg B) :
    2 * (6 + h B x) = (∑ y ∈ neighborhood B x, (neighborhood B x ∩ neighborhood B y).card) +
      2 * ∑ i, (j B x i).choose 2 := by
  have pairs := weakPairs B size linear pos (neighborhood B x)
  have sum : (∑ i, j B x i) + h B x = 9 := by
    have eq : (∑ i ∈ off B x, j B x i) = ∑ i, j B x i :=
      sum_subset (subset_univ _) (fun i _ => outsideZero B x i)
    rw [← eq]
    exact sumJ B size linear cap x hx
  have k : (∑ i, (neighborhood B x ∩ B i).card.choose 2) =
      ∑ i, ((j B x i).choose 2 + j B x i) := by
    refine sum_congr rfl ?_
    intro i _
    have t : ∀ n : Fin 8, n.val.choose 2 = (n.val - 1).choose 2 + (n.val - 1) := by decide
    exact t ⟨(neighborhood B x ∩ B i).card, Nat.lt_succ_of_le ((card_le_card inter_subset_right).trans (size i).le)⟩
  rw [k, sizeSix B size linear x hx, sum_add_distrib] at pairs
  simp only [Ix,Pt] at pairs sum ⊢
  omega

end Packing43
