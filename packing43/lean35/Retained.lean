import Base

/- Jasonodomjr2 with ChatGPT.
   Projection at a regular point and deletion of rows outside a fixed class.
   The leave counts in this file count ordered pairs. -/
namespace Packing43
open Finset

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (cap : ∀ y, (pencil B y).card ≤ 6)

private theorem commonPointPositive {i j : Fin 33} {y : Fin 43} (hi : y ∈ B i) (hj : y ∈ B j) :
    0 < (B i ∩ B j).card :=
  card_pos.mpr ⟨y, mem_inter.mpr ⟨hi, hj⟩⟩

/- Off the pencil, each missed pencil block gives one extra point in the seventh group. -/
include size linear in
theorem offPencilExact (x : Fin 43) (hx : x ∈ reg B) (i : Fin 33) (hi : x ∉ B i) :
    (neighborhood B x ∩ B i).card =
      ((pencil B x).filter fun j => (B i ∩ B j).card = 0).card + 1 := by
  have h := pencilCount B linear x hx (B i)
  rw [filterMiss, inter_comm (B i) (neighborhood B x), ite_eq_right hi, size] at h
  have p : (pencil B x).card = 6 := (mem_filter.mp hx).2
  have balance :
      (∑ j ∈ pencil B x, ((B i ∩ B j).card + if (B i ∩ B j).card = 0 then 1 else 0)) =
      ∑ _j ∈ pencil B x, (1 : ℕ) := by
    refine sum_congr rfl ?_
    intro j hj
    have := linear i j (by rintro rfl; exact hi (mem_filter.mp hj).2)
    split <;> omega
  rw [sum_add_distrib, ← card_filter] at balance
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, p] at balance
  omega

private theorem offMissing {x : Pt} {i : Ix} (hi : i ∈ off B x) : x ∉ B i := by
  intro hi'
  exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, hi'⟩)

theorem offCard (x : Pt) (hx : x ∈ reg B) : (off B x).card = 27 := by
  have p : (pencil B x).card = 6 := (mem_filter.mp hx).2
  have eq := card_sdiff_add_card_eq_card (subset_univ (pencil B x))
  rw [p, card_fin] at eq
  unfold off
  omega

include size linear in
theorem jCount (x : Pt) (hx : x ∈ reg B) (i : Ix) (hi : i ∈ off B x) :
    j B x i = ((pencil B x).filter fun k => (B i ∩ B k).card = 0).card := by
  rw [j, offPencilExact B size linear x hx i (offMissing B hi)]
  omega

include size linear cap in
theorem sumJ (x : Pt) (hx : x ∈ reg B) :
    (∑ i ∈ off B x, j B x i) + h B x = 9 := by
  have t := weightedIncidences (neighborhood B x) (univ : Finset Ix) B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at t
  change (∑ y ∈ neighborhood B x, (pencil B y).card) = _ at t
  have deg : (∑ y ∈ neighborhood B x, (pencil B y).card) + h B x = 36 := by
    unfold h
    rw [← sum_add_distrib]
    calc
      _ = ∑ _y ∈ neighborhood B x, (6 : ℕ) := by
        refine sum_congr rfl ?_
        intro y _
        exact Nat.add_sub_of_le (cap y)
      _ = 36 := by simp [sizeSix B size linear x hx]
  rw [t, ← sum_sdiff (subset_univ (pencil B x))] at deg
  have on : (∑ i ∈ pencil B x, (neighborhood B x ∩ B i).card) = 0 :=
    sum_eq_zero fun i hi => onPencil B x i (mem_filter.mp hi).2
  have outside : (∑ i ∈ off B x, (neighborhood B x ∩ B i).card) =
      ∑ i ∈ off B x, (j B x i + 1) := by
    refine sum_congr rfl ?_
    intro i hi
    exact (Nat.sub_add_cancel (offPencil B size linear x hx i (offMissing B hi))).symm
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, offCard B x hx] at outside
  change (∑ i ∈ off B x, (neighborhood B x ∩ B i).card) + _ + h B x = 36 at deg
  rw [on, outside] at deg
  omega

/- Count ordered disjoint pairs with the first index in S and the second in T. -/
private def crossPairs (S T : Finset Ix) :=
  ∑ i ∈ S, (T.filter fun k => (B i ∩ B k).card = 0).card

private theorem crossSymm (S T : Finset Ix) : crossPairs B S T = crossPairs B T S := by
  unfold crossPairs
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k _
  refine sum_congr rfl ?_
  intro i _
  rw [inter_comm]

private theorem crossSplit (S T : Finset Ix) :
    crossPairs B (univ \ T) S + crossPairs B T S = crossPairs B univ S :=
  sum_sdiff (subset_univ T)

private theorem crossPencil (x : Pt) : crossPairs B (pencil B x) (pencil B x) = 0 := by
  unfold crossPairs
  refine sum_eq_zero ?_
  intro i hi
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro k hk
  obtain ⟨hk, h⟩ := mem_filter.mp hk
  exact (commonPointPositive B (mem_filter.mp hi).2 (mem_filter.mp hk).2).ne' h

include size linear in
private theorem crossJ (x : Pt) (hx : x ∈ reg B) :
    crossPairs B (off B x) (pencil B x) = ∑ i ∈ off B x, j B x i :=
  sum_congr rfl fun i hi => (jCount B size linear x hx i hi).symm

include size linear cap in
theorem pencilDisjoint (x : Pt) (hx : x ∈ reg B) :
    h B x + (∑ i ∈ pencil B x, disjointCount B i) = 9 := by
  have t := crossSplit B (pencil B x) (pencil B x)
  rw [crossPencil, add_zero, crossSymm B univ] at t
  change h B x + crossPairs B (pencil B x) univ = 9
  change crossPairs B (off B x) (pencil B x) = _ at t
  rw [← t, crossJ B size linear x hx, add_comm]
  exact sumJ B size linear cap x hx

include size linear cap in
theorem keptCard (x : Pt) (hx : x ∈ reg B) :
    (kept B x).card = 18 + h B x + delta B x := by
  have t : (∑ i ∈ off B x, (j B x i + if j B x i = 0 then 1 else 0)) =
      (∑ i ∈ off B x, (j B x i - 1 + 1)) := by
    refine sum_congr rfl ?_
    intro i _
    split <;> omega
  rw [sum_add_distrib, ← card_filter, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id,
    mul_one, offCard B x hx] at t
  have u := sumJ B size linear cap x hx
  change (∑ i ∈ off B x, j B x i) + (kept B x).card = delta B x + 27 at t
  omega

theorem edges2Mono {S T : Finset Ix} (hst : S ⊆ T) : edges2 B S ≤ edges2 B T := by
  unfold edges2
  refine le_trans ?_ (sum_le_sum_of_subset hst)
  exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ hst)

variable (total : (∑ i, disjointCount B i) + 2 * defect B = 36)

/- A disjoint pair meeting the pencil contributes exactly two to the ordered count. -/
include size linear cap total in
theorem offEdges (x : Pt) (hx : x ∈ reg B) :
    edges2 B (off B x) + 2 * defect B = 18 + 2 * h B x := by
  have u := crossSplit B univ (pencil B x)
  have v := crossSplit B (off B x) (pencil B x)
  rw [crossSymm B (pencil B x), crossSymm B univ, crossJ B size linear x hx] at v
  change edges2 B (off B x) + _ = _ at v
  change crossPairs B (off B x) univ + (∑ i ∈ pencil B x, disjointCount B i) =
      ∑ i, disjointCount B i at u
  have t := pencilDisjoint B size linear cap x hx
  have r := sumJ B size linear cap x hx
  omega

include size linear cap total in
theorem keptEdgesSharp (x : Pt) (hx : x ∈ reg B) :
    edges2 B (kept B x) + 2 * defect B ≤ 18 + 2 * h B x :=
  le_trans (Nat.add_le_add_right (edges2Mono B (filter_subset _ (off B x))) _)
    (offEdges B size linear cap total x hx).le

include size linear cap total in
theorem keptEdges (x : Pt) (hx : x ∈ reg B) :
    edges2 B (kept B x) + 18 ≤ 2 * (kept B x).card := by
  have := keptEdgesSharp B size linear cap total x hx
  rw [keptCard B size linear cap x hx]
  omega

/- Deleting a row removes both orientations of each incident edge. -/
include size in
theorem eraseEdges (S : Finset Ix) (i : Ix) (hi : i ∈ S) :
    edges2 B (S.erase i) + 2 * (S.filter fun k => (B i ∩ B k).card = 0).card =
      edges2 B S := by
  have u := sum_erase_add S (fun a => (S.filter fun k => (B a ∩ B k).card = 0).card) hi
  have v := sum_erase_add S (fun a => ((S.erase i).filter fun k => (B a ∩ B k).card = 0).card) hi
  change crossPairs B (S.erase i) S + _ = edges2 B S at u
  change edges2 B (S.erase i) + _ = crossPairs B S (S.erase i) at v
  have h : i ∉ (S.filter fun k => (B i ∩ B k).card = 0) := by simp only [mem_filter, inter_self, size]; omega
  rw [filter_erase, erase_eq_of_notMem h, crossSymm] at v
  omega

private theorem selectOutside (S C : Finset Ix) (sub : C ⊆ S) (small : C.card < S.card)
    (meet : ∀ i ∈ C, ∀ k ∈ C, (B i ∩ B k).card ≠ 0) :
    ∃ i ∈ S \ C, (i ∉ completeRows B S C ∨ completeRows B S C = S \ C) ∧
      (edges2 B S = 0 ∨ 0 < (S.filter fun k => (B i ∩ B k).card = 0).card) := by
  by_cases all : ∀ i ∈ S \ C, ∀ k ∈ C, (B i ∩ B k).card ≠ 0
  · have full : completeRows B S C = S \ C := filter_eq_self.mpr all
    by_cases isolated : ∀ i ∈ S \ C, ∀ k ∈ S, (B i ∩ B k).card ≠ 0
    · obtain ⟨i, hi, hC⟩ := exists_mem_notMem_of_card_lt_card small
      refine ⟨i, mem_sdiff.mpr ⟨hi, hC⟩, Or.inr full, Or.inl ?_⟩
      refine sum_eq_zero ?_
      intro a ha
      refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
      intro k hk
      obtain ⟨hk, he⟩ := mem_filter.mp hk
      by_cases ac : a ∈ C
      · by_cases kc : k ∈ C
        · exact meet a ac k kc he
        · rw [inter_comm] at he
          exact all k (mem_sdiff.mpr ⟨hk, kc⟩) a ac he
      · exact isolated a (mem_sdiff.mpr ⟨ha, ac⟩) k hk he
    · push Not at isolated
      obtain ⟨i, hi, k, hk, he⟩ := isolated
      exact ⟨i, hi, Or.inr full, Or.inr (card_pos.mpr ⟨k, mem_filter.mpr ⟨hk, he⟩⟩)⟩
  · push Not at all
    obtain ⟨i, hi, k, hk, he⟩ := all
    exact ⟨i, hi, Or.inl (fun m => (mem_filter.mp m).2 k hk he),
      Or.inr (card_pos.mpr ⟨k, mem_filter.mpr ⟨sub hk, he⟩⟩)⟩

include size in
private theorem eraseOutside (S C : Finset Ix) (sub : C ⊆ S) (small : C.card < S.card)
    (meet : ∀ i ∈ C, ∀ k ∈ C, (B i ∩ B k).card ≠ 0)
    (bound : edges2 B S + 18 ≤ 2 * S.card) (lo : 9 < S.card) :
    ∃ i ∈ S \ C, (i ∉ completeRows B S C ∨ completeRows B S C = S \ C) ∧
      edges2 B (S.erase i) + 18 ≤ 2 * (S.erase i).card := by
  obtain ⟨i, hi, hfull, he⟩ := selectOutside B S C sub small meet
  refine ⟨i, hi, hfull, ?_⟩
  have m := (mem_sdiff.mp hi).1
  have := eraseEdges B size S i m
  rw [card_erase_of_mem m]
  omega

include size in
theorem trimEdges (S : Finset Ix) (bound : edges2 B S + 18 ≤ 2 * S.card)
    (n : ℕ) (lo : 9 ≤ n) (hi : n ≤ S.card) :
    ∃ T ⊆ S, T.card = n ∧ edges2 B T + 18 ≤ 2 * T.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases done : S.card = n
    · exact ⟨S, Subset.rfl, done, bound⟩
    obtain ⟨i, hi', _, hb⟩ := eraseOutside B size S ∅ (empty_subset _)
      (by rw [card_empty]; omega) (by simp) bound (by omega)
    have m := (mem_sdiff.mp hi').1
    obtain ⟨T, hT, ht, hb'⟩ := ih (S.erase i) (erase_ssubset m) hb
      (by rw [card_erase_of_mem m]; omega)
    exact ⟨T, hT.trans (erase_subset _ _), ht, hb'⟩

private theorem preserveKey (S : Finset Ix) (n : 21 < S.card) (y : Pt) (key : keyClass B S y)
    (i : Ix) (hi : i ∈ S \ cls B S y)
    (pick : i ∉ completeRows B S (cls B S y) ∨
      completeRows B S (cls B S y) = S \ cls B S y) :
    keyClass B (S.erase i) y := by
  obtain ⟨m, nm⟩ := mem_sdiff.mp hi
  have eq : cls B (S.erase i) y = cls B S y := by
    unfold cls at nm ⊢
    rw [filter_erase, erase_eq_of_notMem nm]
  unfold keyClass
  rw [eq]
  rcases key with big | ⟨five, hits⟩
  · exact Or.inl big
  refine Or.inr ⟨five, ?_⟩
  have del : completeRows B (S.erase i) (cls B S y) =
      (completeRows B S (cls B S y)).erase i := by
    have diff : S.erase i \ cls B S y = (S \ cls B S y).erase i := by
      ext k
      simp only [mem_sdiff, mem_erase, and_assoc]
    unfold completeRows
    rw [diff, filter_erase]
  rw [del]
  rcases pick with absent | full
  · rwa [erase_eq_of_notMem absent]
  · rw [full, card_erase_of_mem (mem_sdiff.mpr ⟨m, nm⟩)]
    have := card_sdiff_add_card_eq_card (show cls B S y ⊆ S from filter_subset _ _)
    omega

/- Preserve a class and its required complete rows while reducing to the finite
   extension test on 21 rows. The hypothesis lemmaB includes the ten-row case. -/
include size linear cap in
theorem forbidKey (test : lemmaB) (x : Pt) (hx : x ∈ reg B) (S : Finset Ix)
    (sub : S ⊆ kept B x) (bound : edges2 B S + 18 ≤ 2 * S.card) (n : 21 ≤ S.card)
    (y : Pt) : ¬ keyClass B S y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases done : S.card = 21
    · exact test B S x size linear cap hx sub done (by omega) y
    intro key
    have csub : cls B S y ⊆ pencil B y := filter_subset_filter _ (subset_univ _)
    have ccap := (card_le_card csub).trans (cap y)
    have meet : ∀ i ∈ cls B S y, ∀ k ∈ cls B S y, (B i ∩ B k).card ≠ 0 := by
      intro i hi k hk
      exact (commonPointPositive B (mem_filter.mp hi).2 (mem_filter.mp hk).2).ne'
    obtain ⟨i, hi, pick, hb⟩ := eraseOutside B size S (cls B S y) (filter_subset _ _)
      (by omega) meet bound (by omega)
    have m := (mem_sdiff.mp hi).1
    exact ih (S.erase i) (erase_ssubset m) ((erase_subset _ _).trans sub) hb
      (by rw [card_erase_of_mem m]; omega) (preserveKey B S (by omega) y key i hi pick)

end Packing43
