import Base

/- Jasonodomjr2 with ChatGPT.
   Global identities, a deletion lemma, and the degree-seven obstruction.
   All counts of disjoint pairs include both orders. -/

namespace Packing43
open Finset

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)

include size in
theorem incidenceTotal :
    (∑ x, (pencil B x).card) = 231 := by
  have h := weightedIncidences (univ : Finset (Fin 43)) univ B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, univ_inter, size,
    card_fin] at h
  exact h

/- In each nonempty pencil, every block covers six new companions.
The point itself is excluded from the missed neighbors in this identity. -/
include size linear in
theorem pencilCoverage (x : Fin 43) (hx : 0 < (pencil B x).card) :
    6 * (pencil B x).card + (neighborhood B x).card = 42 := by
  have hm : ¬ missed B x x := by
    unfold missed
    rw [inter_self]
    exact Nat.ne_of_gt hx
  have h := localIncidences B linear univ x (mem_univ _)
  simp only [univ_inter, size, sum_const, nsmul_eq_mul, Nat.cast_id, card_fin,
    ite_eq_right hm] at h
  unfold neighborhood
  omega

include size linear in
theorem pointDegreeSeven (x : Fin 43) :
    (pencil B x).card ≤ 7 := by
  by_cases h : 0 < (pencil B x).card
  · have := pencilCoverage B size linear x h
    omega
  · omega

/- A block meets itself in seven points, and contributes one for every
other meeting block. The 39 terms count all 33 blocks and six repeats. -/
include size linear in
theorem blockDegreeTotal (i : Fin 33) :
    (∑ x ∈ B i, (pencil B x).card) + disjointCount B i = 39 := by
  have h := weightedIncidences (B i) univ B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h
  have e : (∑ j : Fin 33, ((B i ∩ B j).card +
      if (B i ∩ B j).card = 0 then 1 else 0)) = ∑ j : Fin 33, (1 + if j = i then 6 else 0) := by
    refine sum_congr rfl ?_
    intro j _
    by_cases hij : i = j
    · subst j
      simp [size]
    · have := linear i j hij
      rw [ite_eq_right (Ne.symm hij)]
      split <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter] at e
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_fin, sum_ite_eq',
    mem_univ, ite_true] at e
  unfold pencil disjointCount
  rw [h]
  exact e

include size linear in
theorem degreeSquareTotal :
    (∑ x, (pencil B x).card * (pencil B x).card) +
    (∑ i, disjointCount B i) = 1287 := by
  have w := weightedIncidences (univ : Finset (Fin 33)) univ (pencil B)
      (fun x => (pencil B x).card)
  have dual (i : Fin 33) : (univ.filter fun x => i ∈ pencil B x) = B i := by
    ext x
    simp [pencil]
  simp only [univ_inter, dual] at w
  rw [← w, ← sum_add_distrib]
  simp only [blockDegreeTotal B size linear, sum_const, nsmul_eq_mul, Nat.cast_id, card_fin]
  decide

/-- This is (6-d)(5-d), expressed without negative natural numbers
also for d = 7. -/
def degreeCost (d : ℕ) : ℕ := (6-d)*(5-d) + (d-6)*(d-5)

private theorem costFormula (d : ℕ) (h : d ≤ 7) :
    d*d + 30 = 11*d + degreeCost d := by
  have all : ∀ j : Fin 8, j.val*j.val + 30 = 11*j.val + degreeCost j.val := by decide
  exact all ⟨d, by omega⟩

include size linear in
theorem disjointDegreeIdentity :
    (∑ i, disjointCount B i) + (∑ x, degreeCost (pencil B x).card) = 36 := by
  have h : (∑ x, ((pencil B x).card * (pencil B x).card + 30)) =
      ∑ x, (11*(pencil B x).card + degreeCost (pencil B x).card) :=
    sum_congr rfl fun x _ => costFormula _ (pointDegreeSeven B size linear x)
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, card_fin,
    ← mul_sum, incidenceTotal B size] at h
  have := degreeSquareTotal B size linear
  omega

include size linear in
theorem disjointTotalLe : (∑ i, disjointCount B i) ≤ 36 := by
  have := disjointDegreeIdentity B size linear
  omega

include size linear in
theorem disjointTotalOfSeven (x : Fin 43) (hx : (pencil B x).card = 7) :
    (∑ i, disjointCount B i) ≤ 34 := by
  have h := disjointDegreeIdentity B size linear
  have h1 : degreeCost (pencil B x).card ≤ ∑ y, degreeCost (pencil B y).card :=
    single_le_sum (f := fun y => degreeCost (pencil B y).card)
      (fun _ _ => Nat.zero_le _) (mem_univ _)
  rw [hx] at h1
  have : degreeCost 7 = 2 := by decide
  omega


variable (cap : ∀ y, (pencil B y).card ≤ 6)

include cap in
theorem deficitIncidences (S : Finset Pt) :
    (∑ y ∈ S, deficit B y) + (∑ y ∈ S, (pencil B y).card) = S.card * 6 := by
  rw [← sum_add_distrib]
  exact (sum_eq_card_nsmul (b := 6) (fun y _ => Nat.sub_add_cancel (cap y))).trans
    (nsmul_eq_mul _ _)

include size cap in
theorem deficitTotal : (∑ y, deficit B y) = 27 := by
  have h := deficitIncidences B cap univ
  rw [incidenceTotal B size, card_fin] at h
  omega

include size linear cap in
theorem disjointDefectIdentity :
    (∑ i, disjointCount B i) + 2 * defect B = 36 := by
  have cost : (∑ y, degreeCost (pencil B y).card) = 2 * defect B := by
    unfold defect
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro y _
    have cases : ∀ d : Fin 7, degreeCost d.val = 2 * (6 - d.val).choose 2 := by decide
    exact cases ⟨(pencil B y).card, Nat.lt_succ_of_le (cap y)⟩
  rw [← cost]
  exact disjointDegreeIdentity B size linear

include size linear cap in
theorem blockDeficits (i : Ix) :
    disjointCount B i + 3 = ∑ y ∈ B i, deficit B y := by
  have h := deficitIncidences B cap (B i)
  rw [size] at h
  have := blockDegreeTotal B size linear i
  exact Nat.add_right_cancel (m := ∑ y ∈ B i, (pencil B y).card) (by rw [h, Nat.add_right_comm, Nat.add_comm (disjointCount B i), this])


theorem edges2_mono {S T : Finset Ix} (h : S ⊆ T) : edges2 B S ≤ edges2 B T := by
  unfold edges2
  refine le_trans (sum_le_sum (s := S) (g := fun i =>
    (T.filter fun k => (B i ∩ B k).card = 0).card) ?_) ?_
  · exact fun _ _ => card_le_card (filter_subset_filter _ h)
  · exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

include size in
theorem edges2_erase {S : Finset Ix} {i : Ix} (hi : i ∈ S) :
    edges2 B (S.erase i) + 2 * (S.filter fun k => (B i ∩ B k).card = 0).card =
      edges2 B S := by
  let W (u v : Ix) : ℕ := if (B u ∩ B v).card = 0 then 1 else 0
  have row (u : Ix) : (∑ v ∈ S.erase i, W u v) + W i u = ∑ v ∈ S, W u v := by
    have symm : W i u = W u i := by simp [W, inter_comm (B i)]
    rw [symm, sum_erase_add _ _ hi]
  have col : (∑ u ∈ S.erase i, W i u) = ∑ u ∈ S, W i u := by
    have hz : W i i = 0 := by unfold W; rw [inter_self, size]; decide
    simpa only [hz, Nat.add_zero] using sum_erase_add S (W i) hi
  have h := sum_congr (s₁ := S.erase i) rfl (fun u _ => row u)
  rw [sum_add_distrib, col] at h
  simp only [edges2, card_filter, two_mul]
  rw [← Nat.add_assoc, h, sum_erase_add _ _ hi]


/- Delete a vertex of maximum degree. If the graph is a matching plus
isolated vertices, the number of ordered edges is at most the order. -/
include size in
theorem edges2_step (S : Finset Ix) (n : ℕ)
    (hne : 0 < S.card) (hc : S.card ≤ n + 2) (he : edges2 B S ≤ n + 4) :
    ∃ T ⊆ S, T.card = S.card - 1 ∧ edges2 B T ≤ n := by
  let d (i : Ix) := (S.filter fun k => (B i ∩ B k).card = 0).card
  obtain ⟨i, hi, hmax⟩ := exists_max_image S d (card_pos.mp hne)
  refine ⟨S.erase i, erase_subset _ _, card_erase_of_mem hi, ?_⟩
  have h : edges2 B (S.erase i) + 2 * d i = edges2 B S := edges2_erase B size hi
  have hbound : edges2 B S ≤ S.card * d i := by
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using! sum_le_sum hmax
  by_cases h0 : d i = 0
  · rw [h0, Nat.mul_zero] at hbound
    omega
  by_cases h1 : d i = 1
  · rw [h1, Nat.mul_one] at hbound
    omega
  omega

include size in
theorem edges2_reduce23 (S : Finset Ix) (hc : S.card = 26) (he : edges2 B S ≤ 34) :
    ∃ T ⊆ S, T.card = 23 ∧ edges2 B T ≤ 22 := by
  obtain ⟨U, hu, cu, eu⟩ := edges2_step B size S 30 (by omega) (by omega) he
  obtain ⟨V, hv, cv, ev⟩ := edges2_step B size U 26 (by omega) (by omega) eu
  obtain ⟨T, ht, ct, et⟩ := edges2_step B size V 22 (by omega) (by omega) ev
  exact ⟨T, Subset.trans ht (Subset.trans hv hu), by omega, et⟩


/- The pencil covers the other 42 points. Its blocks, with x removed,
are the seven columns. Every block off the pencil is transversal. -/
include size linear in
theorem arrayAtSeven (x : Pt) (hx : (pencil B x).card = 7)
    (S : Finset Ix) (hs : S ⊆ off B x) : arrayAt B S x := by
  have outside : ∀ i ∈ S, x ∉ B i := by
    intro i hi hxi
    exact (mem_sdiff.mp (hs hi)).2 (mem_filter.mpr ⟨mem_univ i, hxi⟩)
  have hc : (neighborhood B x).card = 0 := by
    have h := pencilCoverage B size linear x (by omega)
    omega
  have covered (y : Pt) : ∃ i : ↥(pencil B x), y ∈ B i.val := by
    have hn : ¬ missed B x y := by
      intro h
      have hm : y ∈ neighborhood B x := mem_filter.mpr ⟨mem_univ y, h⟩
      rw [card_eq_zero.mp hc] at hm
      exact notMem_empty _ hm
    obtain ⟨i, hi⟩ := card_ne_zero.mp hn
    exact ⟨⟨i, (mem_inter.mp hi).1⟩, (mem_filter.mp (mem_inter.mp hi).2).2⟩
  let pick (y : Pt) := Classical.choose (covered y)
  let e := equivFinOfCardEq hx
  let col (y : Pt) := e (pick y)
  let source (c : Fin 7) := (e.symm c).val
  have source_mem (c : Fin 7) : source c ∈ pencil B x := (e.symm c).property
  have hcol (y : Pt) (hy : y ≠ x) (c : Fin 7) : col y = c ↔ y ∈ B (source c) := by
    have py : y ∈ B (pick y).val := Classical.choose_spec (covered y)
    constructor
    · intro h
      subst c
      unfold source col
      rw [Equiv.symm_apply_apply]
      exact py
    · intro hym
      have key : (pick y).val = source c :=
        card_le_one.mp (dualLinear B linear x y hy.symm)
          _ (mem_inter.mpr ⟨(pick y).property, mem_filter.mpr ⟨mem_univ _, py⟩⟩)
          _ (mem_inter.mpr ⟨source_mem c, mem_filter.mpr ⟨mem_univ _, hym⟩⟩)
      have h : pick y = e.symm c := Subtype.ext key
      unfold col
      rw [h, Equiv.apply_symm_apply]
  refine ⟨outside, col, ?_, ?_⟩
  · intro c
    have hf : (univ.filter fun y => y ≠ x ∧ col y = c) = (B (source c)).erase x := by
      ext y
      rw [mem_filter, mem_erase, and_iff_right (mem_univ _)]
      exact and_congr_right fun hy => hcol y hy c
    rw [hf, card_erase_of_mem (mem_filter.mp (source_mem c)).2, size]
  · intro i hi
    have bound (c : Fin 7) (_ : c ∈ univ) :
        ((B i).filter fun y => col y = c).card ≤ 1 := by
      have ne : i ≠ source c := by
        intro h
        subst i
        exact outside _ hi (mem_filter.mp (source_mem c)).2
      refine le_trans (card_le_card ?_) (linear i (source c) ne)
      intro y hy
      obtain ⟨hy, hcy⟩ := mem_filter.mp hy
      exact mem_inter.mpr ⟨hy, (hcol y (fun eq => outside _ hi (eq ▸ hy)) c).mp hcy⟩
    have hall := (sum_eq_sum_iff_of_le bound).mp (by
      rw [sum_card_fiberwise_eq_card_filter]
      simp [size])
    exact fun c => hall c (mem_univ _)


include size linear in
theorem pointDegreeSix (ha : lemmaA) (x : Pt) : (pencil B x).card ≤ 6 := by
  have h := pointDegreeSeven B size linear x
  by_contra h6
  have hx : (pencil B x).card = 7 := by omega
  have hc : (off B x).card = 26 := by
    rw [off, card_sdiff_of_subset (subset_univ _), card_fin, hx]
  have he : edges2 B (off B x) ≤ 34 :=
    le_trans (edges2_mono B (subset_univ _)) (disjointTotalOfSeven B size linear x hx)
  obtain ⟨S, hs, cs, es⟩ := edges2_reduce23 B size (off B x) hc he
  have := ha B S x size linear cs (arrayAtSeven B size linear x hx S hs)
  omega

end Packing43

