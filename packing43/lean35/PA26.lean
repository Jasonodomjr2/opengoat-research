import High

/- Jasonodomjr2 with ChatGPT.
   A direct 26-row reduction for a point of degree seven.
   Every column contains two fives unless some class has size six.
   In the former case an integer moment bound locates a pair of fives
   with combined leave incidence at most twelve. -/
namespace Packing43.Moments
open Finset

variable (a : Membership 26)
  (binary : ∀ c i, a c i = 0 ∨ a c i = 1)
  (seven : ∀ i, ∑ c, a c i = 7)
  (sparse : ∀ i j, i ≠ j → ∑ c, a c i * a c j ≤ 1)
  (col : Fin 42 → Fin 7)
  (width : ∀ j, (column col j).card = 6)
  (cover : ∀ j i, ∑ c ∈ column col j, a c i = 1)

def penalty (t u : ℤ) : ℤ := (u - t) * (u - t - 1)

theorem penaltyNonneg (t u : ℤ) : 0 ≤ penalty t u := by
  unfold penalty
  by_cases h : u ≤ t
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem penaltyPair (t u v : ℤ) (ht : t ≤ 5) (huv : 17 ≤ u + v) :
    2 * (8 - t)^2 ≤ penalty t u + penalty t v := by
  unfold penalty
  have h1 := mul_nonneg (show 0 ≤ u + v - 17 by omega) (show 0 ≤ 16 - 2*t by omega)
  have h2 := penaltyNonneg 0 (u - 8)
  have h3 := penaltyNonneg 0 (v - 8)
  unfold penalty at h2 h3
  linarith

include cover in
theorem columnSum26 (j : Fin 7) : (∑ c ∈ column col j, size a c) = 26 := by
  unfold size
  rw [sum_comm]
  norm_num [cover]

include width cover in
theorem partner26 (j : Fin 7) (c : Fin 42) (hc : c ∈ column col j) (u : ℤ)
    (h : size a c + 5 * (u - 1) < 26) :
    ∃ d ∈ column col j, c ≠ d ∧ u ≤ size a d := by
  by_contra none
  have ub : ∑ d ∈ (column col j).erase c, size a d ≤
      ∑ _d ∈ (column col j).erase c, (u - 1) := by
    refine sum_le_sum fun d hd => ?_
    obtain ⟨ne,mem⟩ := mem_erase.mp hd
    by_contra bad
    exact none ⟨d,mem,Ne.symm ne,by omega⟩
  rw [sum_const,card_erase_of_mem hc,width,nsmul_eq_mul] at ub
  have sum := add_sum_erase (column col j) (size a) hc
  rw [columnSum26 a col cover j] at sum
  norm_num at ub
  omega

include width cover in
theorem twoFives26 (cap : ∀ c, size a c ≤ 5) (j : Fin 7) :
    ∃ c ∈ column col j, ∃ d ∈ column col j, c ≠ d ∧ size a c = 5 ∧ size a d = 5 := by
  have first : ∃ c ∈ column col j, size a c = 5 := by
    by_contra none
    have ub : ∑ c ∈ column col j, size a c ≤ ∑ _c ∈ column col j, (4 : ℤ) := by
      refine sum_le_sum fun c hc => ?_
      have h := cap c
      have ne : size a c ≠ 5 := fun eq => none ⟨c,hc,eq⟩
      omega
    rw [columnSum26 a col cover j,sum_const,width,nsmul_eq_mul] at ub
    norm_num at ub
  obtain ⟨c,hc,ec⟩ := first
  obtain ⟨d,hd,ne,ed⟩ := partner26 a col width cover j c hc 5 (by omega)
  exact ⟨c,hc,d,hd,ne,ec,le_antisymm (cap d) ed⟩


include binary seven sparse in
theorem upperPenalty (t : ℤ) :
    (∑ c, penalty t (shifted a c)) ≤
      total a ^ 2 + 13 * total a + 192 - (2*t+1) * (7 * total a + 28) + 42 * (t^2+t) := by
  have exp (c : Fin 42) : penalty t (shifted a c) =
      shifted a c ^ 2 - (2*t+1) * shifted a c + (t^2+t) := by
    unfold penalty
    ring
  simp_rw [exp]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,shiftedTotal a seven,sum_const,
      card_fin,nsmul_eq_mul]
  have h := shiftedSquares a binary seven sparse
  norm_num at h ⊢
  linarith

theorem penaltyConflict (L : ℤ) (lo : 0 ≤ L) (hi : L ≤ 34)
    (cost : ∀ t : ℤ, t ≤ 5 → 14 * (8-t)^2 ≤
      L^2 + 13*L + 192 - (2*t+1) * (7*L + 28) + 42*(t^2+t)) : False := by
  by_cases h1 : L ≤ 22
  · have h := cost 0 (by norm_num)
    have p := mul_nonneg lo (show 0 ≤ 22-L by omega)
    norm_num at h
    linarith
  by_cases h2 : L ≤ 30
  · have h := cost 4 (by norm_num)
    have p := mul_nonneg (show 0 ≤ L-23 by omega) (show 0 ≤ 30-L by omega)
    norm_num at h
    linarith
  have h := cost 5 (by norm_num)
  have p := mul_nonneg (show 0 ≤ L-31 by omega) (show 0 ≤ 34-L by omega)
  norm_num at h
  linarith

include binary seven sparse width cover in
theorem pairedFives26 (small : total a ≤ 34) (cap : ∀ c, size a c ≤ 5) :
    ∃ c d, c ≠ d ∧ col c = col d ∧ size a c = 5 ∧ size a d = 5 ∧
      incidences a c + incidences a d ≤ 12 := by
  by_contra none
  have lo : 0 ≤ total a :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => nonnegative a binary seven sparse i j
  refine penaltyConflict (total a) lo small ?_
  intro t ht
  have columnCost (j : Fin 7) :
      2 * (8-t)^2 ≤ ∑ c ∈ column col j, penalty t (shifted a c) := by
    obtain ⟨c,hc,d,hd,ne,ec,ed⟩ := twoFives26 a col width cover cap j
    have same : col c = col d := (mem_filter.mp hc).2.trans (mem_filter.mp hd).2.symm
    have large : 17 ≤ shifted a c + shifted a d := by
      rw [shiftedIdentity,shiftedIdentity]
      unfold deficit
      by_contra bad
      exact none ⟨c,d,ne,same,ec,ed,by omega⟩
    have sub : ({c,d} : Finset (Fin 42)) ⊆ column col j := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption
    calc
      _ ≤ penalty t (shifted a c) + penalty t (shifted a d) := penaltyPair t _ _ ht large
      _ = ∑ x ∈ ({c,d} : Finset (Fin 42)), penalty t (shifted a x) := by simp [ne]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => penaltyNonneg _ _)
  have bound : (∑ _j : Fin 7, 2 * (8-t)^2) ≤
      ∑ j, ∑ c ∈ column col j, penalty t (shifted a c) :=
    sum_le_sum fun j _ => columnCost j
  rw [sumColumns col (fun c => penalty t (shifted a c)),sum_const,card_fin,nsmul_eq_mul] at bound
  norm_num at bound
  linarith [upperPenalty a binary seven sparse t]


include binary seven sparse width cover in
theorem pairDichotomy26 (small : total a ≤ 34) (cap : ∀ c, size a c ≤ 6) :
    ∃ c d, c ≠ d ∧ col c = col d ∧
      ((size a c = 6 ∧ 4 ≤ size a d) ∨
       (size a c = 5 ∧ size a d = 5 ∧ incidences a c + incidences a d ≤ 12)) := by
  by_cases six : ∃ c, size a c = 6
  · obtain ⟨c,hc⟩ := six
    have cm : c ∈ column col (col c) := by simp [column]
    obtain ⟨d,dm,ne,hd⟩ := partner26 a col width cover (col c) c cm 4 (by omega)
    exact ⟨c,d,ne,(mem_filter.mp dm).2.symm,.inl ⟨hc,hd⟩⟩
  · have cap5 (c : Fin 42) : size a c ≤ 5 := by
      have := cap c
      have ne : size a c ≠ 6 := fun h => six ⟨c,h⟩
      omega
    obtain ⟨c,d,ne,same,hc,hd,hcd⟩ := pairedFives26 a binary seven sparse col width cover small cap5
    exact ⟨c,d,ne,same,.inr ⟨hc,hd,hcd⟩⟩

end Packing43.Moments

namespace Packing43
open Finset

def classLeave (B : Blocks) (S : Finset Ix) (y : Pt) :=
  ∑ i ∈ cls B S y, (S.filter fun k => (B i ∩ B k).card = 0).card

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)

include size linear in
theorem classCapSeven (x : Pt) (hx : (pencil B x).card = 7) (y : Pt) :
    (cls B (off B x) y).card ≤ 6 := by
  have hc : (neighborhood B x).card = 0 := by
    have h := pencilCoverage B size linear x (by omega)
    omega
  have hn : ¬ missed B x y := by
    intro h
    have hm : y ∈ neighborhood B x := mem_filter.mpr ⟨mem_univ y,h⟩
    rw [card_eq_zero.mp hc] at hm
    exact notMem_empty _ hm
  obtain ⟨i,hi⟩ := card_ne_zero.mp hn
  have sub : cls B (off B x) y ⊆ (pencil B y).erase i := by
    intro k hk
    obtain ⟨ko,ky⟩ := mem_filter.mp hk
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,ky⟩⟩
    rintro rfl
    exact (mem_sdiff.mp ko).2 (mem_inter.mp hi).1
  have h := card_le_card sub
  rw [card_erase_of_mem (mem_inter.mp hi).2] at h
  have := pointDegreeSeven B size linear y
  omega


open Moments in
include size linear in
theorem pairAtSeven (x : Pt) (hx : (pencil B x).card = 7) :
    ∃ col : Pt → Fin 7,
      (∀ c, (univ.filter fun y => y ≠ x ∧ col y = c).card = 6) ∧
      (∀ i ∈ off B x, ∀ c, ((B i).filter fun y => col y = c).card = 1) ∧
      ∃ y z, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ col y = col z ∧
      (((cls B (off B x) y).card = 6 ∧ 4 ≤ (cls B (off B x) z).card) ∨
       ((cls B (off B x) y).card = 5 ∧ (cls B (off B x) z).card = 5 ∧
        classLeave B (off B x) y + classLeave B (off B x) z ≤ 12)) := by
  have rows : (off B x).card = 26 := by
    rw [off,card_sdiff_of_subset (subset_univ _),card_fin,hx]
  have few : edges2 B (off B x) ≤ 34 :=
    le_trans (edges2_mono B (subset_univ _)) (disjointTotalOfSeven B size linear x hx)
  obtain ⟨avoid,col,width,cover⟩ := arrayAtSeven B size linear x hx (off B x) (Subset.refl _)
  have count : (univ.erase x).card = 42 := by rw [card_erase_of_mem (mem_univ _),card_fin]
  let e := (equivFinOfCardEq count).symm
  let r := (equivFinOfCardEq rows).symm
  have small : total (tableOf B e r) ≤ 34 := by
    rw [tableTotal B e r avoid size linear]
    omega
  have cap (c : Fin 42) : Moments.size (tableOf B e r) c ≤ 6 := by
    rw [classSize]
    have := classCapSeven B size linear x hx (e c).val
    omega
  obtain ⟨c,d,ne,same,h⟩ := pairDichotomy26 (tableOf B e r) (tableBinary B e r)
    (rowOnes B e r avoid size) (rowSparse B e r avoid linear) (fun j => col (e j).val)
    (columnWidth e col width) (columnCover B e r avoid col cover) small cap
  refine ⟨col,width,cover,(e c).val,(e d).val,(mem_erase.mp (e c).property).1,
    (mem_erase.mp (e d).property).1,fun eq => ne (e.injective (Subtype.ext eq)),same,?_⟩
  simp only [classSize,classIncidences B e r avoid size linear] at h
  unfold classLeave
  omega

#print axioms pairAtSeven
end Packing43

