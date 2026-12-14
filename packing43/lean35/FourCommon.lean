import Prefix
import Pairs

/- Jasonodomjr2 with ChatGPT.
   Geometry of two disjoint regular pencils. Count cross misses and
   retain the marked rows while trimming the remaining array. -/
namespace Packing43
open Finset

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ y, (pencil B y).card ≤ 6)

def pairMiss (S T : Finset Ix) :=
  ∑ i ∈ S, (T.filter fun k => (B i ∩ B k).card = 0).card

theorem pairMissSym (S T : Finset Ix) : pairMiss B S T = pairMiss B T S := by
  unfold pairMiss
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by rw [inter_comm]

theorem pairMissSplit (S T U : Finset Ix) (sub : T ⊆ S) :
    pairMiss B (S \ T) U + pairMiss B T U = pairMiss B S U := sum_sdiff sub

theorem pairMissPencil (y : Pt) :
    pairMiss B (pencil B y) (pencil B y) = 0 := by
  refine sum_eq_zero fun i hi => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro k hk
  obtain ⟨hk,h⟩ := mem_filter.mp hk
  exact (card_ne_zero.mpr ⟨y,mem_inter.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hk).2⟩⟩) h

theorem pencilOff {x y : Pt} (m : missed B x y) : pencil B y ⊆ off B x := by
  intro i hi
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro h
  exact (card_ne_zero.mpr ⟨i,mem_inter.mpr ⟨h,hi⟩⟩) m

include size linear in
theorem commonCross (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B)
    (m : missed B x y) :
    pairMiss B (pencil B y) (pencil B x) +
      (neighborhood B x ∩ neighborhood B y).card = 5 := by
  have yx : y ∈ neighborhood B x := mem_filter.mpr ⟨mem_univ _,m⟩
  have h := pencilCount B linear y hy (neighborhood B x)
  rw [filterMiss,sizeSix B size linear x hx,ite_eq_left yx] at h
  have eq : ∑ i ∈ pencil B y, (neighborhood B x ∩ B i).card =
      pairMiss B (pencil B y) (pencil B x) + 6 := by
    have six : (pencil B y).card = 6 := (mem_filter.mp hy).2
    have c : (∑ _i ∈ pencil B y, (1 : ℕ)) = 6 := by simp [six]
    unfold pairMiss
    rw [←c,←sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    have out := (mem_sdiff.mp (pencilOff B m hi)).2
    exact offPencilExact B size linear x hx i fun h => out (mem_filter.mpr ⟨mem_univ _,h⟩)
  omega

theorem splitCost (S T : Finset Ix) (sub : T ⊆ S) (empty : pairMiss B T T = 0) :
    edges2 B (S \ T) + 2 * pairMiss B T S = edges2 B S := by
  have a := pairMissSplit B S T (S \ T) sub
  have b := pairMissSplit B S T S sub
  have c := pairMissSplit B S T T sub
  rw [pairMissSym B T (S \ T),pairMissSym B S (S \ T)] at a
  rw [pairMissSym B S T] at c
  change pairMiss B (S \ T) (S \ T) + 2 * pairMiss B T S = pairMiss B S S
  omega

include size linear cap in
theorem exteriorCost (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B)
    (m : missed B x y) :
    edges2 B (off B x \ pencil B y) + 2 * defect B =
      2 * (h B x + h B y + 5 - (neighborhood B x ∩ neighborhood B y).card) := by
  have h1 := splitCost B (off B x) (pencil B y) (pencilOff B m) (pairMissPencil B y)
  have h2 := pairMissSplit B univ (pencil B x) (pencil B y) (subset_univ _)
  rw [pairMissSym B _ (pencil B y),pairMissSym B (pencil B x) (pencil B y),
      pairMissSym B univ (pencil B y)] at h2
  have h3 := offEdges B size linear cap (disjointDefectIdentity B size linear cap) x hx
  have h4 := pencilDisjoint B size linear cap y hy
  have h5 := commonCross B size linear x hx y hy m
  change h B y + pairMiss B (pencil B y) univ = 9 at h4
  change pairMiss B (pencil B y) (off B x) + _ = _ at h2
  omega


include size in
theorem trimProtected (S C : Finset Ix) (bound : edges2 B S + 18 ≤ 2 * S.card)
    (sub : C ⊆ S) (meet : ∀ i ∈ C, ∀ k ∈ C, (B i ∩ B k).card ≠ 0)
    (n : ℕ) (lo : 9 ≤ n) (low : C.card ≤ n) (hi : n ≤ S.card) :
    ∃ T ⊆ S, C ⊆ T ∧ T.card = n ∧ edges2 B T + 18 ≤ 2 * T.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases done : S.card = n
    · exact ⟨S,Subset.rfl,sub,done,bound⟩
    have pick : ∃ i ∈ S, i ∉ C ∧
        (edges2 B S = 0 ∨ 0 < (S.filter fun k => (B i ∩ B k).card = 0).card) := by
      by_cases none : ∀ i ∈ S, ∀ k ∈ S, (B i ∩ B k).card ≠ 0
      · obtain ⟨i,hi,ic⟩ := exists_mem_notMem_of_card_lt_card
          (show C.card < S.card by omega)
        refine ⟨i,hi,ic,.inl (sum_eq_zero ?_)⟩
        intro j hj
        exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun k hk =>
          none j hj k (mem_filter.mp hk).1 (mem_filter.mp hk).2)
      · push Not at none
        obtain ⟨i,hi,k,hk,h⟩ := none
        by_cases ic : i ∈ C
        · refine ⟨k,hk,fun kc => meet i ic k kc h,.inr (card_pos.mpr ⟨i,?_⟩)⟩
          exact mem_filter.mpr ⟨hi,by rw [inter_comm,h]⟩
        · exact ⟨i,hi,ic,.inr (card_pos.mpr ⟨k,mem_filter.mpr ⟨hk,h⟩⟩)⟩
    obtain ⟨i,hi,ic,pos⟩ := pick
    have count := card_erase_of_mem hi
    have drop := eraseEdges B size S i hi
    obtain ⟨T,ts,ct,t,e⟩ := ih (S.erase i) (erase_ssubset hi) (by omega)
      (subset_erase.mpr ⟨sub,ic⟩) (by omega)
    exact ⟨T,ts.trans (erase_subset _ _),ct,t,e⟩


end Packing43
#print axioms Packing43.exteriorCost
#print axioms Packing43.trimProtected
