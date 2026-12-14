import Cliques

/- Jasonodomjr2 with ChatGPT.
   The last four-clique case, with four disjoint triples of missed points. -/
namespace Packing43
open Finset

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
  (C : Finset Pt) (cl : Clique B C) (four : C.card = 4)
  (disj : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (wSet B C i) (wSet B C j))

private def triples := C.biUnion (wSet B C)

private theorem countOutside (S : Finset Pt) :
    (∑ y ∈ S, outsideDegree B C y) = ∑ i ∈ exterior B C, (S ∩ B i).card := by
  have t := weightedIncidences S (exterior B C) B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at t
  rw [← t]
  refine sum_congr rfl ?_
  intro y _
  unfold outsideDegree pencil
  congr 1
  ext i
  simp

private theorem outsidePoint {y : Pt} {i : Ix} (hi : i ∈ exterior B C) (hy : y ∈ B i) :
    y ∉ C := by
  intro m
  have z : (C ∩ B i).card = 0 := (mem_filter.mp hi).2
  exact (card_pos.mpr ⟨y, mem_inter.mpr ⟨m, hy⟩⟩).ne' z

private theorem positiveOutside {y : Pt} {i : Ix} (hi : i ∈ exterior B C) (hy : y ∈ B i) :
    0 < outsideDegree B C y :=
  card_pos.mpr ⟨i, mem_inter.mpr ⟨hi, mem_filter.mpr ⟨mem_univ _, hy⟩⟩⟩

private theorem outsideOfMember {y : Pt} (hy : y ∈ C) : outsideDegree B C y = 0 := by
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro i hi
  obtain ⟨hi, m⟩ := mem_inter.mp hi
  exact outsidePoint B C hi (mem_filter.mp m).2 hy

private theorem triplesOutside {y : Pt} (hy : y ∈ triples B C) : y ∉ C := by
  obtain ⟨_, _, m⟩ := mem_biUnion.mp hy
  exact (mem_sdiff.mp m).2

include disj in
private theorem missesOne {y : Pt} (hy : y ∈ triples B C) : insideMiss B C y = 1 := by
  obtain ⟨x, hx, m⟩ := mem_biUnion.mp hy
  have nm := (mem_sdiff.mp m).2
  refine card_eq_one.mpr ⟨x, eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · exact mem_inter.mpr ⟨hx, mem_filter.mpr
      ⟨mem_univ _, missSym B _ _ (mem_filter.mp (mem_sdiff.mp m).1).2⟩⟩
  · intro z hz
    obtain ⟨hz, mz⟩ := mem_inter.mp hz
    by_contra ne
    exact disjoint_left.mp (disj z hz x hx ne)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, missSym B _ _ (mem_filter.mp mz).2⟩, nm⟩) m

private theorem missesNone {y : Pt} (hy : y ∉ C) (hm : y ∉ triples B C) :
    insideMiss B C y = 0 := by
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro x hx
  obtain ⟨hx, m⟩ := mem_inter.mp hx
  exact hm (mem_biUnion.mpr ⟨x, hx,
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, missSym B _ _ (mem_filter.mp m).2⟩, hy⟩⟩)

include four disj in
private theorem fourHits (i : Ix) (hits : ∀ x ∈ C, 1 ≤ (wSet B C x ∩ B i).card) :
    4 ≤ (triples B C ∩ B i).card := by
  have p : (↑C : Set Pt).PairwiseDisjoint (fun x => wSet B C x ∩ B i) := by
    intro x hx y hy ne
    exact (disj x hx y hy ne).mono (inter_subset_left) (inter_subset_left)
  have sub : C.biUnion (fun x => wSet B C x ∩ B i) ⊆ triples B C ∩ B i := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := mem_biUnion.mp hy
    obtain ⟨m, n⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x, hx, m⟩, n⟩
  apply le_trans _ (card_le_card sub)
  rw [card_biUnion p]
  have t : (∑ _x ∈ C, (1 : ℕ)) ≤ ∑ x ∈ C, (wSet B C x ∩ B i).card := sum_le_sum hits
  simpa [four] using t

include four disj in
private theorem triplesCard (w : ∀ x ∈ C, (wSet B C x).card = 3) : (triples B C).card = 12 := by
  have p : (↑C : Set Pt).PairwiseDisjoint (wSet B C) := by
    intro x hx y hy ne
    exact disj x hx y hy ne
  unfold triples
  rw [card_biUnion p]
  calc
    _ = ∑ _x ∈ C, (3 : ℕ) := sum_congr rfl w
    _ = 12 := by simp [four]

/- The twelve triple points supply at least 36 outside incidences, and each
   supplies at most three. Hence each is regular and occurs exactly thrice. -/
include linear degree cl four disj in
private theorem triplesRegular (twelve : (triples B C).card = 12)
    (nine : (exterior B C).card = 9)
    (hits : ∀ i ∈ exterior B C, 4 ≤ (triples B C ∩ B i).card) :
    ∀ y ∈ triples B C, y ∈ reg B ∧ outsideDegree B C y = 3 := by
  have eq : ∀ y ∈ triples B C, outsideDegree B C y + 4 = (pencil B y).card + 1 := by
    intro y hy
    have e := outsideDegreeEq B linear C cl y (triplesOutside B C hy)
    rwa [four, missesOne B C disj hy] at e
  have bound : ∀ y ∈ triples B C, outsideDegree B C y ≤ 3 := by
    intro y hy
    have := (degree y).2
    have := eq y hy
    omega
  have exactSum : (∑ y ∈ triples B C, outsideDegree B C y) = ∑ _y ∈ triples B C, (3 : ℕ) := by
    apply le_antisymm (sum_le_sum bound)
    rw [countOutside]
    apply le_trans _ (sum_le_sum hits)
    simp [nine, twelve]
  intro y hy
  have e := (sum_eq_sum_iff_of_le bound).mp exactSum y hy
  have d := eq y hy
  exact ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, e⟩

/- Each exterior block contains exactly four regular points, all from triples.
   It contains no exceptional point, so it intersects every block. -/
include size linear degree cl four in
private theorem outsideBalance
    (r : ∀ y ∈ triples B C, y ∈ reg B ∧ outsideDegree B C y = 3)
    (i : Ix) (hi : i ∈ exterior B C) (hits : 4 ≤ (triples B C ∩ B i).card) :
    triples B C ∩ B i = reg B ∩ B i ∧ disjointCount B i = 0 := by
  have noExc : (exc B ∩ B i).card = 0 := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro y hy
    obtain ⟨m, n⟩ := mem_inter.mp hy
    have low : (pencil B y).card = 4 := (mem_filter.mp m).2
    by_cases t : y ∈ triples B C
    · have high : (pencil B y).card = 6 := (mem_filter.mp (r y t).1).2
      omega
    have hc := outsidePoint B C hi n
    have e := outsideDegreeEq B linear C cl y hc
    have z := missesNone B C hc t
    have p := positiveOutside B C hi n
    omega
  have sub : triples B C ∩ B i ⊆ reg B ∩ B i := by
    intro y hy
    exact mem_inter.mpr ⟨(r y (mem_inter.mp hy).1).1, (mem_inter.mp hy).2⟩
  have c := card_le_card sub
  have b := blockBalance B size linear degree i
  exact ⟨eq_of_subset_of_card_le sub (by omega), by omega⟩

include linear cl four in
private theorem coveredRegular
    (b : ∀ i ∈ exterior B C, triples B C ∩ B i = reg B ∩ B i ∧ disjointCount B i = 0) :
    reg B ⊆ C ∪ triples B C := by
  intro y hy
  by_cases m : y ∈ C
  · exact mem_union_left _ m
  have six : (pencil B y).card = 6 := (mem_filter.mp hy).2
  have e := outsideDegreeEq B linear C cl y m
  have p : 0 < outsideDegree B C y := by omega
  obtain ⟨i, hi⟩ := card_pos.mp p
  obtain ⟨hi, n⟩ := mem_inter.mp hi
  have inB : y ∈ reg B ∩ B i := mem_inter.mpr ⟨hy, (mem_filter.mp n).2⟩
  rw [← (b i hi).1] at inB
  exact mem_union_right _ (mem_inter.mp inB).1

include size linear degree cl four in
private theorem oddOutside (twelve : (triples B C).card = 12)
    (r : ∀ y ∈ triples B C, y ∈ reg B ∧ outsideDegree B C y = 3)
    (sub : reg B ⊆ C ∪ triples B C) :
    ∀ y ∉ C, outsideDegree B C y = 1 ∨ outsideDegree B C y = 3 := by
  have z : (exc B).card = 0 := by
    have t := (card_le_card sub).trans (card_union_le _ _)
    have u := regularCount B size degree
    omega
  intro y hy
  by_cases ht : y ∈ triples B C
  · exact Or.inr (r y ht).2
  have low : (pencil B y).card ≠ 4 := by
    intro d
    have me : y ∈ exc B := mem_filter.mpr ⟨mem_univ _, d⟩
    exact (card_pos.mpr ⟨y, me⟩).ne' z
  have high : (pencil B y).card ≠ 6 := by
    intro d
    have me : y ∈ reg B := mem_filter.mpr ⟨mem_univ _, d⟩
    exact (mem_union.mp (sub me)).elim hy ht
  have e := outsideDegreeEq B linear C cl y hy
  have m := missesNone B C hy ht
  have := degree y
  omega

/- A pencil block has six points outside the clique. Their odd outside
   degrees cannot sum to the nine required intersections. -/
include size linear cl four in
private theorem parityContradiction (nine : (exterior B C).card = 9)
    (g : ∀ i ∈ exterior B C, disjointCount B i = 0)
    (odd : ∀ y ∉ C, outsideDegree B C y = 1 ∨ outsideDegree B C y = 3) : False := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < C.card by omega)
  have six : (pencil B x).card = 6 := (mem_filter.mp (cl.reg hx)).2
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (pencil B x).card by omega)
  have xi := (mem_filter.mp hi).2
  have meets : ∀ k ∈ exterior B C, (B i ∩ B k).card = 1 := by
    intro k hk
    have ne : i ≠ k := by
      rintro rfl
      exact exteriorAvoid B C _ hk x hx xi
    have ne0 : (B i ∩ B k).card ≠ 0 := by
      rw [inter_comm]
      intro z
      have p : 0 < disjointCount B k :=
        card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, z⟩⟩
      exact p.ne' (g k hk)
    have := linear i k ne
    omega
  have total := countOutside B C (B i)
  rw [sum_eq_card_nsmul meets, nsmul_eq_mul, Nat.cast_id, mul_one, nine,
    ← sum_erase_add _ _ xi, outsideOfMember B C hx, add_zero] at total
  have even : (∑ y ∈ (B i).erase x, outsideDegree B C y) =
      ∑ y ∈ (B i).erase x, (2 * (outsideDegree B C y / 2) + 1) := by
    refine sum_congr rfl ?_
    intro y hy
    obtain ⟨ne, m⟩ := mem_erase.mp hy
    have n : y ∉ C := by
      intro yc
      exact ne (card_le_one.mp (cliqueBlock B C cl i)
        y (mem_inter.mpr ⟨yc, m⟩) x (mem_inter.mpr ⟨hx, xi⟩))
    have := odd y n
    omega
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id,
    mul_one, card_erase_of_mem xi, size] at even
  omega

include size linear degree in
theorem fourDisjoint (_few : (exc B).card ≤ 2) (C : Finset Pt) (cl : Clique B C)
    (four : C.card = 4)
    (disj : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (wSet B C i) (wSet B C j)) : False := by
  have nine : (exterior B C).card = 9 := by
    have := exteriorCard B C cl
    omega
  have twelve := triplesCard B C four disj (by
    intro x hx
    have := wSetCard B size linear degree C cl x hx
    omega)
  have hits : ∀ i ∈ exterior B C, 4 ≤ (triples B C ∩ B i).card :=
    fun i hi => fourHits B C four disj i
      (fun x hx => exteriorMeets B size linear C cl x hx i hi)
  have r := triplesRegular B linear degree C cl four disj twelve nine hits
  have b := fun i hi => outsideBalance B size linear degree C cl four r i hi (hits i hi)
  have sub := coveredRegular B linear C cl four b
  have odd := oddOutside B size linear degree C cl four twelve r sub
  exact parityContradiction B size linear C cl four nine (fun i hi => (b i hi).2) odd

end Packing43
