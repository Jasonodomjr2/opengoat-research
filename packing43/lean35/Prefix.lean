import Extend
import Seeds

/- Jasonodomjr2 with ChatGPT. Grouping permutation tails, reordering their
   coordinates and accounting for the outside leave budget. -/
namespace Packing43.Normal
open Finset

def permGroup (a : Table) (S : Finset Ix) (z : Fin 6) :=
  (permutations a S).filter fun i => a i 0 = z

/-- A largest first-symbol group contains a pair or triple of permutations.
    One may be chosen to be the identity on the tail positions. -/
structure FirstGroup (a : Table) (S : Finset Ix) (z : Fin 6) : Prop where
  nz : z ≠ 0
  largest : ∀ u : Fin 6, u ≠ 0 → (permGroup a S u).card ≤ (permGroup a S z).card
  start : ∃ i ∈ permGroup a S z, ∀ c, tail (a i) c = c
  sizes : (3 ≤ (permGroup a S z).card) ∨
    ((permutations a S).card = 10 ∧ ∀ u : Fin 6, u ≠ 0 → (permGroup a S u).card = 2)

variable (a : Table) (S : Finset Ix)

private theorem permGroupCount :
    (permutations a S).card = ∑ z ∈ univ.erase (0 : Fin 6), (permGroup a S z).card := by
  apply card_eq_sum_card_fiberwise (f := fun i => a i 0)
  intro i hi
  obtain ⟨m, n⟩ := mem_sdiff.mp (mem_filter.mp hi).1
  exact mem_erase.mpr ⟨fun e => n (mem_filter.mpr ⟨m, e⟩), mem_univ _⟩

private theorem chooseGroup (ten : 10 ≤ (permutations a S).card) :
    ∃ z : Fin 6, z ≠ 0 ∧
      (∀ u : Fin 6, u ≠ 0 → (permGroup a S u).card ≤ (permGroup a S z).card) ∧
      ((3 ≤ (permGroup a S z).card) ∨
       ((permutations a S).card = 10 ∧ ∀ u : Fin 6, u ≠ 0 → (permGroup a S u).card = 2)) := by
  let P := univ.erase (0 : Fin 6)
  have p : P.card = 5 := by unfold P; rw [card_erase_of_mem (mem_univ _), card_fin]
  obtain ⟨z, hz, best⟩ := exists_max_image P (fun u => (permGroup a S u).card)
    (card_pos.mp (by omega))
  refine ⟨z, (mem_erase.mp hz).1, fun u hu => best u (mem_erase.mpr ⟨hu, mem_univ _⟩), ?_⟩
  by_cases large : 3 ≤ (permGroup a S z).card
  · exact Or.inl large
  have bound : ∀ u ∈ P, (permGroup a S u).card ≤ 2 := by
    intro u hu
    have := best u hu
    omega
  have h := sum_le_sum bound
  change (∑ u ∈ P, (permGroup a S u).card) ≤ ∑ _u ∈ P, (2 : ℕ) at h
  have total : (∑ u ∈ P, (permGroup a S u).card) = (permutations a S).card :=
    (permGroupCount a S).symm
  have cap : (∑ _u ∈ P, (2 : ℕ)) = 10 := by simp [p]
  have full := (sum_eq_sum_iff_of_le bound).mp (by omega)
  exact Or.inr ⟨by omega, fun u hu => full u (mem_erase.mpr ⟨hu, mem_univ _⟩)⟩

def coordinate (e : Equiv.Perm (Fin 6)) : Equiv.Perm (Fin 7) where
  toFun := Fin.cases 0 (fun c => (e c).succ)
  invFun := Fin.cases 0 (fun c => (e.symm c).succ)
  left_inv := by
    intro c
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩ <;> simp
  right_inv := by
    intro c
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩ <;> simp

def reordered (e : Equiv.Perm (Fin 6)) (a : Table) : Table :=
  fun i c => a i ((coordinate e).symm c)

variable (e : Equiv.Perm (Fin 6))

private theorem reorderedTail (i : Ix) :
    tail (reordered e a i) = tail (a i) ∘ e.symm := rfl

private theorem reorderedMarks : markSet (reordered e a) S = markSet a S := rfl

private theorem reorderedPermutations : permutations (reordered e a) S = permutations a S := by
  unfold permutations
  rw [reorderedMarks]
  refine filter_congr ?_
  intro i _
  rw [reorderedTail]
  exact ⟨fun h => h.of_comp_right e.symm.surjective, fun h => h.comp e.symm.injective⟩

private theorem reorderedGroup (z : Fin 6) :
    permGroup (reordered e a) S z = permGroup a S z := by
  unfold permGroup
  rw [reorderedPermutations]
  rfl

private theorem reorderedOverlap (i k : Ix) :
    agreements (reordered e a i) (reordered e a k) = agreements (a i) (a k) := by
  unfold agreements; rw [card_filter, card_filter]
  exact (coordinate e).symm.sum_comp (fun c => if a i c = a k c then 1 else (0 : ℕ))

private theorem reorderedLeave :
    leave (reordered e a) S = leave a S := by simp only [leave, reorderedOverlap]

theorem Normalized.reordered_ok (h : Normalized a S) : Normalized (reordered e a) S := by
  refine ⟨?_, h.count, ?_, ?_, ?_, ?_⟩
  · intro i hi k hk ne
    rw [reorderedOverlap]
    exact h.sparse i hi k hk ne
  · intro i hi c
    exact (h.constant i hi (e.symm c)).trans (h.constant i hi (e.symm 0)).symm
  · intro z hz
    obtain ⟨i, hi, m⟩ := h.labels z hz
    exact ⟨i, hi, (h.constant i hi (e.symm 0)).trans m⟩
  · intro i hi c d eq
    rcases h.distinct i hi (e.symm c) (e.symm d) eq with same | z
    · exact Or.inl (e.symm.injective same)
    · exact Or.inr z
  · rw [reorderedPermutations, reorderedMarks]
    exact h.full

theorem startGroup (ten : 10 ≤ (permutations a S).card) :
    ∃ e z, FirstGroup (reordered e a) S z := by
  obtain ⟨z, nz, largest, sizes⟩ := chooseGroup a S ten
  have pos : 0 < (permGroup a S z).card := by
    rcases sizes with l | ⟨_, pairs⟩
    · omega
    · rw [pairs z nz]; decide
  obtain ⟨i, hi⟩ := card_pos.mp pos
  have inj : Function.Injective (tail (a i)) := (mem_filter.mp (mem_filter.mp hi).1).2
  let q := Equiv.ofBijective _ ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨q, z, nz, ?_, ?_, ?_⟩
  · simpa only [reorderedGroup] using largest
  · rw [reorderedGroup]
    exact ⟨i, hi, q.apply_symm_apply⟩
  · simpa only [reorderedGroup, reorderedPermutations] using sizes

def moveCell (e : Equiv.Perm (Fin 6)) : Equiv.Perm Cell :=
  Equiv.prodCongr (coordinate e) (Equiv.refl _)

private theorem graphMove (i : Ix) :
    (graph (a i)).image (moveCell e) = graph (reordered e a i) := by
  ext u
  constructor
  · intro h
    obtain ⟨⟨c, z⟩, m, rfl⟩ := mem_image.mp h
    change (coordinate e c, z) ∈ graph _
    rw [mem_graph_iff, reordered, Equiv.symm_apply_apply]
    exact mem_graph_iff.mp m
  · intro h
    obtain ⟨c, _, rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨((coordinate e).symm c, reordered e a i c), mem_graph_iff.mpr rfl, ?_⟩
    change (coordinate e ((coordinate e).symm c), _) = _
    rw [Equiv.apply_symm_apply]
    rfl

theorem Lift.reordered_ok {T : Finset Ix} {spare : Fin 7} {D : Ix → Finset Cell}
    (h : Lift a S T spare D) :
    Lift (reordered e a) S T (coordinate e spare) (fun i => (D i).image (moveCell e)) := by
  refine ⟨h.sub, h.total, h.extra, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [h.givenRows i hi, graphMove]
  · intro i hi
    rw [card_image_of_injective _ (moveCell e).injective, h.sizes i hi]
  · intro i hi k hk ne
    rw [← image_inter _ _ (moveCell e).injective, card_image_of_injective _ (moveCell e).injective]
    exact h.linear i hi k hk ne
  · intro i hi c ne
    have neq : (coordinate e).symm c ≠ spare := fun r =>
      ne ((coordinate e).apply_symm_apply c |>.symm.trans (congrArg (coordinate e) r))
    rw [filter_image, card_image_of_injective _ (moveCell e).injective]
    change ((D i).filter fun u => coordinate e u.1 = c).card ≤ 1
    simp only [← (coordinate e).eq_symm_apply]
    exact h.columns i hi _ neq
  · rintro ⟨c, z⟩
    have eq : (T.filter fun i => (c, z) ∈ (D i).image (moveCell e)) =
        T.filter fun i => ((coordinate e).symm c, z) ∈ D i := by
      apply filter_congr
      intro i _
      constructor
      · intro m
        obtain ⟨v, hv, eq⟩ := mem_image.mp m
        have t : v = ((coordinate e).symm c, z) := ((moveCell e).eq_symm_apply).mpr eq
        exact t ▸ hv
      · intro m
        exact mem_image.mpr ⟨_, m, Prod.ext ((coordinate e).apply_symm_apply c) rfl⟩
    rw [eq]
    change _ + (if c = coordinate e spare then _ else _) ≤ _
    simp only [← (coordinate e).symm_apply_eq]
    exact h.degrees ((coordinate e).symm c, z)

open Packing43.Seeds

/-- Each outside row misses exactly its excess number of zeroes on the marks. -/
theorem markCost (h : Normalized a S) (i : Ix) (hi : i ∈ S \ markSet a S) :
    rowMiss a (markSet a S) i = excess (tail (a i)) := by
  rcases h.count with six | five
  · have p : i ∈ permutations a S := by rw [h.full six]; exact hi
    have inj := (mem_filter.mp p).2
    have hits := (h.complete_iff S a i hi).mp inj
    have no : rowMiss a (markSet a S) i = 0 := by
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun k hk => hits k hk)
    have z : zeroes (tail (a i)) ≤ 1 :=
      card_le_one.mpr fun c hc d hd => inj ((mem_filter.mp hc).2.trans (mem_filter.mp hd).2.symm)
    unfold excess
    omega
  · refine le_antisymm ?_ (excessBound h five i hi)
    let W := (markSet a S).filter fun k => ¬ agreements (a i) (a k) = 0
    let J := univ.filter fun c => ¬ tail (a i) c = 0
    have sub : J.image (tail (a i)) ⊆ W.image (fun k => tail (a k) 0) := by
      intro z hz
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
      obtain ⟨k, hk, e⟩ := h.labels (tail (a i) c) (Or.inl (mem_filter.mp hc).2)
      have ok : agreements (a i) (a k) ≠ 0 :=
        agreements_pos_iff.mpr ⟨c.succ, ((h.constant k hk c).trans e).symm⟩
      exact mem_image.mpr ⟨k, mem_filter.mpr ⟨hk, ok⟩, e⟩
    have inj : Set.InjOn (tail (a i)) ↑J := by
      intro c hc d hd eq
      exact (h.distinct i hi c d eq).resolve_right (fun t => (mem_filter.mp hc).2 t.1)
    have le := (card_le_card sub).trans card_image_le
    rw [card_image_of_injOn inj] at le
    have w : rowMiss a (markSet a S) i + W.card = 5 :=
      (card_filter_add_card_filter_not _).trans five
    have j : zeroes (tail (a i)) + J.card = 6 :=
      (card_filter_add_card_filter_not _).trans (card_fin 6)
    unfold excess
    omega

private theorem leaveSplit (G H : Finset Ix) (sub : G ⊆ H) (T : Finset Ix) :
    (∑ i ∈ T, rowMiss a H i) =
      (∑ i ∈ T, rowMiss a (H \ G) i) + (∑ i ∈ T, rowMiss a G i) := by
  rw [rowTranspose, rowTranspose a T (H \ G), rowTranspose a T G]
  exact (sum_sdiff sub).symm

/-- The outside-pair budget pays twice for each excess zero, since leave
    counts both orientations. -/
theorem outsideCost (h : Normalized a S) :
    leave a S = leave a (S \ markSet a S) +
       2 * ∑ i ∈ S \ markSet a S, excess (tail (a i)) := by
  let M := markSet a S
  let O := S \ M
  have sub : M ⊆ S := filter_subset _ _
  have no : (∑ i ∈ M, rowMiss a M i) = 0 := by
    refine sum_eq_zero ?_
    intro i hi
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun k hk =>
      agreements_pos_iff.mpr ⟨0, (mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm⟩)
  have cost : (∑ i ∈ O, rowMiss a M i) = ∑ i ∈ O, excess (tail (a i)) :=
    sum_congr rfl (markCost a S h)
  have p := leaveSplit a M S sub S
  rw [rowTranspose a S (S \ M), rowTranspose a S M,
    leaveSplit a M S sub (S \ M), leaveSplit a M S sub M,
    rowTranspose a M (S \ M), no] at p
  change (∑ i ∈ S, rowMiss a S i) =
      (∑ i ∈ O, rowMiss a O i) + 2 * ∑ i ∈ O, excess (tail (a i))
  rw [← cost]
  unfold O
  omega

/-- A nonpermutation misses at least one mark. -/
private theorem permBudget (h : Normalized a S) :
    leave a (permutations a S) + 2 * ((S \ markSet a S).card - (permutations a S).card)
    ≤ leave a S := by
  let O := S \ markSet a S
  let P := permutations a S
  have sub : P ⊆ O := filter_subset _ _
  have t : leave a P ≤ leave a O := by
    unfold leave
    refine le_trans ?_ (sum_le_sum_of_subset sub)
    exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ sub)
  have cost : (∑ _i ∈ O \ P, (1 : ℕ)) ≤ ∑ i ∈ O \ P, excess (tail (a i)) := by
    refine sum_le_sum ?_
    intro i hi
    obtain ⟨m, n⟩ := mem_sdiff.mp hi
    have bad : ¬ Function.Injective (tail (a i)) := fun r => n (mem_filter.mpr ⟨m, r⟩)
    have val : valid true (tail (a i)) := by
      intro c d eq
      exact (h.distinct i m c d eq).imp_right (fun e => ⟨e.1, rfl⟩)
    have := zeroesTwo val bad
    unfold excess
    omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_sdiff_of_subset sub] at cost
  have full := cost.trans (sum_le_sum_of_subset (sdiff_subset (s := O) (t := P)))
  rw [outsideCost a S h]
  change leave a P + 2 * (O.card - P.card) ≤ leave a O + 2 * ∑ i ∈ O, excess (tail (a i))
  omega

def groupCost (a : Table) (S : Finset Ix) (z : Fin 6) :=
  ∑ i ∈ permGroup a S z, rowMiss a (permutations a S) i

private theorem groupCostSum :
    (∑ z ∈ univ.erase (0 : Fin 6), groupCost a S z) = leave a (permutations a S) := by
  apply sum_fiberwise_of_maps_to (g := fun i => a i 0)
  intro i hi
  obtain ⟨m, n⟩ := mem_sdiff.mp (mem_filter.mp hi).1
  exact mem_erase.mpr ⟨fun e => n (mem_filter.mpr ⟨m, e⟩), mem_univ _⟩

private theorem reorderedCost (z : Fin 6) : groupCost (reordered e a) S z = groupCost a S z := by
  simp only [groupCost, reorderedGroup, rowMiss, reorderedPermutations, reorderedOverlap]

/-- In the five-pair branch choose a group with the fewest misses against
    the permutation rows. Its incidence cost is at most two. -/
def PairChoice (a : Table) (S : Finset Ix) (z : Fin 6) : Prop :=
  (permGroup a S z).card = 2 →
    (groupCost a S z ≤ 2 ∧ ∀ u : Fin 6, u ≠ 0 → groupCost a S z ≤ groupCost a S u)

private theorem choosePair (h : Normalized a S) (size : S.card = 21)
    (budget : leave a S ≤ 24) (ten : (permutations a S).card = 10) :
    ∃ z : Fin 6, z ≠ 0 ∧ PairChoice a S z := by
  let P := univ.erase (0 : Fin 6)
  have p : P.card = 5 := by unfold P; rw [card_erase_of_mem (mem_univ _), card_fin]
  obtain ⟨z, hz, best⟩ := exists_min_image P (groupCost a S) (card_pos.mp (by omega))
  refine ⟨z, (mem_erase.mp hz).1, fun _ =>
    ⟨?_, fun u hu => best u (mem_erase.mpr ⟨hu, mem_univ _⟩)⟩⟩
  have l := sum_le_sum best
  have eq := groupCostSum a S
  change (∑ z ∈ P, groupCost a S z) = _ at eq
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, p, eq] at l
  have outside : (S \ markSet a S).card = 21 - (markSet a S).card := by
    rw [card_sdiff_of_subset (show markSet a S ⊆ S from filter_subset _ _), size]
  have five : (markSet a S).card = 5 := by
    rcases h.count with six | five
    · rw [h.full six] at ten; omega
    · exact five
  have := permBudget a S h
  omega

private theorem firstAt (z : Fin 6) (nz : z ≠ 0)
    (best : ∀ u : Fin 6, u ≠ 0 → (permGroup a S u).card ≤ (permGroup a S z).card)
    (pairs : (permutations a S).card = 10 ∧ ∀ u : Fin 6, u ≠ 0 → (permGroup a S u).card = 2)
    (choose : PairChoice a S z) :
    ∃ e, FirstGroup (reordered e a) S z ∧ PairChoice (reordered e a) S z := by
  have pos : 0 < (permGroup a S z).card := by rw [pairs.2 z nz]; decide
  obtain ⟨i, hi⟩ := card_pos.mp pos
  have inj : Function.Injective (tail (a i)) := (mem_filter.mp (mem_filter.mp hi).1).2
  let q := Equiv.ofBijective _ ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨q, ⟨nz, ?_, ?_, Or.inr ?_⟩, ?_⟩
  · simpa only [reorderedGroup] using best
  · rw [reorderedGroup]
    exact ⟨i, hi, q.apply_symm_apply⟩
  · simpa only [reorderedGroup, reorderedPermutations] using pairs
  · simpa only [PairChoice, reorderedGroup, reorderedCost] using choose

theorem firstGroup21 (h : Normalized a S) (size : S.card = 21)
    (budget : leave a S ≤ 24) (ten : 10 ≤ (permutations a S).card) :
    ∃ e z, FirstGroup (reordered e a) S z ∧ PairChoice (reordered e a) S z := by
  obtain ⟨q, z, start⟩ := startGroup a S ten
  rcases start.sizes with three | pairs
  · exact ⟨q, z, start, fun eq => by omega⟩
  simp only [reorderedPermutations, reorderedGroup] at pairs
  obtain ⟨u, nz, choose⟩ := choosePair a S h size budget pairs.1
  have best : ∀ v : Fin 6, v ≠ 0 → (permGroup a S v).card ≤ (permGroup a S u).card := by
    intro v nv
    rw [pairs.2 u nz, pairs.2 v nv]
  obtain ⟨q', s, c⟩ := firstAt a S u nz best pairs choose
  exact ⟨q', u, s, c⟩

/-- A 23-row search may insist on an initial triple containing the identity.
    Count misses between unmarked rows in both orders. -/
def PrefixA : Prop :=
  ∀ (a : Table) (S : Finset Ix) (z : Fin 6), S.card = 23 → Normalized a S →
    11 ≤ (permutations a S).card → FirstGroup a S z → 3 ≤ (permGroup a S z).card →
    leave a (S \ markSet a S) +
      2 * (∑ i ∈ S \ markSet a S, excess (tail (a i))) ≤ 22 → False

/-- A 21-row extension search may use the same initial triple or, in the
    all-pairs case, a minimum-cost initial pair containing the identity. -/
def PrefixB : Prop :=
  ∀ (a : Table) (S : Finset Ix) (z : Fin 6), S.card = 21 → Normalized a S →
    10 ≤ (permutations a S).card → FirstGroup a S z → PairChoice a S z →
    leave a (S \ markSet a S) +
      2 * (∑ i ∈ S \ markSet a S, excess (tail (a i))) ≤ 24 →
    ∀ (T : Finset Ix) (spare : Fin 7) (D : Ix → Finset Cell), Lift a S T spare D → False

theorem fromPrefixA (test : PrefixA) : SearchA := by
  intro a S size h p budget
  obtain ⟨e, z, start⟩ := startGroup a S (by omega)
  have norm := h.reordered_ok a S e
  have p' : 11 ≤ (permutations (reordered e a) S).card := by rwa [reorderedPermutations]
  refine test _ _ z size norm p' start ?_ ?_
  · rcases start.sizes with three | pairs
    · exact three
    · omega
  · rwa [← outsideCost _ _ norm, reorderedLeave]

theorem fromPrefixB (test : PrefixB) : SearchB := by
  intro a S size h p budget T spare D lift
  obtain ⟨e, z, start, pick⟩ := firstGroup21 a S h size budget p
  have norm := h.reordered_ok a S e
  refine test _ _ z size norm ?_ start pick ?_ T _ _ (lift.reordered_ok a S e)
  · rwa [reorderedPermutations]
  · rwa [← outsideCost _ _ norm, reorderedLeave]

end Packing43.Normal
