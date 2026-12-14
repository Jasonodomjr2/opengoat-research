import FourCommon

/- Jasonodomjr2 with ChatGPT. Two regular pencils with five common
   misses have identical outside neighborhoods. -/
namespace Packing43
open Finset Normal

def M5A : Prop :=
  ∀ (a : Table) (S : Finset Ix), S.card = 21 → Normalized a S →
    (markSet a S).card = 6 → leave a S ≤ 12 → False

def M5B : Prop :=
  ∀ (a : Table) (S : Finset Ix), S.card = 22 → Normalized a S →
    (markSet a S).card = 6 →
    (∀ i ∈ S \ markSet a S, (S.filter fun k => agreements (a i) (a k) = 0).card = 1) → False

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ y, (pencil B y).card ≤ 6)

private theorem notOwn (x : Pt) (hx : x ∈ reg B) : x ∉ neighborhood B x := by
  have t : (pencil B x).card = 6 := (mem_filter.mp hx).2
  simp [neighborhood, missed, t]

include size linear in
private theorem commonErase (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B)
    (m : missed B x y) (five : (neighborhood B x ∩ neighborhood B y).card = 5) :
    (neighborhood B x).erase y = neighborhood B x ∩ neighborhood B y := by
  symm
  have sub : neighborhood B x ∩ neighborhood B y ⊆ (neighborhood B x).erase y :=
    subset_erase.mpr ⟨inter_subset_left, fun mem => notOwn B y hy (mem_inter.mp mem).2⟩
  exact eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem (show y ∈ neighborhood B x from mem_filter.mpr ⟨mem_univ _, m⟩),
      sizeSix B size linear x hx, five])

include size linear in
private theorem commonH (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B)
    (m : missed B x y) (five : (neighborhood B x ∩ neighborhood B y).card = 5) :
    h B x = ∑ z ∈ neighborhood B x ∩ neighborhood B y, deficit B z := by
  have z : deficit B y = 0 := by rw [deficit, (mem_filter.mp hy).2]
  have n : y ∈ neighborhood B x := mem_filter.mpr ⟨mem_univ _, m⟩
  rw [h, ← sum_erase_add _ _ n, z, add_zero, commonErase B size linear x hx y hy m five]

include size linear in
private theorem commonSubset (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B)
    (m : missed B x y) (five : (neighborhood B x ∩ neighborhood B y).card = 5) :
    pencil B y ⊆ kept B x := by
  have t := commonCross B size linear x hx y hy m
  have no : pairMiss B (pencil B y) (pencil B x) = 0 := by omega
  intro i hi
  have ho := pencilOff B m hi
  exact mem_filter.mpr ⟨ho, (jCount B size linear x hx i ho).trans
    (sum_eq_zero_iff.mp no i hi)⟩

private theorem eraseInter (S T : Finset Pt) (y : Pt) (ny : y ∉ T) :
    S.erase y ∩ T = S ∩ T := by
  ext z
  simp only [mem_inter, mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => ny (e ▸ h.2), h.1⟩, h.2⟩⟩

include size linear in
private theorem commonKept (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B)
    (m : missed B x y) (five : (neighborhood B x ∩ neighborhood B y).card = 5) :
    kept B x \ pencil B y ⊆ kept B y := by
  have eq := commonErase B size linear x hx y hy m five
  rw [inter_comm] at five eq
  rw [← commonErase B size linear y hy x hx (missSym B x y m) five] at eq
  intro i hi
  obtain ⟨mem, out⟩ := mem_sdiff.mp hi
  obtain ⟨ho, hz⟩ := mem_filter.mp mem
  have nx : x ∉ B i := fun t => (mem_sdiff.mp ho).2 (mem_filter.mpr ⟨mem_univ _, t⟩)
  have ny : y ∉ B i := fun t => out (mem_filter.mpr ⟨mem_univ _, t⟩)
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, out⟩, ?_⟩
  rw [j, ← eraseInter _ _ x nx, ← eq, eraseInter _ _ y ny]
  exact hz

include size in
private theorem trim16 (S : Finset Ix) (lo : 17 ≤ S.card) (bound : edges2 B S + 14 ≤ 2 * S.card) :
    ∃ T ⊆ S, T.card = 16 ∧ edges2 B T ≤ 16 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases done : S.card = 17
    · obtain ⟨U, sub, n, hb⟩ := edges2_step B size S 16 (by omega) (by omega) (by omega)
      exact ⟨U, sub, by omega, hb⟩
    obtain ⟨U, sub, n, hb⟩ := edges2_step B size S (2 * S.card - 16) (by omega) (by omega) (by omega)
    obtain ⟨V, v, k, b⟩ := ih U (ssubset_iff_of_subset sub |>.mpr (by
      exact exists_mem_notMem_of_card_lt_card (by omega))) (by omega) (by omega)
    exact ⟨V, v.trans sub, k, b⟩

include size linear cap in
private theorem commonBudget (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B)
    (m : missed B x y) (five : (neighborhood B x ∩ neighborhood B y).card = 5)
    (n : 21 ≤ (kept B x).card) :
    ∃ T ⊆ kept B x \ pencil B y, (T.card = 15 ∧ edges2 B T ≤ 12) ∨
      (T.card = 16 ∧ edges2 B T ≤ 16) := by
  let O := kept B x \ pencil B y
  have sub : O ⊆ off B x \ pencil B y := by
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hi).1).1, (mem_sdiff.mp hi).2⟩
  have rows : O.card + 6 = (kept B x).card := by
    rw [← show (pencil B y).card = 6 from (mem_filter.mp hy).2]
    exact card_sdiff_add_card_eq_card (commonSubset B size linear x hx y hy m five)
  have d := keptCard B size linear cap x hx
  have le := edges2Mono B sub
  have budget := exteriorCost B size linear cap x hx y hy m
  have hx' := commonH B size linear x hx y hy m five
  have five' : (neighborhood B y ∩ neighborhood B x).card = 5 := by rw [inter_comm]; exact five
  have hy' := commonH B size linear y hy x hx (missSym B x y m) five'
  rw [inter_comm] at hy'
  have cost : h B x ≤ 5 + defect B := by
    have small : ∀ d : Fin 7, d.val ≤ 1 + d.val.choose 2 := by decide
    rw [hx']
    apply le_trans (show (∑ z ∈ neighborhood B x ∩ neighborhood B y, deficit B z) ≤ ∑ z ∈ neighborhood B x ∩ neighborhood B y,
        (1 + (deficit B z).choose 2) from
      sum_le_sum fun z _ => small ⟨deficit B z, by unfold deficit; omega⟩)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, five]
    exact Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ _)) _
  by_cases low : O.card = 15
  · exact ⟨O, Subset.rfl, .inl ⟨low, by omega⟩⟩
  by_cases mid : O.card = 16
  · exact ⟨O, Subset.rfl, .inr ⟨mid, by omega⟩⟩
  obtain ⟨T, hs, ht, he⟩ := trim16 B size O (by omega) (by omega)
  exact ⟨_, hs, .inr ⟨ht, he⟩⟩

private theorem noCross (y : Pt) (T : Finset Ix) (meet : ∀ i ∈ T, ∀ k ∈ pencil B y,
    (B i ∩ B k).card ≠ 0) (i : Ix) (hi : i ∈ T) :
    ((T ∪ pencil B y).filter fun k => (B i ∩ B k).card = 0) =
    (T.filter fun k => (B i ∩ B k).card = 0) := by
  ext k
  rw [mem_filter, mem_filter, mem_union]
  exact ⟨fun h => ⟨h.1.resolve_right (fun m => meet i hi k m h.2), h.2⟩,
    fun h => ⟨Or.inl h.1, h.2⟩⟩

include size in
private theorem reduce16 (T : Finset Ix) (rows : T.card = 16) (cost : edges2 B T ≤ 16) :
    (∃ U ⊆ T, U.card = 15 ∧ edges2 B U ≤ 12) ∨
    ∀ i ∈ T, (T.filter fun k => (B i ∩ B k).card = 0).card = 1 := by
  let d := fun i => (T.filter fun k => (B i ∩ B k).card = 0).card
  obtain ⟨i, hi, best⟩ := exists_max_image T d (card_pos.mp (by omega))
  have drop : edges2 B (T.erase i) + 2 * d i = edges2 B T := eraseEdges B size T i hi
  have parity := Normal.leaveEven B size T
  by_cases small : edges2 B (T.erase i) ≤ 12
  · exact .inl ⟨T.erase i, erase_subset _ _, by rw [card_erase_of_mem hi, rows], small⟩
  have all : ∀ i ∈ T, d i ≤ 1 := by
    intro k hk
    have := best k hk
    omega
  have pos : d i ≠ 0 := by
    intro bad
    have t : edges2 B T = 0 := sum_eq_zero fun k hk => Nat.eq_zero_of_le_zero ((best k hk).trans bad.le)
    omega
  right
  apply (sum_eq_sum_iff_of_le all).mp
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, rows]
  change edges2 B T = 16
  omega

include size linear cap in
theorem noFiveCommon (a : M5A) (b : M5B) (x : Pt) (hx : x ∈ reg B)
    (n : 21 ≤ (kept B x).card) (y : Pt) (hy : y ∈ reg B) (m : missed B x y) :
    (neighborhood B x ∩ neighborhood B y).card ≤ 4 := by
  have t := commonCross B size linear x hx y hy m
  by_contra bad
  have five : (neighborhood B x ∩ neighborhood B y).card = 5 := by omega
  have p := commonSubset B size linear x hx y hy m five
  have q := commonKept B size linear x hx y hy m five
  have py : (pencil B y).card = 6 := (mem_filter.mp hy).2
  obtain ⟨U, sub, bounds⟩ := commonBudget B size linear cap x hx y hy m five n
  have pick : ∃ T ⊆ kept B x \ pencil B y,
      (T.card = 15 ∧ edges2 B T ≤ 12) ∨
      (T.card = 16 ∧ ∀ i ∈ T, (T.filter fun k => (B i ∩ B k).card = 0).card = 1) := by
    rcases bounds with low | ⟨rows, cost⟩
    · exact ⟨_, sub, .inl low⟩
    rcases reduce16 B size U rows cost with ⟨T, st, n, e⟩ | matching
    · exact ⟨_, st.trans sub, .inl ⟨n, e⟩⟩
    · exact ⟨_, sub, .inr ⟨rows, matching⟩⟩
  obtain ⟨T, ts, split⟩ := pick
  have meet : ∀ i ∈ T, ∀ k ∈ pencil B y, (B i ∩ B k).card ≠ 0 := by
    intro i hi k hk
    rw [keptHits B size linear y hy i (q (ts hi)) k hk]
    decide
  let S := T ∪ pencil B y
  have st : S ⊆ kept B x := union_subset (ts.trans sdiff_subset) p
  have dis : Disjoint T (pencil B y) :=
    disjoint_left.mpr fun i hi m => (mem_sdiff.mp (ts hi)).2 m
  have rows : S.card = T.card + 6 := by rw [show S = T ∪ pencil B y from rfl,
    card_union_of_disjoint dis, py]
  have clsEq : cls B S y = pencil B y := by
    ext i
    simp [cls, S, pencil]
    exact Or.inr
  obtain ⟨outside, col, width, cover⟩ := arrayAtSubset B S x (arrayAtKept B size linear x hx) st
  obtain ⟨A, lab, enc⟩ := canEncode B linear S x y col outside width cover (.inl (by rw [clsEq, py]))
  have marks : markSet A S = pencil B y := enc.marks.trans clsEq
  have six : (markSet A S).card = 6 := by rw [marks, py]
  have extEq : S \ pencil B y = T := by
    ext i
    constructor
    · intro hi
      obtain ⟨l, r⟩ := mem_sdiff.mp hi
      exact (mem_union.mp l).resolve_right r
    · intro hi
      exact mem_sdiff.mpr ⟨mem_union_left _ hi, disjoint_left.mp dis hi⟩
  have row : ∀ i ∈ T, (S.filter fun k => agreements (A i) (A k) = 0) =
      T.filter fun k => (B i ∩ B k).card = 0 := by
    intro i hi
    rw [← noCross B y T meet i hi]
    apply filter_congr
    intro k hk
    rw [enc.overlap i (mem_union_left _ hi) k hk]
  rcases split with ⟨k, e⟩ | ⟨k, matchings⟩
  · apply a A S (by omega) enc.norm six
    have cost := splitCost B S (pencil B y) subset_union_right (pairMissPencil B y)
    have zero : pairMiss B (pencil B y) S = 0 := by
      rw [pairMissSym]
      refine sum_eq_zero ?_
      intro i hi
      refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
      intro j hj
      obtain ⟨hj, bad⟩ := mem_filter.mp hj
      rcases mem_union.mp hi with hT | hy
      · exact meet i hT j hj bad
      · exact card_ne_zero.mpr ⟨y, mem_inter.mpr
          ⟨(mem_filter.mp hy).2, (mem_filter.mp hj).2⟩⟩ bad
    rw [zero, extEq] at cost
    rw [enc.cost]
    omega
  · apply b A S (by omega) enc.norm six
    rw [marks, extEq]
    intro i hi
    rw [row i hi, matchings i hi]

include size linear cap in
theorem noFullClass (a : M5A) (b : M5B) (x : Pt) (hx : x ∈ reg B)
    (n : 21 ≤ (kept B x).card) (y : Pt) : (cls B (kept B x) y).card ≤ 5 := by
  have sub : cls B (kept B x) y ⊆ pencil B y := filter_subset_filter _ (subset_univ _)
  by_contra bad
  have eq := eq_of_subset_of_card_le sub (by have := cap y; omega)
  rw [eq] at bad
  have hy : y ∈ reg B := mem_filter.mpr ⟨mem_univ _, by have := cap y; omega⟩
  have inc : pencil B y ⊆ kept B x := by rw [← eq]; exact filter_subset _ _
  have m : missed B x y := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro i hi
    exact (mem_sdiff.mp (mem_filter.mp (inc (mem_inter.mp hi).2)).1).2 (mem_inter.mp hi).1
  have zero : pairMiss B (pencil B y) (pencil B x) = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨ho, hz⟩ := mem_filter.mp (inc hi)
    exact (jCount B size linear x hx i ho).symm.trans hz
  have t := commonCross B size linear x hx y hy m
  have u := noFiveCommon B size linear cap a b x hx n y hy m
  omega

end Packing43
