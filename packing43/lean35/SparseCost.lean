import SparseCases

/- Jasonodomjr2 with ChatGPT.
   The exact arithmetic behind the candidate discounts and lower bounds
   for the search on ordinary rows. -/
namespace Packing43.Sparse
open Finset Seeds

variable {U P E C Z : Finset Tail} {g : Tail → Fin 6}

theorem symmetricScore (g : Tail → Fin 6) (w v : Tail) :
    score g w v = score g v w := by
  have eq : univ.filter (fun j => w j = v j) = univ.filter (fun j => v j = w j) := by
    ext j
    simp [eq_comm]
  unfold score overlap
  simp only [eq, eq_comm (a := g w)]

theorem crossSwap (U P : Finset Tail) (g : Tail → Fin 6) :
    (∑ v ∈ U, misses P g v) = ∑ v ∈ P, misses U g v := by
  simp only [misses, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [symmetricScore g w v]

theorem joinMisses (dis : Disjoint U P) (g : Tail → Fin 6) (w : Tail) :
    misses (U ∪ P) g w = misses U g w + misses P g w := by
  unfold misses
  rw [filter_union, card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]

/-- A pair crossing the boundary is charged once to each endpoint. -/
theorem joinPrice (dis : Disjoint U P) (g : Tail → Fin 6) :
    price (U ∪ P) g = price U g + 2 * (∑ w ∈ P, misses U g w) + price P g := by
  unfold price
  simp_rw [joinMisses dis]
  rw [sum_union dis, sum_add_distrib, sum_add_distrib, crossSwap U P g]
  omega

/-- The recursion's full cost before discounting a label class. -/
def tailMiss (U : Finset Tail) (w : Tail) :=
  (U.filter fun v => overlap w v = 0).card
def labelSet (U : Finset Tail) (g : Tail → Fin 6) (w : Tail) :=
  U.filter fun v => g w = g v

theorem discountExact {w : Tail} (lab : Labeled (insert w U) g) (fresh : w ∉ U) :
    misses U g w + (labelSet U g w).card = tailMiss U w := by
  unfold misses labelSet tailMiss
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro v hv
  have ne : w ≠ v := fun e => fresh (e ▸ hv)
  have t := lab.sparse w (mem_insert_self _ _) v (mem_insert_of_mem hv) ne
  unfold score at *
  by_cases same : g w = g v
  · rw [ite_eq_left same] at t ⊢
    simp [show overlap w v = 0 by omega]
  · simp [same]


theorem extendPrice {w : Tail} (fresh : w ∉ U) (lab : Labeled (insert w U) g) :
    price (insert w U) g = price U g + 2 * (tailMiss U w - (labelSet U g w).card) := by
  have dis : Disjoint U {w} := by simp [fresh]
  have plus := joinPrice dis g
  have self : overlap w w = 6 := by simp [overlap]
  have free : price {w} g = 0 := by simp [price, misses, score, self]
  rw [union_singleton, sum_singleton, free] at plus
  have := discountExact lab fresh
  omega

/- For a pool C of candidates with individual price estimates f and
a requirement to choose |P| of them, charge t to each chosen candidate
and rebate the shortfall of every candidate in the whole pool.
Choosing t at the last occupied price bin gives the usual lower bound. -/
theorem cheapestBound (t : ℕ) (f : Tail → ℕ) (sub : P ⊆ C) :
    P.card * t ≤ (∑ w ∈ P, f w) + ∑ w ∈ C, (t - f w) := by
  have t0 : (∑ _w ∈ P, t) ≤ ∑ w ∈ P, (f w + (t - f w)) :=
    sum_le_sum fun _ _ => by omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib] at t0
  exact t0.trans (Nat.add_le_add_left (sum_le_sum_of_subset sub) _)

/- All extras of zero cost against U are assumed to be among Z.
The set may overcount them and can include unusable tails. -/
theorem nonfreeBound (cover : ∀ w ∈ E, misses U g w = 0 → w ∈ Z) :
    E.card ≤ Z.card + ∑ w ∈ E, misses U g w := by
  have t : (∑ _w ∈ E, (1 : ℕ)) ≤
      ∑ w ∈ E, ((if w ∈ Z then 1 else 0) + misses U g w) := by
    refine sum_le_sum ?_
    intro w hw
    have := cover w hw
    by_cases hz : w ∈ Z
    · simp [hz]
    · have pos : 0 < misses U g w := Nat.pos_of_ne_zero (fun eq => hz (this eq))
      simpa [hz] using (show 1 ≤ misses U g w from pos)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, sum_add_distrib,
    sum_ite_mem _ _ (fun _ => 1), sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at t
  exact t.trans (Nat.add_le_add_right (card_le_card inter_subset_right) _)


theorem costLower {w : Tail} {D : Finset Tail} (lab : Labeled (insert w U) g)
    (fresh : w ∉ U) (sub : labelSet U g w ⊆ D) :
    tailMiss U w - D.card ≤ misses U g w := by
  have := discountExact lab fresh
  have := card_le_card sub
  omega

/-- Any successful completion of U by fresh permutations P from C
and extras E passes this necessary test. The parameter b measures the
remaining number of unordered misses. -/
theorem viability {b : ℕ} (t : ℕ) (f : Tail → ℕ)
    (dis : Disjoint U (P ∪ E)) (disPE : Disjoint P E)
    (sub : P ⊆ C)
    (lower : ∀ w ∈ P, f w ≤ misses U g w)
    (cover : ∀ w ∈ E, misses U g w = 0 → w ∈ Z)
    (budget : price (U ∪ (P ∪ E)) g ≤ price U g + 2 * b) :
    P.card * t + E.card ≤ b + (∑ w ∈ C, (t - f w)) + Z.card := by
  rw [joinPrice dis, sum_union disPE] at budget
  have q := cheapestBound t f sub
  have sc := sum_le_sum lower
  have e := nonfreeBound cover
  omega


/- Keep three pools of extra tails that may still be free to add.
The first-symbol classes are indexed by 1 through 5 in Lean. -/
structure Covers (U E : Finset Tail) (g : Tail → Fin 6) (k : ℕ) (A B D : Finset Tail) : Prop where
  earlier : ∀ w ∈ E, misses U g w = 0 → (g w).val < k → w ∈ A
  current : ∀ w ∈ E, misses U g w = 0 → (g w).val = k → w ∈ B
  later : ∀ w ∈ E, misses U g w = 0 → k < (g w).val → w ∈ D

variable {A B D : Finset Tail} {k : ℕ}

theorem Covers.union (cov : Covers U E g k A B D) :
    ∀ w ∈ E, misses U g w = 0 → w ∈ A ∪ B ∪ D := by
  intro w hw z
  rcases lt_trichotomy (g w).val k with l|e|h
  · exact mem_union.mpr (.inl (mem_union.mpr (.inl (cov.earlier w hw z l))))
  · exact mem_union.mpr (.inl (mem_union.mpr (.inr (cov.current w hw z e))))
  · exact mem_union.mpr (.inr (cov.later w hw z h))

theorem Covers.next (cov : Covers U E g k A B D) :
    Covers U E g (k+1) (A ∪ B) D D := by
  constructor
  · intro w hw z lt
    rcases Nat.lt_succ_iff.mp lt |>.lt_or_eq with h | h
    · exact mem_union.mpr (.inl (cov.earlier w hw z h))
    · exact mem_union.mpr (.inr (cov.current w hw z h))
  · intro w hw z eq
    exact cov.later w hw z (by omega)
  · intro w hw z lt
    exact cov.later w hw z (by omega)

/-- A free extra agrees with each previous row at exactly one position,
which is the first position if and only if the labels are equal. -/
theorem overlapOfFree (dis : Disjoint U E) (lab : Labeled (U ∪ E) g)
    {w : Tail} (hw : w ∈ E) (z : misses U g w = 0) {v : Tail} (hv : v ∈ U) :
    overlap w v = if g w = g v then 0 else 1 := by
  have t := lab.sparse w (mem_union.mpr (.inr hw)) v (mem_union.mpr (.inl hv))
    (fun eq => disjoint_left.mp dis hv (eq ▸ hw))
  have nn : score g w v ≠ 0 := by
    intro e
    have pos : 0 < misses U g w := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩⟩
    omega
  unfold score at t nn
  split <;> rename_i hh <;> simp only [hh, ↓reduceIte] at t nn <;> omega


theorem initialCovers (dis : Disjoint U E) (lab : Labeled (U ∪ E) g)
    (seed : ∀ v ∈ U, (g v).val = 1) (big : E ⊆ C) :
    Covers U E g 1 ∅
      (C.filter fun w => ∀ v ∈ U, overlap w v = 0)
      (C.filter fun w => ∀ v ∈ U, overlap w v = 1) := by
  constructor
  · intro w hw _ lt
    exact False.elim ((lab.labels w (mem_union.mpr (.inr hw))) (Fin.ext (by simp; omega)))
  · intro w hw z eq
    refine mem_filter.mpr ⟨big hw,fun v hv => ?_⟩
    rw [overlapOfFree dis lab hw z hv,ite_eq_left (Fin.ext (eq.trans (seed v hv).symm))]
  · intro w hw z gt
    refine mem_filter.mpr ⟨big hw,fun v hv => ?_⟩
    have h := seed v hv
    rw [overlapOfFree dis lab hw z hv,ite_eq_right (show g w ≠ g v by omega)]

theorem Covers.add (cov : Covers U E g k A B D)
    {v : Tail} (cls : (g v).val = k) (dis : Disjoint (insert v U) E)
    (lab : Labeled (insert v U ∪ E) g) :
    Covers (insert v U) E g k
      (A.filter fun w => overlap w v = 1)
      (B.filter fun w => overlap w v = 0)
      (D.filter fun w => overlap w v = 1) := by
  have old (w : Tail) (z : misses (insert v U) g w = 0) : misses U g w = 0 :=
    Nat.eq_zero_of_le_zero ((card_le_card (filter_subset_filter _ (subset_insert v U))).trans z.le)
  constructor
  · intro w hw z lt
    refine mem_filter.mpr ⟨cov.earlier w hw (old w z) lt, ?_⟩
    rw [overlapOfFree dis lab hw z (mem_insert_self v U),ite_eq_right (show g w ≠ g v by omega)]
  · intro w hw z eq
    refine mem_filter.mpr ⟨cov.current w hw (old w z) eq, ?_⟩
    rw [overlapOfFree dis lab hw z (mem_insert_self v U),ite_eq_left (Fin.ext (eq.trans cls.symm))]
  · intro w hw z gt
    refine mem_filter.mpr ⟨cov.later w hw (old w z) gt, ?_⟩
    rw [overlapOfFree dis lab hw z (mem_insert_self v U),ite_eq_right (show g w ≠ g v by omega)]


/-- A lower bound for future costs using a proposed discount set
per permutation. One can take an empty set in a new class, or the
previous members of the current class if that class is still open. -/
theorem nodeBound {b : ℕ} (t : ℕ) (disc : Tail → Finset Tail)
    (lab : Labeled (U ∪ (P ∪ E)) g) (dis : Disjoint U (P ∪ E))
    (disPE : Disjoint P E) (sub : P ⊆ C)
    (allow : ∀ w ∈ P, labelSet U g w ⊆ disc w)
    (cov : Covers U E g k A B D)
    (budget : price (U ∪ (P ∪ E)) g ≤ price U g + 2 * b) :
    P.card * t + E.card ≤ b + (∑ w ∈ C, (t - (tailMiss U w - (disc w).card))) +
      (A ∪ B ∪ D).card := by
  refine viability t (fun w => tailMiss U w - (disc w).card) dis disPE sub ?_ cov.union budget
  intro w hw
  have hm : w ∈ P ∪ E := mem_union.mpr (.inl hw)
  have inc : insert w U ⊆ U ∪ (P ∪ E) :=
    insert_subset (mem_union.mpr (.inr hm)) subset_union_left
  have lw : Labeled (insert w U) g :=
    ⟨fun v hv => lab.labels v (inc hv),
      fun v hv u hu => lab.sparse v (inc hv) u (inc hu)⟩
  exact costLower lw (fun h => disjoint_left.mp dis h hm) (allow w hw)

/-- When the target contains all permutation tails, the pool of extra
tails can be bounded by the minimum of each tail's possible label costs. -/
theorem extraBound {b : ℕ} (t : ℕ) (f : Tail → ℕ) (dis : Disjoint U E)
    (sub : E ⊆ C) (lower : ∀ w ∈ E, f w ≤ misses U g w)
    (budget : price (U ∪ E) g ≤ price U g + 2 * b) :
    E.card * t ≤ b + ∑ w ∈ C, (t - f w) := by
  rw [joinPrice dis] at budget
  have q := cheapestBound t f sub
  have sc := sum_le_sum lower
  omega

end Packing43.Sparse

#print axioms Packing43.Sparse.extendPrice
#print axioms Packing43.Sparse.initialCovers
#print axioms Packing43.Sparse.Covers.add
#print axioms Packing43.Sparse.Covers.next
#print axioms Packing43.Sparse.nodeBound
#print axioms Packing43.Sparse.extraBound

