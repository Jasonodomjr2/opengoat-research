import Degree
import Retained

/- Jasonodomjr2 with ChatGPT.
   A global deficit count and a closed-neighborhood argument. -/
namespace Packing43
open Finset

namespace Large
variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ x, (pencil B x).card ≤ 6)
  (limit : ∀ x ∈ reg B, h B x + delta B x ≤ 4)
  (common : ∀ x ∈ reg B, 3 ≤ h B x → ∀ y ∈ reg B, x ≠ y → 3 ≤ h B y →
    (neighborhood B x ∩ neighborhood B y).card ≤ 3 ∧
    (0 < (neighborhood B x ∩ neighborhood B y).card → missed B x y))

/- Charge each point three times its deficit. Nonregular points use three
units each, still leaving enough to pay the second binomial moment. -/
include size cap in
theorem regLower : 48 + defect B ≤ 3 * (reg B).card := by
  have pts : ∀ d : Fin 7, 3 + (6 - d.val).choose 2 ≤
      3 * (6 - d.val) + 3 * (if d.val = 6 then 1 else 0) := by decide
  have t : (∑ y : Pt, (3 + (deficit B y).choose 2)) ≤
      ∑ y : Pt, (3 * deficit B y + 3 * (if (pencil B y).card = 6 then 1 else 0)) := by
    refine sum_le_sum fun y _ => ?_
    exact pts ⟨_, Nat.lt_succ_of_le (cap y)⟩
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, deficitTotal B size cap,
    ← card_filter, sum_const, nsmul_eq_mul, Nat.cast_id, card_fin] at t
  change 43 * 3 + defect B ≤ 3 * 27 + 3 * (reg B).card at t
  omega

/- A point on at most one block cannot meet all the regular points. -/
include size cap limit in
theorem pointBound (y : Pt) : deficit B y ≤ 4 := by
  by_contra bad
  have small : (pencil B y).card ≤ 1 := by unfold deficit at bad; omega
  have coverage : ∀ x ∈ reg B, 1 ≤ ((pencil B y).filter fun i => x ∈ B i).card := by
    intro x hx
    have m : ¬ missed B x y := by
      intro hm
      have sy : y ∈ neighborhood B x := mem_filter.mpr ⟨mem_univ _, hm⟩
      have ly : deficit B y ≤ h B x :=
        single_le_sum (f := deficit B) (fun _ _ => Nat.zero_le _) sy
      have := limit x hx
      omega
    have eq : (pencil B y).filter (fun i => x ∈ B i) = pencil B x ∩ pencil B y := by
      ext i
      simp [pencil, and_comm]
    rw [eq]
    unfold missed at m
    omega
  have inc := weightedIncidences (reg B) (pencil B y) B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at inc
  have lo := sum_le_sum coverage
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, inc] at lo
  have hi : (∑ i ∈ pencil B y, (reg B ∩ B i).card) ≤ ∑ _i ∈ pencil B y, (7 : ℕ) :=
    sum_le_sum fun i _ => (card_le_card inter_subset_right).trans (size i).le
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at hi
  have := regLower B size cap
  omega

private theorem penaltyArithmetic (r g D p : ℕ)
    (low : 7 ≤ g + 3 + r) (upper : g + 3 + 4*r ≤ 28)
    (pair : 2*(g + 3) + 3*r ≤ D + 21)
    (extra : g + 3 + 2*r ≤ 14 + p) :
    r*g + 4 ≤ 4*g + r + (if D = 3 then 0 else p) := by
  by_cases hr : r ≤ 4
  · have t := Nat.mul_le_mul_right (g - 1) hr
    rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one] at t
    by_cases hg : g = 0
    · rw [hg, mul_zero]; omega
    omega
  rcases show r = 5 ∨ r = 6 by omega with h5 | h6
  · rw [h5]; split <;> omega
  · rw [h6]; omega


/- The correction term is only needed on blocks with five regular points.
At defect three, two low points have total deficit at most four. -/
include size linear cap limit in
theorem perBlock (i : Ix) :
    (reg B ∩ B i).card * disjointCount B i + 4 ≤
      4 * disjointCount B i + (reg B ∩ B i).card +
      (if defect B = 3 then 0 else ∑ y ∈ B i, (deficit B y - 2)) := by
  let a (y : Pt) := if (pencil B y).card = 6 then 1 else 0
  have t (y : Pt) :
      1 ≤ deficit B y + a y ∧
      deficit B y + 4 * a y ≤ 4 ∧
      2 * deficit B y + 3 * a y ≤ (deficit B y).choose 2 + 3 ∧
      deficit B y + 2 * a y ≤ 2 + (deficit B y - 2) := by
    have test : ∀ d : Fin 7, let f := 6 - d.val
                             let r := if d.val = 6 then 1 else 0
                             f ≤ 4 →
                             1 ≤ f + r ∧ f + 4 * r ≤ 4 ∧
                             2 * f + 3 * r ≤ f.choose 2 + 3 ∧
                             f + 2 * r ≤ 2 + (f - 2) := by decide
    exact test ⟨_, Nat.lt_succ_of_le (cap y)⟩ (pointBound B size cap limit y)
  have sa : ∑ y ∈ B i, a y = (reg B ∩ B i).card := by
    unfold a
    rw [← card_filter]
    have eq : (B i).filter (fun y => (pencil B y).card = 6) = reg B ∩ B i := by
      ext y
      simp [reg, and_comm]
    rw [eq]
  have lo := sum_le_sum (s := B i) fun y _ => (t y).1
  have hi := sum_le_sum (s := B i) fun y _ => (t y).2.1
  have pair := sum_le_sum (s := B i) fun y _ => (t y).2.2.1
  have ex := sum_le_sum (s := B i) fun y _ => (t y).2.2.2
  simp only [sum_add_distrib, ← mul_sum, sa, sum_const, nsmul_eq_mul, Nat.cast_id, size,
    ← blockDeficits B size linear cap i] at lo hi pair ex
  have leD : (∑ y ∈ B i, (deficit B y).choose 2) ≤ defect B :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  exact penaltyArithmetic _ _ _ _ (by omega) (by omega) (by omega) (by omega)


/- Transpose the correction terms. Each point's total contribution is at
most its contribution to the second binomial moment. -/
include size cap limit in
theorem extraCharge :
    (∑ i : Ix, ∑ y ∈ B i, (deficit B y - 2)) ≤ defect B := by
  have transpose (i : Ix) :
      (∑ y ∈ B i, (deficit B y - 2)) =
      ∑ y : Pt, if y ∈ B i then deficit B y - 2 else 0 := by
    rw [sum_ite_mem _ _ (fun y => deficit B y - 2), univ_inter]
  simp_rw [transpose]
  rw [sum_comm]
  refine sum_le_sum ?_
  intro y _
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
  have pts : ∀ d : Fin 7, 6 - d.val ≤ 4 →
      d.val * (6 - d.val - 2) ≤ (6 - d.val).choose 2 := by decide
  exact pts ⟨_, Nat.lt_succ_of_le (cap y)⟩ (pointBound B size cap limit y)

include size linear cap limit in
theorem weightLower (large : 3 ≤ defect B) :
    3 * (reg B).card + 12 ≤ ∑ x ∈ reg B, h B x := by
  have tot := sum_le_sum (s := univ) fun i _ => perBlock B size linear cap limit i
  have p := sum_congr (s₁ := reg B) rfl (pencilDisjoint B size linear cap)
  have d := disjointDefectIdentity B size linear cap
  have g : (∑ x ∈ reg B, ∑ i ∈ pencil B x, disjointCount B i) =
      ∑ i, (reg B ∩ B i).card * disjointCount B i :=
    weightedIncidences (reg B) univ B (disjointCount B)
  have r := constantDegreeIncidences (reg B) B 6 (fun _ hx => (mem_filter.mp hx).2)
  rw [sum_add_distrib, g, sum_const, nsmul_eq_mul, Nat.cast_id] at p
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, card_fin,
    sum_add_distrib, sum_add_distrib, ← mul_sum, r] at tot
  simp only [Ix] at *
  by_cases d3 : defect B = 3
  · simp only [d3, ite_true, sum_const_zero] at tot
    omega
  · simp only [ite_eq_right d3] at tot
    have := extraCharge B size cap limit
    simp only [Ix] at this
    omega


/- On the selected set, two points with a common missed point must miss
one another. Thus their closed neighborhoods meet exactly within cliques.
The ambient neighborhoods may overlap within a clique. -/
def Links (P : Finset Pt) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
    (neighborhood B x ∩ neighborhood B y).card ≤ 3 ∧
    (0 < (neighborhood B x ∩ neighborhood B y).card → missed B x y)

def closed (x : Pt) := insert x (neighborhood B x)
def cover (P : Finset Pt) := P.biUnion (closed B)

theorem selfClosed (x : Pt) : x ∈ closed B x := mem_insert_self _ _

theorem closedSym {x y : Pt} (hy : y ∈ closed B x) : x ∈ closed B y := by
  rcases mem_insert.mp hy with rfl | hy
  · exact selfClosed B _
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, missSym B _ _ (mem_filter.mp hy).2⟩)

theorem selfNotMissed (x : Pt) (hx : x ∈ reg B) : x ∉ neighborhood B x := by
  have px : (pencil B x).card = 6 := (mem_filter.mp hx).2
  simp [neighborhood, missed, px]

include size linear in
theorem seven (x : Pt) (hx : x ∈ reg B) : (closed B x).card = 7 := by
  rw [closed, card_insert_of_notMem (selfNotMissed B x hx), sizeSix B size linear x hx]

variable {P : Finset Pt}
  (regular : P ⊆ reg B) (links : Links B P)

include links in
theorem shared {x y z : Pt} (hx : x ∈ P) (hy : y ∈ P)
    (xz : z ∈ closed B x) (yz : z ∈ closed B y) : y ∈ closed B x := by
  by_cases eq : x = y
  · subst y; exact selfClosed B _
  rcases mem_insert.mp xz with rfl | xz
  · exact closedSym B yz
  rcases mem_insert.mp yz with rfl | yz
  · exact mem_insert_of_mem xz
  have pos := card_pos.mpr ⟨z, mem_inter.mpr ⟨xz, yz⟩⟩
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, (links x hx y hy eq).2 pos⟩)

include links in
theorem five {x y : Pt} (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
    (closed B x ∩ closed B y).card ≤ 5 := by
  have sub : closed B x ∩ closed B y ⊆
      insert x (insert y (neighborhood B x ∩ neighborhood B y)) := by
    intro z hz
    obtain ⟨hzx, hzy⟩ := mem_inter.mp hz
    rcases mem_insert.mp hzx with rfl | hzx
    · exact mem_insert_self _ _
    refine mem_insert_of_mem ?_
    rcases mem_insert.mp hzy with rfl | hzy
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_inter.mpr ⟨hzx, hzy⟩)
  have sep := (links x hx y hy hne).1
  have one := card_insert_le y (neighborhood B x ∩ neighborhood B y)
  have two := card_insert_le x (insert y (neighborhood B x ∩ neighborhood B y))
  exact (card_le_card sub).trans (by omega)

include size linear regular links in
theorem nine (C : Finset Pt) (sub : C ⊆ P) (two : 1 < C.card) :
    9 ≤ (cover B C).card := by
  obtain ⟨x, y, hx, hy, ne⟩ := one_lt_card_iff.mp two
  have inc : closed B x ∪ closed B y ⊆ cover B C :=
    union_subset (subset_biUnion_of_mem _ hx) (subset_biUnion_of_mem _ hy)
  have f := five B links (sub hx) (sub hy) ne
  have t := card_union_add_card_inter (closed B x) (closed B y)
  rw [seven B size linear x (regular (sub hx)), seven B size linear y (regular (sub hy))] at t
  exact le_trans (by omega) (card_le_card inc)


/- Give each selected point weight one or two. A point of weight two
must have at most two neighbors in the selected set. Each clique of
size at least two then has weight at most six and covers ≥ 9 points. -/
variable (w : Pt → ℕ)
  (weights : ∀ x ∈ P, w x ≤ 2 ∧ (w x = 2 → (P ∩ neighborhood B x).card ≤ 2))

include size linear regular links weights in
theorem cliqueBound (C : Finset Pt) (sub : C ⊆ P) (ne : C.Nonempty)
    (clique : ∀ x ∈ C, C ⊆ closed B x) :
    3 * (∑ x ∈ C, w x) ≤ 2 * (cover B C).card := by
  have t := sum_le_card_nsmul C (fun x => w x) 2 (fun x hx => (weights x (sub hx)).1)
  rw [nsmul_eq_mul, Nat.cast_id] at t
  by_cases two : 1 < C.card
  · have big := nine B size linear regular links C sub two
    by_cases ct : C.card ≤ 3
    · omega
    have one : ∀ x ∈ C, w x ≤ 1 := by
      intro x hx
      obtain ⟨le, tight⟩ := weights x (sub hx)
      have bound : C ⊆ insert x (P ∩ neighborhood B x) := by
        intro y hy
        rcases mem_insert.mp (clique x hx hy) with rfl | m
        · exact mem_insert_self _ _
        exact mem_insert_of_mem (mem_inter.mpr ⟨sub hy, m⟩)
      have c := (card_le_card bound).trans (card_insert_le _ _)
      by_contra bad
      have := tight (by omega)
      omega
    have sum := sum_le_card_nsmul C (fun x => w x) 1 one
    rw [nsmul_eq_mul, Nat.cast_id] at sum
    obtain ⟨x, y, hx, hy, hne⟩ := one_lt_card_iff.mp two
    have few := (card_le_card (subset_inter (clique x hx) (clique y hy))).trans
      (five B links (sub hx) (sub hy) hne)
    omega
  · obtain ⟨x, hx⟩ := ne
    have big : 7 ≤ (cover B C).card :=
      (seven B size linear x (regular (sub hx))).symm.le.trans
        (card_le_card (subset_biUnion_of_mem _ hx))
    omega

include size linear regular links weights in
theorem coverBound (S : Finset Pt) (sub : S ⊆ P) :
    3 * (∑ x ∈ S, w x) ≤ 2 * (cover B S).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    let C := S ∩ closed B x
    have csub : C ⊆ S := inter_subset_left
    have cne : C.Nonempty := ⟨x, mem_inter.mpr ⟨hx, selfClosed B _⟩⟩
    have clique : ∀ y ∈ C, C ⊆ closed B y := by
      intro y hy z hz
      exact shared B links (sub (csub hy)) (sub (csub hz))
        (closedSym B (mem_inter.mp hy).2) (closedSym B (mem_inter.mp hz).2)
    have t := cliqueBound B size linear regular links w weights C (csub.trans sub) cne clique
    have r := ih (S \ C) (sdiff_ssubset csub cne) (sdiff_subset.trans sub)
    have sep : Disjoint (cover B (S \ C)) (cover B C) := by
      refine disjoint_left.mpr ?_
      intro p hp hpc
      obtain ⟨y, hy, yp⟩ := mem_biUnion.mp hp
      obtain ⟨z, hz, zp⟩ := mem_biUnion.mp hpc
      obtain ⟨ys, yn⟩ := mem_sdiff.mp hy
      have yz := shared B links (sub ys) (sub (csub hz)) yp zp
      have xy := shared B links (sub hx) (sub ys) (mem_inter.mp hz).2 yz
      exact yn (mem_inter.mpr ⟨ys, xy⟩)
    have cov : cover B (S \ C) ∪ cover B C = cover B S := by
      rw [cover, cover, cover, ← union_biUnion, sdiff_union_of_subset csub]
    have ct := card_union_of_disjoint sep
    rw [cov] at ct
    rw [← sum_sdiff csub, ct]
    omega


include size linear regular links weights in
theorem totalBound : 3 * (∑ x ∈ P, w x) ≤ 86 := by
  have t := coverBound B size linear regular links w weights P (Subset.refl _)
  have u := card_le_card (subset_univ (cover B P))
  rw [card_fin] at u
  omega

include size linear regular links in
theorem smallCliques (small : ∀ x ∈ P, (P ∩ neighborhood B x).card ≤ 2) :
    3 * P.card ≤ 43 := by
  have t := totalBound B size linear regular links (fun _ => 2)
    (fun x hx => ⟨le_refl _, fun _ => small x hx⟩)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at t
  omega

/- For y missed by x, every block through y avoids x. A common
neighborhood of size at most three forces those blocks collectively
to take up at least two of the 9 - h(x) extra incidences in U(x). -/
theorem avoids {x y : Pt} (m : missed B x y) {i : Ix} (hy : y ∈ B i) : x ∉ B i := by
  intro hx
  have hi : i ∈ pencil B x ∩ pencil B y := by simp [pencil, hx, hy]
  rw [card_eq_zero.mp m] at hi
  exact notMem_empty _ hi

include size linear in
theorem neighborCost (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B)
    (mine : y ∈ neighborhood B x)
    (bound : (neighborhood B x ∩ neighborhood B y).card ≤ 3) :
    2 ≤ ∑ i ∈ off B x with y ∈ B i, j B x i := by
  have eq : (off B x).filter (fun i => y ∈ B i) = pencil B y := by
    ext i
    simp only [off, pencil, mem_sdiff, mem_univ, mem_filter, true_and]
    exact ⟨And.right, fun h => ⟨avoids B (mem_filter.mp mine).2 h, h⟩⟩
  rw [eq]
  have t := pencilCount B linear y hy (neighborhood B x)
  rw [filterMiss, sizeSix B size linear x hx, ite_eq_left mine] at t
  have extra : (∑ i ∈ pencil B y, (neighborhood B x ∩ B i).card) ≤
      ∑ i ∈ pencil B y, (j B x i + 1) := by
    refine sum_le_sum ?_
    intro i _
    unfold j
    omega
  have py : (pencil B y).card = 6 := (mem_filter.mp hy).2
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, py] at extra
  omega

include size linear cap regular links in
theorem neighborBound (x : Pt) (hx : x ∈ P) :
    2 * (P ∩ neighborhood B x).card + h B x ≤ 9 := by
  let A := P ∩ neighborhood B x
  have few (i : Ix) : (A ∩ B i).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro y hy z hz
    obtain ⟨ya, yi⟩ := mem_inter.mp hy
    obtain ⟨za, zi⟩ := mem_inter.mp hz
    obtain ⟨yp, yx⟩ := mem_inter.mp ya
    obtain ⟨zp, zx⟩ := mem_inter.mp za
    by_contra ne
    have pos : 0 < (neighborhood B y ∩ neighborhood B z).card :=
      card_pos.mpr ⟨x, mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, missSym B _ _ (mem_filter.mp yx).2⟩,
         mem_filter.mpr ⟨mem_univ _, missSym B _ _ (mem_filter.mp zx).2⟩⟩⟩
    exact avoids B ((links y yp z zp ne).2 pos) zi yi
  have cost : (∑ _y ∈ A, (2 : ℕ)) ≤ ∑ y ∈ A, ∑ i ∈ off B x with y ∈ B i, j B x i := by
    refine sum_le_sum ?_
    intro y hy
    obtain ⟨yp, yx⟩ := mem_inter.mp hy
    have ne : x ≠ y := by
      intro he
      subst y
      exact selfNotMissed B x (regular hx) yx
    exact neighborCost B size linear x (regular hx) y (regular yp) yx (links x hx y yp ne).1
  rw [weightedIncidences, sum_const, nsmul_eq_mul, Nat.cast_id] at cost
  have hi : (∑ i ∈ off B x, (A ∩ B i).card * j B x i) ≤ ∑ i ∈ off B x, j B x i := by
    refine sum_le_sum ?_
    intro i _
    exact (Nat.mul_le_mul_right _ (few i)).trans (one_mul _).le
  have low := cost.trans hi
  have t := sumJ B size linear cap x (regular hx)
  unfold A at low
  omega


end Large

/-- The deficit moment is at most two. A higher moment forces total
weight at least 29 on the high pencils, while their closed neighborhoods
would then use at least 44 of the 43 points. -/
theorem largeDefectBound (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (cap : ∀ x, (pencil B x).card ≤ 6)
    (limit : ∀ x ∈ reg B, h B x + delta B x ≤ 4)
    (common : ∀ x ∈ reg B, 3 ≤ h B x → ∀ y ∈ reg B, x ≠ y → 3 ≤ h B y →
      (neighborhood B x ∩ neighborhood B y).card ≤ 3 ∧
      (0 < (neighborhood B x ∩ neighborhood B y).card → missed B x y)) :
    defect B ≤ 2 := by
  by_contra bad
  let P := (reg B).filter fun x => 3 ≤ h B x
  let w (x : Pt) := h B x - 2
  have regular : P ⊆ reg B := filter_subset _ _
  have links : Large.Links B P := by
    intro x hx y hy ne
    exact common x (regular hx) (mem_filter.mp hx).2 y (regular hy) ne (mem_filter.mp hy).2
  have weights : ∀ x ∈ P, w x ≤ 2 ∧ (w x = 2 → (P ∩ neighborhood B x).card ≤ 2) := by
    intro x hx
    have t := Large.neighborBound B size linear cap regular links x hx
    have u := limit x (regular hx)
    unfold w
    omega
  have upper := Large.totalBound B size linear regular links w weights
  have lower := Large.weightLower B size linear cap limit (by omega)
  have points := Large.regLower B size cap
  have t : (∑ x ∈ reg B, h B x) ≤
      ∑ x ∈ reg B, (2 + if 3 ≤ h B x then w x else 0) := by
    refine sum_le_sum ?_
    intro x _
    unfold w
    split <;> omega
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ← sum_filter] at t
  change _ ≤ (reg B).card * 2 + ∑ x ∈ P, w x at t
  omega

end Packing43

