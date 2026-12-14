import Degree
import Retained

/- Jasonodomjr2 with ChatGPT.
   The moment bound from Large extended to deficits zero through six. -/
namespace Packing43
open Finset

namespace General
variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ x, (pencil B x).card ≤ 6)
private theorem penaltyArithmetic (r g D p : ℕ)
    (low : 7 ≤ g + 3 + r) (upper : g + 3 + 6*r ≤ 42)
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
  · rw [h6]; split <;> omega


/- The correction term is bounded by the excess above deficit two.
At defect three, two low points have total deficit at most four. -/
include size linear cap in
theorem perBlock (i : Ix) :
    (reg B ∩ B i).card * disjointCount B i + 4 ≤
      4 * disjointCount B i + (reg B ∩ B i).card +
      (if defect B = 3 then 0 else ∑ y ∈ B i, (deficit B y - 2)) := by
  let a (y : Pt) := if (pencil B y).card = 6 then 1 else 0
  have t (y : Pt) :
      1 ≤ deficit B y + a y ∧
      deficit B y + 6 * a y ≤ 6 ∧
      2 * deficit B y + 3 * a y ≤ (deficit B y).choose 2 + 3 ∧
      deficit B y + 2 * a y ≤ 2 + (deficit B y - 2) := by
    have test : ∀ d : Fin 7, let f := 6 - d.val
                             let r := if d.val = 6 then 1 else 0
                             1 ≤ f + r ∧ f + 6 * r ≤ 6 ∧
                             2 * f + 3 * r ≤ f.choose 2 + 3 ∧
                             f + 2 * r ≤ 2 + (f - 2) := by decide
    exact test ⟨_, Nat.lt_succ_of_le (cap y)⟩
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
include cap in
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
  have pts : ∀ d : Fin 7,
      d.val * (6 - d.val - 2) ≤ (6 - d.val).choose 2 := by decide
  exact pts ⟨_, Nat.lt_succ_of_le (cap y)⟩

include size linear cap in
theorem weightLower (large : 3 ≤ defect B) :
    3 * (reg B).card + 12 ≤ ∑ x ∈ reg B, h B x := by
  have tot := sum_le_sum (s := univ) fun i _ => perBlock B size linear cap i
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
    have := extraCharge B cap
    simp only [Ix] at this
    omega
end General
end Packing43
