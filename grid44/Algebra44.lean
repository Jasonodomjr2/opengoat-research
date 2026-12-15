import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
Arithmetic checks for the 44 by 44 rectangle-free matrix argument.

Jasonodomjr2 directed the project. OpenAI's ChatGPT developed the argument
and wrote this file. This verifies the pointwise inequalities and final
integer case analysis only. The counting steps connecting a matrix to the
hypotheses are in the accompanying proof.
-/
namespace Rectangle44

theorem pointwise (x t : ℤ) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hxt : 0 < t → x + t ≤ 7) :
    4*x*t ≤ x*(x-1) + 15*t - (if 0 < t then 9 else 0) ∧
    4*x*t ≤ 2*(x-1)*(x-2) + 14*t - (if 0 < t then 6 else 0) ∧
    4*x*t ≤ 3*(x-2)*(x-3) + 15*t - (if 0 < t then 3 else 0) := by
  by_cases pos : 0 < t
  · have b := hxt pos
    have h₁ : x ≤ 6 := by omega
    interval_cases x <;> simp only [ite_eq_left pos] <;> constructor
    all_goals try constructor
    all_goals omega
  · have z : t = 0 := by omega
    subst t
    simp only [lt_self_iff_false, ite_false, mul_zero, add_zero, sub_zero]
    have adj (u : ℤ) : 0 ≤ u*(u-1) := by
      by_cases h : u ≤ 0
      · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
      · exact mul_nonneg (by omega) (by omega)
    exact ⟨adj x, by nlinarith [adj (x-1)], by nlinarith [adj (x-2)]⟩

/-- The three summed inequalities. -/
def Bounds (h E F q : ℤ) : Prop :=
  9*q + 9*(E-h) + 15*(E-F) ≤ h^2 - 6*h + 30 ∧
  6*q + 14*(E-h) + 14*(E-F) ≤ 2*h^2 - 40*h + 216 ∧
  3*q + 21*(E-h) + 15*(E-F) ≤ 3*h^2 - 104*h + 852

theorem small_q (h E F q : ℤ) (lo : 1 ≤ h) (hi : h ≤ 15)
    (he : h ≤ E) (hf : F ≤ E) (b : Bounds h E F q) : q ≤ 4 := by
  obtain ⟨b₁, b₂, b₃⟩ := b
  interval_cases h <;> norm_num at b₁ b₂ b₃ <;> omega

/-- The transposed count gives 5F ≤ (q-1)(E+5).
For q = 4, x+t ≤ 4 on positive deficits gives the sharper bound
5F ≤ 3(E+5)-2(E-p), since t(t-1) ≥ 2(t-1) for positive integer t. -/
theorem impossible (h E F p q : ℤ) (lo : 1 ≤ h) (hi : h ≤ 15)
    (he : h ≤ E) (hq : 1 ≤ q) (hF : q ≤ F) (hf : F ≤ E)
    (b : Bounds h E F q) (symm : E = F → p ≤ 4)
    (trans : 5*F ≤ (q-1)*(E+5))
    (sharp : q = 4 → 5*F ≤ 3*(E+5) - 2*(E-p)) : False := by
  have bq := small_q h E F q lo hi he hf b
  obtain ⟨b₁, b₂, b₃⟩ := b
  have k : q = 4 ∧ F = 7 ∧ E = 7 := by
    interval_cases h <;> norm_num at b₁ b₂ b₃ <;>
      interval_cases q <;> norm_num at trans <;> omega
  have sp := sharp k.1
  have pp := symm (by omega)
  omega

#print axioms pointwise
#print axioms small_q
#print axioms impossible
end Rectangle44
