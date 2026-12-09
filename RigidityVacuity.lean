import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Audit of the exact rigidity premise in public proposal
132ad7ec16a96ee104a89cf30db1e94854bc7b206bd597943199f016dbb1de23.
This concerns the displayed untruncated premise, not the checked RIGID-TOP theorem.
-/
set_option maxRecDepth 10000

namespace RigidityAudit

/-- Every n-by-n matrix has at most n^2 nonzero entries. -/
theorem nnz_le_square (K : Type) [Zero K] [DecidableEq K] (n : ℕ)
    (C : Matrix (Fin n) (Fin n) K) :
    ((Finset.univ.filter fun p : Fin n × Fin n => C p.1 p.2 ≠ 0).card : ℝ) ≤
      (n : ℝ) ^ 2 := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin n × Fin n))
    (fun p => C p.1 p.2 ≠ 0)
  have hn : (Finset.univ.filter fun p : Fin n × Fin n => C p.1 p.2 ≠ 0).card ≤
      n ^ 2 := by simpa [pow_two] using h
  exact_mod_cast hn

/-- At the concrete allowed size 2048, the proposed all-rank profile is impossible
for every matrix over every field: r=1 and the zero low-rank part suffice. -/
theorem no_unclipped_profile_at_2048 (K : Type) [Field K] [DecidableEq K]
    (C : Matrix (Fin 2048) (Fin 2048) K) :
    ¬ (∀ (r : ℕ), 1 ≤ r → 2 * r < 2048 →
      ∀ (L S : Matrix (Fin 2048) (Fin 2048) K),
      C = L + S → L.rank ≤ r →
      ((Finset.univ.filter fun p : Fin 2048 × Fin 2048 => S p.1 p.2 ≠ 0).card : ℝ) ≥
        (2048 : ℝ) * ((2048 - r : ℕ) : ℝ) / (2 * ((r + 1 : ℕ) : ℝ)) *
          (Real.log ((2048 : ℝ) / (2 * (r : ℝ))) / Real.log 4)) := by
  intro h
  have hlow := h 1 (by norm_num) (by norm_num) 0 C (by simp) (by simp)
  have hupp := nnz_le_square K 2048 C
  have hlog : Real.log (1024 : ℝ) / Real.log 4 = 5 := by
    have hp : (1024 : ℝ) = 4 ^ 5 := by norm_num
    rw [hp, Real.log_pow]
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 4))]
    norm_num
  have hlarge : (5240320 : ℝ) ≤
      ((Finset.univ.filter fun p : Fin 2048 × Fin 2048 => C p.1 p.2 ≠ 0).card : ℝ) := by
    convert hlow using 1
    norm_num [hlog]
  have hsmall :
      ((Finset.univ.filter fun p : Fin 2048 × Fin 2048 => C p.1 p.2 ≠ 0).card : ℝ) ≤ 4194304 := by
    exact hupp.trans (by norm_num)
  linarith

/-- Before taking integer floors, the logarithmic branch of the capped profile
is the active branch exactly when 2*t ≤ r+1.  The positivity hypotheses permit
cancellation; integer floor equality can also occur at extra boundary points. -/
theorem capped_profile_log_branch_iff (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    min (a / 2) (t * a / b) = t * a / b ↔ 2 * t ≤ b := by
  rw [min_eq_right_iff, div_le_div_iff₀ hb (by norm_num : (0 : ℝ) < 2)]
  have heq : t * a * 2 = a * (2 * t) := by ring
  rw [heq, mul_le_mul_iff_right₀ ha]

#print axioms capped_profile_log_branch_iff
#print axioms no_unclipped_profile_at_2048
end RigidityAudit
