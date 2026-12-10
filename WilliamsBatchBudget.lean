import Mathlib.Tactic

/-!
Integer form of the polynomial savings in prefix batching. This formalizes the
squared-log batching argument used by 0xshuzo on OpenGoat, following Williams.
Formalization by Jasonodomjr2 with OpenAI Codex. Please cite the contributors if reused.
-/

namespace WilliamsBatch

/-- Batching a squared-log suffix absorbs any fixed polynomial cost per prefix
and saves any specified polynomial factor. The additive allowance covers all
small input lengths. This bounds the prefix scan, independently of preprocessing. -/
theorem prefixScanBudget (d k : ℕ) :
    ∃ K : ℕ, ∀ n : ℕ,
      2 ^ (n - min n ((Nat.log2 (n + 2) + 1) ^ 2)) * (n + 1) ^ d ≤
        2 ^ n / (n + 1) ^ k + (n + 1) ^ K + K := by
  let cutoff := 2 ^ (d + k)
  let K := d + 2 ^ cutoff * cutoff ^ d
  refine ⟨K, ?_⟩
  intro n
  let L := Nat.log2 (n + 2) + 1
  have hbits : n + 1 ≤ 2 ^ L := by
    have h := Nat.lt_log2_self (n := n + 2)
    change n + 1 ≤ 2 ^ (Nat.log2 (n + 2) + 1)
    omega
  change 2 ^ (n - min n (L ^ 2)) * (n + 1) ^ d ≤ _
  by_cases full : n ≤ L ^ 2
  · rw [min_eq_left full, Nat.sub_self, pow_zero, one_mul]
    have hd : d ≤ K := Nat.le_add_right _ _
    have hpow : (n+1)^d ≤ (n+1)^K := Nat.pow_le_pow_right (by omega) hd
    exact (hpow.trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)
  rw [min_eq_right (Nat.le_of_not_ge full)]
  by_cases large : d + k ≤ L
  · have poly : (n + 1) ^ (d + k) ≤ 2 ^ (L ^ 2) := calc
      (n + 1) ^ (d + k) ≤ (2 ^ L) ^ (d + k) := Nat.pow_le_pow_left hbits _
      _ = 2 ^ (L * (d + k)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (L ^ 2) := by
        apply Nat.pow_le_pow_right (by decide)
        simpa [pow_two] using Nat.mul_le_mul_left L large
    have scan : 2 ^ (n - L ^ 2) * (n + 1) ^ d ≤ 2 ^ n / (n + 1) ^ k := by
      apply (Nat.le_div_iff_mul_le (by positivity)).2
      rw [Nat.mul_assoc, ← pow_add]
      calc
        _ ≤ 2 ^ (n - L ^ 2) * 2 ^ (L ^ 2) := Nat.mul_le_mul_left _ poly
        _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_not_ge full)]
    omega
  · have hn : n + 1 ≤ cutoff :=
      hbits.trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_ge large))
    have exp : 2 ^ (n - L ^ 2) ≤ 2 ^ cutoff := Nat.pow_le_pow_right (by decide) (by omega)
    have small := Nat.mul_le_mul exp (Nat.pow_le_pow_left hn d)
    have hK : 2 ^ cutoff * cutoff ^ d ≤ K := Nat.le_add_left _ _
    exact (small.trans hK).trans (Nat.le_add_left _ _)

end WilliamsBatch
