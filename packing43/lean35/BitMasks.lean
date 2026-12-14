import Seeds
import Mathlib.Tactic.FinCases

/- Jasonodomjr2 with ChatGPT. Base-six words and periodic bit masks
   for indexing length-six tails in a finite search. -/
namespace Packing43.Seeds

def encode (w : Tail) : ℕ :=
  (w 0).val + (w 1).val * 6 + (w 2).val * 36 + (w 3).val * 216 +
  (w 4).val * 1296 + (w 5).val * 7776

def M (j s : Fin 6) : ℕ :=
  let width := 6 ^ j.val
  (((1 <<< 46656) - 1) / ((1 <<< (6 * width)) - 1)) *
    (((1 <<< width) - 1) <<< (s.val * width))

theorem encode_lt (w : Tail) : encode w < 46656 := by
  unfold encode
  omega

theorem encode_digit (w : Tail) (j : Fin 6) :
    encode w / (6 ^ j.val) % 6 = (w j).val := by
  unfold encode
  fin_cases j <;> simp <;> omega

theorem encode_inj : Function.Injective encode := by
  intro w v h
  funext j
  apply Fin.ext
  rw [← encode_digit, ← encode_digit, h]

private def periodic (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ d * periodic d n + 1

private theorem periodicMul (d n : ℕ) :
    periodic d n * (2 ^ d - 1) = 2 ^ (d * n) - 1 := by
  induction n with
  | zero => simp [periodic]
  | succ n ih =>
    rw [periodic, Nat.add_mul, Nat.mul_assoc, ih, Nat.one_mul, Nat.mul_sub, Nat.mul_one,
      Nat.mul_succ, Nat.add_comm (d * n) d, Nat.pow_add]
    have p : 1 ≤ 2 ^ d := Nat.pow_pos (by decide)
    have q : 1 ≤ 2 ^ (d * n) := Nat.pow_pos (by decide)
    have r := Nat.mul_le_mul_left (2 ^ d) q
    omega

private theorem periodicDiv (d n : ℕ) (hd : 0 < d) :
    (2 ^ (d * n) - 1) / (2 ^ d - 1) = periodic d n := by
  have p : 1 < 2 ^ d := Nat.pow_lt_pow_right (by decide) hd
  exact (Nat.eq_div_of_mul_eq_left (by omega) (periodicMul d n)).symm

private theorem periodicBit (d n v i : ℕ) (hv : v < 2 ^ d) (hi : i < d * n) :
    (periodic d n * v).testBit i = v.testBit (i % d) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [periodic, Nat.add_mul, Nat.mul_assoc, Nat.one_mul, Nat.testBit_two_pow_mul_add _ hv]
    split
    · next h => rw [Nat.mod_eq_of_lt h]
    · next h =>
        rw [Nat.mul_succ] at hi
        rw [ih _ (by omega), ← Nat.mod_eq_sub_mod (Nat.le_of_not_gt h)]

private theorem blockLt (d s : ℕ) (hs : s < 6) :
    ((2 ^ d - 1) <<< (s * d)) < 2 ^ (6 * d) := by
  rw [Nat.shiftLeft_eq]
  have p : 0 < 2 ^ d := Nat.pow_pos (by decide)
  have t := Nat.mul_lt_mul_of_pos_right (Nat.sub_lt p (show 0 < 1 by decide))
    (Nat.pow_pos (a := 2) (n := s * d) (by decide))
  apply t.trans_le
  rw [← Nat.pow_add, Nat.add_comm, ← Nat.succ_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right d hs)

private theorem blockBit (d s i : ℕ) (hd : 0 < d) :
    ((2 ^ d - 1) <<< (s * d)).testBit i = true ↔ i / d = s := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨lo, hi⟩
    apply Nat.div_eq_of_lt_le lo
    rw [Nat.succ_mul]
    omega
  · intro eq
    subst s
    have t := Nat.mod_add_div i d
    rw [Nat.mul_comm d] at t
    have := Nat.mod_lt i hd
    omega

/-- The mask for coordinate j and symbol s has one bits exactly at words
    whose j-th symbol equals s, using little-endian base-six indices. -/
theorem M_spec (w : Tail) (j s : Fin 6) :
    (M j s).testBit (encode w) = true ↔ w j = s := by
  let d := 6 ^ j.val
  let n := 6 ^ (5 - j.val)
  have hd : 0 < d := Nat.pow_pos (by decide)
  have length : 6 * d * n = 46656 := by
    unfold d n
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (show j.val ≤ 5 by omega)]
  have valid : encode w < 6 * d * n := by rw [length]; exact encode_lt w
  unfold M
  simp only [Nat.one_shiftLeft]
  rw [← length, periodicDiv _ n (by omega), periodicBit _ _ _ _ (blockLt d _ s.isLt) valid,
    blockBit _ _ _ hd, Nat.mod_mul_left_div_self, encode_digit]
  exact Fin.ext_iff.symm

end Packing43.Seeds
