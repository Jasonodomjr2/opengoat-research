import SearchMasks
namespace Packing43.Seeds
open Finset

/-- Count set bits, stopping when the limit is reached. -/
def thin : ℕ → ℕ → ℕ
 | 0, _ => 0
 | k+1, x => if x == 0 then 0 else thin k (x &&& (x-1)) + 1

private theorem pred_bit (x i j : ℕ) (lo : i < j) (hit : x.testBit i = true) :
    (x-1).testBit j = x.testBit j := by
  have pos : x % 2^j ≠ 0 := by
    have p := Nat.testBit_mod_two_pow x j i
    rw [hit, decide_eq_true lo] at p
    intro h
    simp [h] at p
  have same : (x-1) / 2^j = x / 2^j := by
    apply Nat.div_eq_of_lt_le
    · have h := Nat.mod_add_div x (2^j)
      rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, one_mul, Nat.mul_comm (x / 2 ^ j)]
      have h := Nat.mod_add_div x (2^j)
      have r := Nat.mod_lt x (show 0 < 2^j by positivity)
      omega
  conv_lhs => rw [← Nat.zero_add j, Nat.testBit_add, same]
  rw [← Nat.testBit_add, Nat.zero_add]

theorem thin_ok (s : Finset Tail) (k x : ℕ) (small : s.card ≤ k)
    (cover : ∀ w ∈ s, x.testBit (encode w) = true) : s.card ≤ thin k x := by
  induction k generalizing s x with
  | zero => exact small
  | succ k ih =>
    by_cases e : s.Nonempty
    · obtain ⟨v, hv, low⟩ := exists_min_image s encode e
      have nz : x ≠ 0 := by
        have h := cover v hv
        rintro rfl
        simp at h
      have p := ih (s.erase v) (x &&& (x-1)) (by rw [card_erase_of_mem hv]; omega) (by
        intro w hw
        obtain ⟨ne, mw⟩ := mem_erase.mp hw
        have lt : encode v < encode w :=
          lt_of_le_of_ne (low w mw) (fun eq => ne (encode_inj eq.symm))
        rw [Nat.testBit_and, pred_bit x _ _ lt (cover v hv), cover w mw]
        rfl)
      rw [card_erase_of_mem hv] at p
      simp only [thin, beq_iff_eq, if_neg nz]
      omega
    · simp [not_nonempty_iff_eq_empty.mp e]
end Packing43.Seeds
