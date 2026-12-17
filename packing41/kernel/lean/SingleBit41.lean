import TableSpec41
/-
  SingleBit41: the single-bit test used in the table statements means "a power of two", i.e. exactly
  one common point.  (Jasonodomjr2 / Claude.)
-/
namespace C41

theorem single_iff (x : Nat) : Single x ↔ ∃ p, x = 2 ^ p := by
  constructor
  · rintro ⟨hne, hand⟩
    refine ⟨x.log2, ?_⟩
    by_contra hx
    have h1 : 2 ^ x.log2 ≤ x := Nat.log2_self_le hne
    have h2 : x < 2 ^ (x.log2 + 1) := Nat.lt_log2_self
    have hgt : 2 ^ x.log2 < x := lt_of_le_of_ne h1 (fun e => hx e.symm)
    have hpos : 0 < 2 ^ x.log2 := Nat.two_pow_pos _
    have hne' : x - 1 ≠ 0 := by omega
    have hl : (x - 1).log2 = x.log2 := by
      apply Nat.le_antisymm
      · have : (x - 1).log2 < x.log2 + 1 := (Nat.log2_lt hne').mpr (by omega)
        omega
      · exact (Nat.le_log2 hne').mpr (by omega)
    have b1 : x.testBit x.log2 = true := Nat.testBit_log2 hne
    have b2 : (x - 1).testBit x.log2 = true := by rw [← hl]; exact Nat.testBit_log2 hne'
    have b3 : (x &&& (x - 1)).testBit x.log2 = true := by rw [Nat.testBit_and, b1, b2]; rfl
    rw [hand, Nat.zero_testBit] at b3
    exact Bool.false_ne_true b3
  · rintro ⟨p, rfl⟩
    refine ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos p), ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases h : p = i
    · subst h; simp
    · simp [h]

#print axioms single_iff

end C41
