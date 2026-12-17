import Mathlib.Data.Finset.Card
import EngineSound41
import SingleBit41
/-
  BitsLemmas41: general lemmas on bit masks used by the soundness proofs.  (Jasonodomjr2 / Claude.)
-/
namespace C41

theorem eq_of_bits' {a b : Nat} (h : ∀ i, bits a i ↔ bits b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have := h i
  unfold bits at this
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem bits_zero (i : Nat) : ¬ bits 0 i := by simp [bits]

theorem ne_zero_of_bits {a i : Nat} (h : bits a i) : a ≠ 0 := by
  rintro rfl
  exact bits_zero i h

theorem exists_bits_of_ne_zero {a : Nat} (h : a ≠ 0) : ∃ i, bits a i :=
  Nat.exists_testBit_of_ne_zero h

theorem bits_lt_of_lt {a n i : Nat} (ha : a < 2 ^ n) (h : bits a i) : i < n := by
  by_contra hn
  have hle : n ≤ i := Nat.le_of_not_lt hn
  have : a < 2 ^ i := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle)
  have := Nat.testBit_lt_two_pow this
  unfold bits at h
  rw [this] at h
  exact Bool.noConfusion h

theorem land_bits (a b i : Nat) : bits (a &&& b) i ↔ bits a i ∧ bits b i := and_bits a b i

theorem lor_bits (a b i : Nat) : bits (Nat.lor a b) i ↔ bits a i ∨ bits b i := by
  show (a ||| b).testBit i = true ↔ _
  rw [Nat.testBit_or]
  simp [bits]

/-- `x` without the bits of `h`. -/
theorem andNot_bits (x h i : Nat) : bits (Nat.xor x (Nat.land x h)) i ↔ bits x i ∧ ¬ bits h i := by
  show (x ^^^ (x &&& h)).testBit i = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and]
  unfold bits
  cases x.testBit i <;> cases h.testBit i <;> simp

theorem two_pow_bits (p i : Nat) : bits (2 ^ p) i ↔ i = p := by
  unfold bits
  rw [Nat.testBit_two_pow]
  constructor
  · intro h; have : p = i := by simpa using h
    exact this.symm
  · intro h; simp [h]

theorem and_pow_ne_zero (a x : Nat) : a &&& 2 ^ x ≠ 0 ↔ bits a x := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_bits_of_ne_zero h
    have := (land_bits _ _ _).mp hi
    have e := (two_pow_bits x i).mp this.2
    exact e ▸ this.1
  · intro h
    exact ne_zero_of_bits ((land_bits a (2 ^ x) x).mpr ⟨h, (two_pow_bits x x).mpr rfl⟩)

/-- Zero or a single bit: at most one bit. -/
theorem atMostOne_iff (x : Nat) : (x = 0 ∨ Single x) ↔ ∀ i j, bits x i → bits x j → i = j := by
  constructor
  · rintro (rfl | hs) i j hi hj
    · exact absurd hi (bits_zero i)
    · obtain ⟨p, rfl⟩ := (single_iff x).mp hs
      rw [(two_pow_bits p i).mp hi, (two_pow_bits p j).mp hj]
  · intro h
    by_cases h0 : x = 0
    · exact Or.inl h0
    · right
      obtain ⟨p, hp⟩ := exists_bits_of_ne_zero h0
      refine (single_iff x).mpr ⟨p, eq_of_bits' fun i => ?_⟩
      rw [two_pow_bits]
      constructor
      · intro hi; exact h i p hi hp
      · rintro rfl; exact hp

theorem bit_test (p t : Nat) : bits p t ↔ (Nat.shiftRight p t) % 2 = 1 := by
  show p.testBit t = true ↔ (p >>> t) % 2 = 1
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  simp

end C41
