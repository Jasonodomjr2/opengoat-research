import SingleBit41
/-
  Mask41: bit masks of sets of chart points — groundwork for the bridge (obligation O3).
  (Jasonodomjr2 / Claude.)

  `maskOf X` is the 34-bit mask of a set `X` of chart points.  Intersections become `&&&`, the empty
  set becomes `0`, and a one-point intersection becomes a `Single` mask, which is how the incidence
  relations of a packing turn into the mask relations of `five_pencil_chart`.
-/
namespace C41
open Finset

/-- Accumulate the bits of the points `0 .. n-1` that lie in `X`. -/
def maskAux (X : Finset (Fin 34)) : Nat → Nat → Nat
  | 0, acc => acc
  | p+1, acc => maskAux X p (if h : p < 34 then (if (⟨p, h⟩ : Fin 34) ∈ X then acc ||| 2 ^ p else acc) else acc)

/-- Bit mask of a set of chart points. -/
def maskOf (X : Finset (Fin 34)) : Nat := maskAux X 34 0

theorem maskAux_bits (X : Finset (Fin 34)) : ∀ (n acc i : Nat), n ≤ 34 →
    (bits (maskAux X n acc) i ↔ bits acc i ∨ ∃ p : Fin 34, p.val < n ∧ p ∈ X ∧ p.val = i)
  | 0, acc, i, _ => by simp [maskAux]
  | n+1, acc, i, hn => by
    have hlt : n < 34 := by omega
    rw [maskAux, maskAux_bits X n _ i (by omega)]
    simp only [hlt, dite_true]
    by_cases hmem : (⟨n, hlt⟩ : Fin 34) ∈ X
    · simp only [hmem, ite_true]
      have ob : bits (acc ||| 2 ^ n) i ↔ bits acc i ∨ i = n := or_bits acc n i
      rw [ob]
      constructor
      · rintro ((h | h) | ⟨p, hp, hX, hi⟩)
        · exact Or.inl h
        · exact Or.inr ⟨⟨n, hlt⟩, by simp, hmem, h.symm⟩
        · exact Or.inr ⟨p, by omega, hX, hi⟩
      · rintro (h | ⟨p, hp, hX, hi⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hpn : p.val = n
          · exact Or.inl (Or.inr (by omega))
          · exact Or.inr ⟨p, by omega, hX, hi⟩
    · simp only [hmem, ite_false]
      constructor
      · rintro (h | ⟨p, hp, hX, hi⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p, by omega, hX, hi⟩
      · rintro (h | ⟨p, hp, hX, hi⟩)
        · exact Or.inl h
        · by_cases hpn : p.val = n
          · exact absurd (by rw [show p = ⟨n, hlt⟩ from Fin.ext hpn] at hX; exact hX) hmem
          · exact Or.inr ⟨p, by omega, hX, hi⟩

theorem maskOf_bits (X : Finset (Fin 34)) (i : Nat) :
    bits (maskOf X) i ↔ ∃ p : Fin 34, p ∈ X ∧ p.val = i := by
  unfold maskOf
  rw [maskAux_bits X 34 0 i (Nat.le_refl 34)]
  constructor
  · rintro (h | ⟨p, _, hX, hi⟩)
    · simp [bits] at h
    · exact ⟨p, hX, hi⟩
  · rintro ⟨p, hX, hi⟩
    exact Or.inr ⟨p, p.isLt, hX, hi⟩

theorem eq_of_bits {a b : Nat} (h : ∀ i, bits a i ↔ bits b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have := h i
  unfold bits at this
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

/-- Intersection of point sets is `&&&` of masks. -/
theorem maskOf_inter (X Y : Finset (Fin 34)) : maskOf X &&& maskOf Y = maskOf (X ∩ Y) := by
  apply eq_of_bits
  intro i
  have ab : bits (maskOf X &&& maskOf Y) i ↔ bits (maskOf X) i ∧ bits (maskOf Y) i := and_bits _ _ _
  rw [ab, maskOf_bits, maskOf_bits, maskOf_bits]
  constructor
  · rintro ⟨⟨p, hp, hi⟩, ⟨q, hq, hj⟩⟩
    have e : p = q := Fin.ext (hi.trans hj.symm)
    subst e
    exact ⟨p, Finset.mem_inter.mpr ⟨hp, hq⟩, hi⟩
  · rintro ⟨p, hp, hi⟩
    have h2 := Finset.mem_inter.mp hp
    exact ⟨⟨p, h2.1, hi⟩, ⟨p, h2.2, hi⟩⟩

theorem maskOf_empty : maskOf (∅ : Finset (Fin 34)) = 0 := by
  apply eq_of_bits
  intro i
  rw [maskOf_bits]
  constructor
  · rintro ⟨p, hp, _⟩
    exact absurd hp (Finset.notMem_empty p)
  · intro h
    simp [bits] at h

theorem maskOf_singleton (p : Fin 34) : maskOf {p} = 2 ^ p.val := by
  apply eq_of_bits
  intro i
  rw [maskOf_bits]
  unfold bits
  rw [Nat.testBit_two_pow]
  simp only [Finset.mem_singleton, decide_eq_true_eq]
  constructor
  · rintro ⟨q, rfl, hi⟩
    exact hi
  · intro h
    exact ⟨p, rfl, h⟩

/-- Disjoint point sets have masks with no common bit. -/
theorem maskOf_disjoint {X Y : Finset (Fin 34)} (h : X ∩ Y = ∅) : maskOf X &&& maskOf Y = 0 := by
  rw [maskOf_inter, h, maskOf_empty]

/-- Point sets with exactly one common point have masks whose `&&&` is a single bit. -/
theorem maskOf_single {X Y : Finset (Fin 34)} (h : (X ∩ Y).card = 1) :
    Single (maskOf X &&& maskOf Y) := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  rw [maskOf_inter, hp, maskOf_singleton]
  exact (single_iff _).mpr ⟨_, rfl⟩

#print axioms maskOf_single
#print axioms maskOf_disjoint

end C41
