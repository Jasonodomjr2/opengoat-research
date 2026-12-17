import T5Cover41
import SingleBit41
/-
  PermMask41: a map of catalogue indices that is induced by an injective map of the 34 chart points
  preserves the two table relations.  (Jasonodomjr2 / Claude.)  Groundwork for obligation O4.
-/
namespace C41

/-- Image of a point mask under a point map (points `0 .. n-1` processed, accumulator `acc`). -/
def permMaskAux (σ : Nat → Nat) (m : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | p+1, acc => permMaskAux σ m p (bif m.testBit p then acc ||| 2 ^ σ p else acc)

/-- Image of a 34-bit point mask under the point map `σ`. -/
def permMask (σ : Nat → Nat) (m : Nat) : Nat := permMaskAux σ m 34 0

theorem permMaskAux_bits (σ : Nat → Nat) (m : Nat) : ∀ (n acc q : Nat),
    bits (permMaskAux σ m n acc) q ↔ bits acc q ∨ ∃ p, p < n ∧ bits m p ∧ σ p = q
  | 0, acc, q => by simp [permMaskAux]
  | n+1, acc, q => by
    rw [permMaskAux, permMaskAux_bits σ m n]
    cases hb : m.testBit n with
    | false =>
      simp only [Bool.cond_false]
      constructor
      · rintro (h | ⟨p, hp, hm, hs⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p, by omega, hm, hs⟩
      · rintro (h | ⟨p, hp, hm, hs⟩)
        · exact Or.inl h
        · by_cases hpn : p = n
          · subst hpn; unfold bits at hm; rw [hb] at hm; exact absurd hm Bool.false_ne_true
          · exact Or.inr ⟨p, by omega, hm, hs⟩
    | true =>
      simp only [Bool.cond_true]
      have ob : bits (acc ||| 2 ^ σ n) q ↔ bits acc q ∨ q = σ n := or_bits acc (σ n) q
      rw [ob]
      constructor
      · rintro ((h | h) | ⟨p, hp, hm, hs⟩)
        · exact Or.inl h
        · exact Or.inr ⟨n, by omega, hb, h.symm⟩
        · exact Or.inr ⟨p, by omega, hm, hs⟩
      · rintro (h | ⟨p, hp, hm, hs⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hpn : p = n
          · subst hpn; exact Or.inl (Or.inr hs.symm)
          · exact Or.inr ⟨p, by omega, hm, hs⟩

theorem permMask_bits (σ : Nat → Nat) (m q : Nat) :
    bits (permMask σ m) q ↔ ∃ p, p < 34 ∧ bits m p ∧ σ p = q := by
  unfold permMask
  rw [permMaskAux_bits]
  constructor
  · rintro (h | h)
    · simp [bits] at h
    · exact h
  · exact Or.inr

theorem permMask_zero (σ : Nat → Nat) : permMask σ 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  have h := permMask_bits σ 0 q
  cases hb : (permMask σ 0).testBit q with
  | false => simp
  | true =>
    obtain ⟨p, _, hm, _⟩ := h.mp hb
    simp [bits] at hm

theorem permMask_and (σ : Nat → Nat) (hσ : ∀ p p', p < 34 → p' < 34 → σ p = σ p' → p = p')
    (a b : Nat) : permMask σ a &&& permMask σ b = permMask σ (a &&& b) := by
  apply Nat.eq_of_testBit_eq
  intro q
  have key : bits (permMask σ a &&& permMask σ b) q ↔ bits (permMask σ (a &&& b)) q := by
    have ab : ∀ x y i : Nat, bits (x &&& y) i ↔ bits x i ∧ bits y i := and_bits
    rw [ab, permMask_bits, permMask_bits, permMask_bits]
    constructor
    · rintro ⟨⟨p, hp, ha, hs⟩, ⟨p', hp', hb, hs'⟩⟩
      have e : p = p' := hσ p p' hp hp' (hs.trans hs'.symm)
      subst e
      exact ⟨p, hp, (ab a b p).mpr ⟨ha, hb⟩, hs⟩
    · rintro ⟨p, hp, hab, hs⟩
      have h2 := (ab a b p).mp hab
      exact ⟨⟨p, hp, h2.1, hs⟩, ⟨p, hp, h2.2, hs⟩⟩
  unfold bits at key
  cases h1 : (permMask σ a &&& permMask σ b).testBit q <;> cases h2 : (permMask σ (a &&& b)).testBit q <;>
    simp_all

theorem permMask_two_pow (σ : Nat → Nat) (p : Nat) (hp : p < 34) : permMask σ (2 ^ p) = 2 ^ σ p := by
  apply Nat.eq_of_testBit_eq
  intro q
  have key : bits (permMask σ (2 ^ p)) q ↔ bits (2 ^ σ p) q := by
    rw [permMask_bits]
    unfold bits
    simp only [Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro ⟨p', _, hpp, hs⟩
      rw [hpp]; exact hs
    · intro h
      exact ⟨p, hp, rfl, h⟩
  unfold bits at key
  cases h1 : (permMask σ (2 ^ p)).testBit q <;> cases h2 : (2 ^ σ p).testBit q <;> simp_all

/-- An index map induced by an injective point map is relation-preserving. -/
theorem tabHom_of_points (π σ : Nat → Nat)
    (hlt : ∀ v, v < 1944 → π v < 1944)
    (hσ : ∀ p p', p < 34 → p' < 34 → σ p = σ p' → p = p')
    (hpts : ∀ v, v < 1944 → ptsOf (π v) = permMask σ (ptsOf v))
    (hbound : ∀ v, v < 1944 → ptsOf v < 2 ^ 34) : TabHom π where
  lt := hlt
  disj := by
    intro u v hu hv h
    have h0 := (table_spec u v hu hv).1.mp h
    refine (table_spec (π u) (π v) (hlt u hu) (hlt v hv)).1.mpr ?_
    rw [hpts u hu, hpts v hv, permMask_and σ hσ, h0, permMask_zero]
  meet := by
    intro u v hu hv h
    have h1 := (table_spec u v hu hv).2.mp h
    refine (table_spec (π u) (π v) (hlt u hu) (hlt v hv)).2.mpr ?_
    obtain ⟨p, hp⟩ := (single_iff _).mp h1
    have hlt34 : p < 34 := by
      have hle : ptsOf u &&& ptsOf v ≤ ptsOf u := Nat.and_le_left
      have hb := hbound u hu
      rw [hp] at hle
      exact (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt hle hb)
    rw [hpts u hu, hpts v hv, permMask_and σ hσ, hp, permMask_two_pow σ p hlt34]
    exact (single_iff _).mpr ⟨_, rfl⟩

#print axioms tabHom_of_points

end C41
