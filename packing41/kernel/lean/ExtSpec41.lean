import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import BitsLemmas41
import ExtCheck41
/-
  ExtSpec41: what the tests of ExtCheck41 mean.  (Jasonodomjr2 / Claude.)
-/
namespace C41
open Finset

theorem inX_spec {m : Nat} (h : inX m = true) : ∃ t, t < NX ∧ extPts t = m := by
  unfold inX at h
  simp only [force_eq, Bool.and_eq_true] at h
  exact ⟨_, by simpa using h.1, Nat.eq_of_beq_eq_true h.2⟩

theorem gridOK_of (m : Nat) : ∀ gs : List Nat, (∀ g ∈ gs, m &&& g = 0 ∨ Single (m &&& g)) → gridOK m gs = true
  | [], _ => rfl
  | g :: gs, h => by
    simp only [gridOK, force_eq, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨?_, gridOK_of m gs fun g' hg' => h g' (List.mem_cons_of_mem _ hg')⟩
    rcases h g List.mem_cons_self with h0 | hs
    · left
      show Nat.beq (m &&& g) 0 = true
      rw [h0]; rfl
    · right
      have : Nat.land (m &&& g) (Nat.pred (m &&& g)) = 0 := hs.2
      show Nat.beq (Nat.land (m &&& g) (Nat.pred (m &&& g))) 0 = true
      rw [this]; rfl

/-- **The enumeration is exhaustive.** -/
theorem dfs_sound (T : Nat) (hb : ∀ i, bits T i → i < 34)
    (hg : ∀ g ∈ GRIDM, T &&& g = 0 ∨ Single (T &&& g)) :
    ∀ (n x tm need : Nat), x + n = 34 → dfs n x tm need = true →
      (∀ i, i < x → (bits T i ↔ bits tm i)) → (∀ i, bits tm i → i < x) →
      ((Finset.range 34).filter (fun i => x ≤ i ∧ T.testBit i = true)).card = need →
      ∃ t, t < NX ∧ extPts t = T := by
  intro n
  induction n with
  | zero =>
    intro x tm need hx h hag hbd hcard
    cases need with
    | zero =>
      rw [dfs] at h
      have hT : T = tm := by
        apply eq_of_bits'
        intro i
        by_cases hi : i < x
        · exact hag i hi
        · constructor
          · intro hTi
            have : i < 34 := hb i hTi
            omega
          · intro hti
            exact absurd (hbd i hti) hi
      subst hT
      have hgo : gridOK T GRIDM = true := gridOK_of T GRIDM hg
      unfold leafOK at h
      rw [hgo] at h
      exact inX_spec (by simpa using h)
    | succ need =>
      exfalso
      have he : (Finset.range 34).filter (fun i => x ≤ i ∧ T.testBit i = true) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i hi
        have := Finset.mem_range.mp hi
        omega
      rw [he] at hcard
      simp at hcard
  | succ n ih =>
    intro x tm need hx h hag hbd hcard
    cases need with
    | zero =>
      rw [dfs] at h
      have hempty : ∀ i, i < 34 → x ≤ i → ¬ bits T i := by
        intro i hi hxi hTi
        have hmem : i ∈ (Finset.range 34).filter (fun i => x ≤ i ∧ T.testBit i = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hxi, hTi⟩
        rw [Finset.card_eq_zero.mp hcard] at hmem
        exact absurd hmem (Finset.notMem_empty i)
      have hT : T = tm := by
        apply eq_of_bits'
        intro i
        by_cases hi : i < x
        · exact hag i hi
        · constructor
          · intro hTi
            exact absurd hTi (hempty i (hb i hTi) (Nat.le_of_not_lt hi))
          · intro hti
            exact absurd (hbd i hti) hi
      subst hT
      have hgo : gridOK T GRIDM = true := gridOK_of T GRIDM hg
      unfold leafOK at h
      rw [hgo] at h
      exact inX_spec (by simpa using h)
    | succ need =>
      simp only [dfs, force_eq, Bool.and_eq_true] at h
      by_cases hTx : bits T x
      · -- the point x belongs to T
        refine ih (x + 1) (Nat.lor tm (Nat.pow 2 x)) need (by omega) h.1 ?_ ?_ ?_
        · intro i hi
          rw [or_bits]
          by_cases hix : i = x
          · subst hix; exact ⟨fun _ => Or.inr rfl, fun _ => hTx⟩
          · have := hag i (by omega)
            constructor
            · intro hTi; exact Or.inl (this.mp hTi)
            · rintro (hti | he)
              · exact this.mpr hti
              · exact absurd he hix
        · intro i hi
          rcases (or_bits _ _ _).mp hi with hti | he
          · have := hbd i hti; omega
          · omega
        · have hmem : x ∈ (Finset.range 34).filter (fun i => x ≤ i ∧ T.testBit i = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl, hTx⟩
          have he : (Finset.range 34).filter (fun i => x + 1 ≤ i ∧ T.testBit i = true) =
              ((Finset.range 34).filter (fun i => x ≤ i ∧ T.testBit i = true)).erase x := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
            constructor
            · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, by omega, h3⟩
            · rintro ⟨h0, h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
          rw [he, Finset.card_erase_of_mem hmem, hcard]
          rfl
      · -- the point x does not belong to T
        refine ih (x + 1) tm (need + 1) (by omega) h.2 ?_ ?_ ?_
        · intro i hi
          by_cases hix : i = x
          · subst hix
            exact ⟨fun hTi => absurd hTi hTx, fun hti => by have := hbd i hti; omega⟩
          · exact hag i (by omega)
        · intro i hi
          have := hbd i hi; omega
        · have he : (Finset.range 34).filter (fun i => x + 1 ≤ i ∧ T.testBit i = true) =
              (Finset.range 34).filter (fun i => x ≤ i ∧ T.testBit i = true) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
            · rintro ⟨h1, h2, h3⟩
              refine ⟨h1, ?_, h3⟩
              by_contra hlt
              have : i = x := by omega
              subst this
              exact hTx h3
          rw [he, hcard]

theorem xptRow_spec (pm t : Nat) : ∀ l : List (Nat × Nat), xptRow pm t l = true →
    ∀ bp ∈ l, (bits bp.2 t ↔ pm &&& bp.1 ≠ 0)
  | [], _, bp, hbp => by cases hbp
  | (b, p) :: l, h, bp, hbp => by
    simp only [xptRow, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hbp with rfl | hbp
    · have h1 := Nat.eq_of_beq_eq_true h.1
      show bits p t ↔ pm &&& b ≠ 0
      rw [bit_test]
      cases hz : Nat.beq (Nat.land pm b) 0 with
      | true =>
        have hz' : pm &&& b = 0 := Nat.eq_of_beq_eq_true hz
        rw [hz] at h1
        simp only [Bool.cond_true] at h1
        have h1' : Nat.shiftRight p t % 2 = 0 := h1
        constructor
        · intro h2; omega
        · intro h2; exact absurd hz' h2
      | false =>
        have hz' : pm &&& b ≠ 0 := fun e => by
          have : Nat.beq (Nat.land pm b) 0 = true := by
            show Nat.beq (pm &&& b) 0 = true
            rw [e]; rfl
          rw [this] at hz
          exact Bool.noConfusion hz
        rw [hz] at h1
        simp only [Bool.cond_false] at h1
        have h1' : Nat.shiftRight p t % 2 = 1 := h1
        exact ⟨fun _ => hz', fun _ => h1'⟩
    · exact xptRow_spec pm t l h.2 bp hbp

theorem tCheck_spec {t : Nat} (h : tCheck t = true) :
    extPts t < 2 ^ 34 ∧ ∀ bp ∈ XPTL, (bits bp.2 t ↔ extPts t &&& bp.1 ≠ 0) := by
  unfold tCheck at h
  simp only [force_eq, Bool.and_eq_true] at h
  refine ⟨?_, xptRow_spec _ _ _ h.2⟩
  have : extPts t < 17179869184 := by simpa using h.1
  have e : (2 : Nat) ^ 34 = 17179869184 := by decide
  rw [e]
  exact this

end C41
