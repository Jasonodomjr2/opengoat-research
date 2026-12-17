import EngineSound41
import TableCheck41
/-
  TableSpec41: what the table check means (obligation O1 of VERIFICATION_PLAN.md, proof part).
  (Jasonodomjr2 / Claude.)
-/
namespace C41

/-- `x` has exactly one bit set (tested as `x ≠ 0 ∧ x &&& (x-1) = 0`). -/
def Single (x : Nat) : Prop := x ≠ 0 ∧ x &&& (x - 1) = 0

theorem or_bits (a u i : Nat) : bits (Nat.lor a (Nat.pow 2 u)) i ↔ bits a i ∨ i = u := by
  show (a ||| 2 ^ u).testBit i = true ↔ _
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  unfold bits
  by_cases h : u = i
  · subst h; simp
  · have h' : i ≠ u := fun e => h e.symm
    simp [h, h']

theorem shift_ex (pu : Nat) (l : List Nat) (u i : Nat) (P : Nat → Prop) :
    (∃ k p, (pu :: l)[k]? = some p ∧ i = u + k ∧ P p) ↔
      ((i = u ∧ P pu) ∨ ∃ k p, l[k]? = some p ∧ i = (u + 1) + k ∧ P p) := by
  constructor
  · rintro ⟨k, p, hk, hi, hp⟩
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact Or.inl ⟨by omega, hp⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      exact Or.inr ⟨k, p, hk, by omega, hp⟩
  · rintro (⟨hi, hp⟩ | ⟨k, p, hk, hi, hp⟩)
    · exact ⟨0, pu, by simp, by omega, hp⟩
    · exact ⟨k + 1, p, by simp [hk], by omega, hp⟩

theorem calcRow_spec (pv : Nat) : ∀ (l : List Nat) (u a0 a1 i : Nat),
    (bits (calcRow pv l u a0 a1).1 i ↔
        bits a0 i ∨ ∃ k p, l[k]? = some p ∧ i = u + k ∧ p &&& pv = 0) ∧
    (bits (calcRow pv l u a0 a1).2 i ↔
        bits a1 i ∨ ∃ k p, l[k]? = some p ∧ i = u + k ∧ Single (p &&& pv))
  | [], u, a0, a1, i => by simp [calcRow]
  | pu :: l, u, a0, a1, i => by
    rw [shift_ex pu l u i (fun p => p &&& pv = 0), shift_ex pu l u i (fun p => Single (p &&& pv))]
    have key : ∀ x, Nat.land pu pv = x →
        ((bits (calcRow pv (pu :: l) u a0 a1).1 i ↔
            bits a0 i ∨ ((i = u ∧ x = 0) ∨ ∃ k p, l[k]? = some p ∧ i = (u + 1) + k ∧ p &&& pv = 0)) ∧
         (bits (calcRow pv (pu :: l) u a0 a1).2 i ↔
            bits a1 i ∨ ((i = u ∧ Single x) ∨ ∃ k p, l[k]? = some p ∧ i = (u + 1) + k ∧ Single (p &&& pv)))) := by
      intro x hx
      cases x with
      | zero =>
        have e : calcRow pv (pu :: l) u a0 a1 = calcRow pv l (u + 1) (Nat.lor a0 (Nat.pow 2 u)) a1 := by
          simp only [calcRow, force_eq, hx]
        rw [e]
        obtain ⟨ih0, ih1⟩ := calcRow_spec pv l (u + 1) (Nat.lor a0 (Nat.pow 2 u)) a1 i
        rw [ih0, ih1, or_bits]
        have hs : ¬ Single 0 := fun h => h.1 rfl
        constructor
        · constructor
          · rintro ((h | h) | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨h, rfl⟩)
            · exact Or.inr (Or.inr h)
          · rintro (h | ⟨h, _⟩ | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
        · constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · rintro (h | ⟨_, h⟩ | h)
            · exact Or.inl h
            · exact absurd h hs
            · exact Or.inr h
      | succ y =>
        by_cases hb : Nat.beq (Nat.land (y + 1) y) 0 = true
        · have e : calcRow pv (pu :: l) u a0 a1 = calcRow pv l (u + 1) a0 (Nat.lor a1 (Nat.pow 2 u)) := by
            simp only [calcRow, force_eq, hx, hb]; rfl
          rw [e]
          obtain ⟨ih0, ih1⟩ := calcRow_spec pv l (u + 1) a0 (Nat.lor a1 (Nat.pow 2 u)) i
          rw [ih0, ih1, or_bits]
          have hs : Single (y + 1) := ⟨Nat.succ_ne_zero y, Nat.eq_of_beq_eq_true hb⟩
          constructor
          · constructor
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
            · rintro (h | ⟨_, h⟩ | h)
              · exact Or.inl h
              · exact absurd h (Nat.succ_ne_zero y)
              · exact Or.inr h
          · constructor
            · rintro ((h | h) | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨h, hs⟩)
              · exact Or.inr (Or.inr h)
            · rintro (h | ⟨h, _⟩ | h)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
        · have hb' : Nat.beq (Nat.land (y + 1) y) 0 = false := by
            cases h : Nat.beq (Nat.land (y + 1) y) 0 with
            | true => exact absurd h hb
            | false => rfl
          have e : calcRow pv (pu :: l) u a0 a1 = calcRow pv l (u + 1) a0 a1 := by
            simp only [calcRow, force_eq, hx, hb']; rfl
          rw [e]
          obtain ⟨ih0, ih1⟩ := calcRow_spec pv l (u + 1) a0 a1 i
          rw [ih0, ih1]
          have hs : ¬ Single (y + 1) := fun h => by
            have : Nat.beq (Nat.land (y + 1) y) 0 = true := Nat.beq_eq_true_eq _ _ ▸ h.2
            exact hb this
          constructor
          · constructor
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
            · rintro (h | ⟨_, h⟩ | h)
              · exact Or.inl h
              · exact absurd h (Nat.succ_ne_zero y)
              · exact Or.inr h
          · constructor
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
            · rintro (h | ⟨_, h⟩ | h)
              · exact Or.inl h
              · exact absurd h hs
              · exact Or.inr h
    exact key (Nat.land pu pv) rfl


/-- Meaning of a successful row check, in terms of the list `PTS`. -/
theorem rowOK_spec {v : Nat} (h : rowOK v = true) (i : Nat) :
    (bits (rowOf v).1 i ↔ ∃ k p, PTS[k]? = some p ∧ i = 0 + k ∧ p &&& ptsOf v = 0) ∧
    (bits (rowOf v).2 i ↔ ∃ k p, PTS[k]? = some p ∧ i = 0 + k ∧ Single (p &&& ptsOf v)) := by
  unfold rowOK pairEq at h
  simp only [Bool.and_eq_true] at h
  have e1 := Nat.eq_of_beq_eq_true h.1
  have e2 := Nat.eq_of_beq_eq_true h.2
  obtain ⟨s0, s1⟩ := calcRow_spec (ptsOf v) PTS 0 0 0 i
  have z : ¬ bits 0 i := by simp [bits]
  rw [← e1, ← e2, s0, s1]
  exact ⟨⟨fun h => h.resolve_left z, Or.inr⟩, ⟨fun h => h.resolve_left z, Or.inr⟩⟩

/-- Meaning of the list check: entry `k` of the list is the point mask stored at leaf `s + k`. -/
theorem ptsListOK_spec : ∀ (l : List Nat) (s : Nat), ptsListOK l s = true →
    ∀ k p, l[k]? = some p → ptsOf (s + k) = p
  | [], _, _, k, p, hk => by simp at hk
  | q :: l, s, h, k, p, hk => by
    simp only [ptsListOK, force_eq, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact Nat.eq_of_beq_eq_true h.1
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      have := ptsListOK_spec l (s + 1) h.2 k p hk
      rw [show s + (k + 1) = s + 1 + k by omega]
      exact this

end C41
