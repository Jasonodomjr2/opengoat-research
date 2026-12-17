import Mathlib.Data.Finset.Card
import Engine41
/-
  EngineSound41: soundness of the bit-mask refutation engine.  (Jasonodomjr2 / Claude.)

  `refute T pick fuel cand need base rest = true` implies that there is no *completion*:
  no set of `need` pairwise disjoint rows inside `cand`, followed by classes of sizes `rest`, each a set
  of pairwise disjoint rows that lie in `base` and meet every previously chosen row exactly once.
  "Disjoint" and "meet exactly once" are read off the table `T`.  The statement holds for every table,
  every branching rule `pick` and every amount of fuel.
-/
namespace C41
open Finset

/-- Row `i` belongs to the mask `m`. -/
def bits (m : Nat) (i : Nat) : Prop := m.testBit i = true

/-- The rows of `S` are pairwise disjoint (according to the table). -/
def Disj (T : Tab) (S : Finset Nat) : Prop :=
  ∀ r ∈ S, ∀ r' ∈ S, r ≠ r' → bits (T.row r).1 r'

/-- Row `i` meets every row of `S` exactly once (according to the table). -/
def Meets (T : Tab) (S : Finset Nat) (i : Nat) : Prop := ∀ r ∈ S, bits (T.row r).2 i

/-- The remaining classes can be chosen inside `Q`. -/
def SolRest (T : Tab) : List Nat → (Nat → Prop) → Prop
  | [], _ => True
  | n :: rest, Q => ∃ S : Finset Nat, S.card = n ∧ (∀ r ∈ S, Q r) ∧ Disj T S ∧
      SolRest T rest (fun i => Q i ∧ Meets T S i)

/-- A completion of the state: the current class still needs `need` rows from `P`; later classes
    are chosen inside `Q`. -/
def Sol (T : Tab) (rest : List Nat) (P : Nat → Prop) (need : Nat) (Q : Nat → Prop) : Prop :=
  ∃ S : Finset Nat, S.card = need ∧ (∀ r ∈ S, P r) ∧ Disj T S ∧
    SolRest T rest (fun i => Q i ∧ Meets T S i)

theorem SolRest.mono (T : Tab) : ∀ (rest : List Nat) (Q Q' : Nat → Prop),
    (∀ i, Q i → Q' i) → SolRest T rest Q → SolRest T rest Q'
  | [], _, _, _, _ => trivial
  | _ :: rest, _, _, hQ, ⟨S, hc, hS, hd, hr⟩ =>
      ⟨S, hc, fun r hr' => hQ r (hS r hr'), hd,
        SolRest.mono T rest _ _ (fun i hi => ⟨hQ i hi.1, hi.2⟩) hr⟩

theorem and_bits (a b i : Nat) : bits (Nat.land a b) i ↔ bits a i ∧ bits b i := by
  show (a &&& b).testBit i = true ↔ _
  rw [Nat.testBit_and]
  simp [bits]

theorem clr_bits (x w i : Nat) :
    bits (Nat.xor x (Nat.land x (Nat.pow 2 w))) i ↔ bits x i ∧ i ≠ w := by
  show (x ^^^ (x &&& 2 ^ w)).testBit i = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
  unfold bits
  by_cases h : w = i
  · subst h
    cases x.testBit w <;> simp
  · have h' : i ≠ w := fun e => h e.symm
    cases x.testBit i <;> simp [h, h']

/-- **Soundness of the engine.** -/
theorem refute_sound (T : Tab) (pick : Nat → Nat) : ∀ (fuel cand need base : Nat) (rest : List Nat),
    refute T pick fuel cand need base rest = true → ¬ Sol T rest (bits cand) need (bits base) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cand need base rest h
    simp [refute] at h
  | succ fuel ih =>
    intro cand need base rest h hs
    obtain ⟨S, hc, hS, hd, hrest⟩ := hs
    cases need with
    | zero =>
      have hSe : S = ∅ := Finset.card_eq_zero.mp hc
      subst hSe
      cases rest with
      | nil => simp [refute] at h
      | cons n rest' =>
        simp only [refute] at h
        have h' : SolRest T (n :: rest') (bits base) :=
          SolRest.mono T _ _ _ (fun i hi => hi.1) hrest
        exact ih _ _ _ _ h h'
    | succ need' =>
      cases cand with
      | zero =>
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨r, hr⟩ := hne
        have := hS r hr
        simp [bits] at this
      | succ c =>
        simp only [refute, force_eq, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        by_cases hwS : pick (c + 1) ∈ S
        · -- the picked row belongs to the completion: use the first branch
          refine ih _ _ _ _ h1 ⟨S.erase (pick (c + 1)), ?_, ?_, ?_, ?_⟩
          · rw [Finset.card_erase_of_mem hwS, hc]; rfl
          · intro r hr
            have hr' := Finset.mem_erase.mp hr
            exact (and_bits _ _ _).mpr
              ⟨(clr_bits _ _ _).mpr ⟨hS r hr'.2, hr'.1⟩, hd _ hwS r hr'.2 (fun e => hr'.1 e.symm)⟩
          · intro r hr r' hr' hne
            exact hd r (Finset.mem_of_mem_erase hr) r' (Finset.mem_of_mem_erase hr') hne
          · refine SolRest.mono T _ _ _ ?_ hrest
            intro i hi
            exact ⟨(and_bits _ _ _).mpr ⟨hi.1, hi.2 _ hwS⟩,
              fun r hr => hi.2 r (Finset.mem_of_mem_erase hr)⟩
        · -- the picked row is not used: the second branch still contains the completion
          refine ih _ _ _ _ h2 ⟨S, hc, ?_, hd, hrest⟩
          intro r hr
          exact (clr_bits _ _ _).mpr ⟨hS r hr, fun e => hwS (e ▸ hr)⟩

end C41
