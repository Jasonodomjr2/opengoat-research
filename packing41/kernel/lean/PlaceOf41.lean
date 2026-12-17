import DelSound41
/-
  PlaceOf41: how to exhibit `Placeable` from a list of deleted blocks with pairwise conditions, and
  what the engine's `missCount` counts.  (Jasonodomjr2 / Claude.)
-/
namespace C41
open Finset

theorem mem_ownOf_addTo : ∀ (classes : List (List Row3)) (k k' : Nat) (x r : Row3),
    r ∈ ownOf (addTo classes k x) k' → r ∈ ownOf classes k' ∨ (r = x ∧ k' = k)
  | [], 0, 0, x, r, h => by
    simp only [addTo, ownOf, List.mem_singleton] at h
    exact Or.inr ⟨h, rfl⟩
  | [], 0, n+1, x, r, h => by simp [addTo, ownOf] at h
  | [], k+1, 0, x, r, h => by simp [addTo, ownOf] at h
  | [], k+1, n+1, x, r, h => by
    simp only [addTo, ownOf] at h
    rcases mem_ownOf_addTo [] k n x r h with h | ⟨h1, h2⟩
    · simp [ownOf] at h
    · exact Or.inr ⟨h1, by omega⟩
  | c :: l, 0, 0, x, r, h => by
    simp only [addTo, ownOf, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inr ⟨h, rfl⟩
    · exact Or.inl (by simpa [ownOf] using h)
  | c :: l, 0, n+1, x, r, h => by
    simp only [addTo, ownOf] at h
    exact Or.inl (by simpa [ownOf] using h)
  | c :: l, k+1, 0, x, r, h => by
    simp only [addTo, ownOf] at h
    exact Or.inl (by simpa [ownOf] using h)
  | c :: l, k+1, n+1, x, r, h => by
    simp only [addTo, ownOf] at h
    rcases mem_ownOf_addTo l k n x r h with h | ⟨h1, h2⟩
    · exact Or.inl (by simpa [ownOf] using h)
    · exact Or.inr ⟨h1, by omega⟩

theorem mem_othersOf_addTo : ∀ (classes : List (List Row3)) (k i k' : Nat) (x r : Row3),
    r ∈ othersOf (addTo classes k x) i k' → r ∈ othersOf classes i k' ∨ (r = x ∧ i + k ≠ k')
  | [], 0, i, k', x, r, h => by
    simp only [addTo, othersOf] at h
    cases hb : Nat.beq i k' with
    | true =>
      rw [hb] at h
      exact Or.inl (by simpa [othersOf] using h)
    | false =>
      rw [hb] at h
      simp only [Bool.cond_false, List.singleton_append, List.mem_cons] at h
      rcases h with h | h
      · exact Or.inr ⟨h, by have := Nat.ne_of_beq_eq_false hb; omega⟩
      · exact Or.inl (by simpa [othersOf] using h)
  | [], k+1, i, k', x, r, h => by
    simp only [addTo] at h
    rw [othersOf] at h
    have h' : r ∈ othersOf (addTo [] k x) (Nat.succ i) k' := by
      cases hb : Nat.beq i k' with
      | true => rw [hb] at h; simpa using h
      | false => rw [hb] at h; simpa using h
    rcases mem_othersOf_addTo [] k (i + 1) k' x r h' with h | ⟨h1, h2⟩
    · exact Or.inl (by simpa [othersOf] using h)
    · exact Or.inr ⟨h1, by omega⟩
  | c :: l, 0, i, k', x, r, h => by
    simp only [addTo] at h
    rw [othersOf] at h
    rw [othersOf]
    cases hb : Nat.beq i k' with
    | true =>
      rw [hb] at h
      exact Or.inl (by simpa using h)
    | false =>
      rw [hb] at h
      simp only [Bool.cond_false, List.cons_append, List.mem_cons, List.mem_append] at h ⊢
      rcases h with h | h | h
      · exact Or.inr ⟨h, by have := Nat.ne_of_beq_eq_false hb; omega⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
  | c :: l, k+1, i, k', x, r, h => by
    simp only [addTo] at h
    rw [othersOf] at h
    rw [othersOf]
    cases hb : Nat.beq i k' with
    | true =>
      rw [hb] at h
      simp only [Bool.cond_true] at h ⊢
      rcases mem_othersOf_addTo l k (i + 1) k' x r h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, by omega⟩
    | false =>
      rw [hb] at h
      simp only [Bool.cond_false, List.mem_append] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · rcases mem_othersOf_addTo l k (i + 1) k' x r h with h | ⟨h1, h2⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨h1, by omega⟩

/-- Deleted blocks `(class, mask)` in the order of the slots, with pairwise conditions, are placeable. -/
theorem placeable_of (core : List (List Row3)) : ∀ (pend : List (Nat × Nat))
    (classes : List (List Row3)) (budget : Nat),
    (∀ a ∈ pend, (∀ i, bits a.2 i → i < 34) ∧ Card6 a.2) →
    (∀ a ∈ pend, ∀ r ∈ ownOf classes a.1, a.2 &&& r.1 = 0) →
    (∀ a ∈ pend, ∀ r ∈ othersOf classes 0 a.1, a.2 &&& r.1 = 0 ∨ Single (a.2 &&& r.1)) →
    pend.Pairwise (fun a b => (a.1 = b.1 → a.2 &&& b.2 = 0) ∧
      (a.1 ≠ b.1 → (a.2 &&& b.2 = 0 ∨ Single (a.2 &&& b.2)))) →
    (∀ a ∈ pend, 1 ≤ missCount a.2 (othersOf core 0 a.1) 0) →
    (pend.map fun a => missCount a.2 (othersOf core 0 a.1) 0).sum ≤ budget →
    Placeable core (pend.map Prod.fst) classes budget
  | [], _, _, _, _, _, _, _, _ => trivial
  | (k, T) :: pend, classes, budget, h1, h2, h3, h4, h5, h6 => by
    have hp := List.pairwise_cons.mp h4
    simp only [List.map_cons, List.sum_cons] at h6
    have h5' : 1 ≤ missCount T (othersOf core 0 k) 0 := h5 _ List.mem_cons_self
    have h6' : missCount T (othersOf core 0 k) 0 +
        (pend.map fun a => missCount a.2 (othersOf core 0 a.1) 0).sum ≤ budget := h6
    show Placeable core (k :: pend.map Prod.fst) classes budget
    refine ⟨T, (h1 _ List.mem_cons_self).1, (h1 _ List.mem_cons_self).2, h2 _ List.mem_cons_self,
      h3 _ List.mem_cons_self, h5', by omega, ?_⟩
    refine placeable_of core pend _ _ (fun a ha => h1 a (List.mem_cons_of_mem _ ha)) ?_ ?_ hp.2
      (fun a ha => h5 a (List.mem_cons_of_mem _ ha)) (by omega)
    · intro a ha r hr
      rcases mem_ownOf_addTo classes k a.1 (row3 T) r hr with hr | ⟨rfl, hk⟩
      · exact h2 a (List.mem_cons_of_mem _ ha) r hr
      · have := (hp.1 a ha).1 hk.symm
        show a.2 &&& T = 0
        rw [Nat.and_comm]; exact this
    · intro a ha r hr
      rcases mem_othersOf_addTo classes k 0 a.1 (row3 T) r hr with hr | ⟨rfl, hk⟩
      · exact h3 a (List.mem_cons_of_mem _ ha) r hr
      · have := (hp.1 a ha).2 (by simpa using hk)
        show a.2 &&& T = 0 ∨ Single (a.2 &&& T)
        rw [Nat.and_comm]; exact this

/-! ### what `missCount` counts -/

theorem missCount_add (pm : Nat) : ∀ (l : List Row3) (n : Nat), missCount pm l n = n + missCount pm l 0
  | [], n => by simp [missCount]
  | (q, a, b) :: l, n => by
    rw [missCount, missCount]
    cases Nat.beq (Nat.land pm q) 0 with
    | true =>
      simp only [Bool.cond_true]
      rw [missCount_add pm l (Nat.succ n), missCount_add pm l (Nat.succ 0)]
      omega
    | false =>
      simp only [Bool.cond_false]
      exact missCount_add pm l n

theorem missCount_append (pm : Nat) : ∀ (l1 l2 : List Row3) (n : Nat),
    missCount pm (l1 ++ l2) n = missCount pm l2 (missCount pm l1 n)
  | [], l2, n => by simp [missCount]
  | (q, a, b) :: l1, l2, n => by
    rw [List.cons_append, missCount, missCount]
    cases Nat.beq (Nat.land pm q) 0 with
    | true => simp only [Bool.cond_true]; exact missCount_append pm l1 l2 _
    | false => simp only [Bool.cond_false]; exact missCount_append pm l1 l2 _

theorem missCount_app0 (pm : Nat) (l1 l2 : List Row3) :
    missCount pm (l1 ++ l2) 0 = missCount pm l1 0 + missCount pm l2 0 := by
  rw [missCount_append, missCount_add]

theorem missCount_map {α : Type} (pm : Nat) (f : α → Row3) : ∀ (l : List α) (n : Nat),
    missCount pm (l.map f) n = n + (l.filter fun a => decide (pm &&& (f a).1 = 0)).length
  | [], n => by simp [missCount]
  | a :: l, n => by
    rw [List.map_cons]
    rcases hfa : f a with ⟨q, x, y⟩
    rw [missCount, List.filter_cons]
    cases hz : Nat.beq (Nat.land pm q) 0 with
    | true =>
      have hz' : pm &&& q = 0 := Nat.eq_of_beq_eq_true hz
      simp only [Bool.cond_true, hfa, hz', decide_true, ite_true, List.length_cons]
      rw [missCount_map pm f l]
      omega
    | false =>
      have hz' : pm &&& q ≠ 0 := Nat.ne_of_beq_eq_false hz
      simp only [Bool.cond_false, hfa, hz', decide_false, Bool.false_eq_true, ite_false]
      exact missCount_map pm f l n

theorem missCount_reverse (pm : Nat) : ∀ (l : List Row3), missCount pm l.reverse 0 = missCount pm l 0
  | [] => rfl
  | r :: l => by
    rw [List.reverse_cons, missCount_app0, missCount_reverse pm l]
    have : r :: l = [r] ++ l := rfl
    rw [this, missCount_app0]
    omega

/-- The engine's count over a class of catalogue rows. -/
theorem missCount_clsOf (T : Nat) (l : List Nat) (hl : l.Nodup) :
    missCount T (clsOf l) 0 = (l.toFinset.filter fun r => T &&& ptsOf r = 0).card := by
  unfold clsOf
  rw [missCount_reverse, missCount_map, Nat.zero_add]
  have h1 : (l.filter fun a => decide (T &&& (row3 (ptsOf a)).1 = 0)).Nodup := hl.filter _
  rw [← List.toFinset_card_of_nodup h1, List.toFinset_filter]
  congr 1

/-- The engine's count over the grid rows. -/
theorem missCount_grid (T : Nat) :
    missCount T GRIDR 0 = (GRIDM.filter fun g => decide (T &&& g = 0)).length := by
  rw [GRIDR_eq, missCount_map, Nat.zero_add]

end C41
