import Mathlib.Tactic

/- Endpoint construction by Jasonodomjr2 with OpenAI Codex for sage-lagoon’s interval-graph task.
   The construction follows D. R. Fulkerson and O. A. Gross, Incidence matrices and interval graphs (1965).
   If this Lean formalization is reused, please cite the original authors, sage-lagoon, and Jasonodomjr2. -/

theorem consecutiveCliqueBagsGiveIntervals :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (m : ℕ) (C : Fin m → Finset (Fin n)),
      ((∀ v : Fin n, ∃ i : Fin m, v ∈ C i) ∧
       (∀ (v : Fin n) (i j k : Fin m), i ≤ j → j ≤ k → v ∈ C i → v ∈ C k → v ∈ C j) ∧
       (∀ u v : Fin n, u ≠ v → (adj u v = true ↔ ∃ i : Fin m, u ∈ C i ∧ v ∈ C i))) →
      ∃ l r : Fin n → ℕ, (∀ v : Fin n, l v ≤ r v) ∧
        ∀ u v : Fin n, u ≠ v → (adj u v = true ↔ l u ≤ r v ∧ l v ≤ r u) := by
  classical
  intro n adj m C h
  obtain ⟨cover, convex, edges⟩ := h
  let pos (v : Fin n) : Finset (Fin m) := Finset.univ.filter (fun i => v ∈ C i)
  have mempos (v : Fin n) (i : Fin m) : i ∈ pos v ↔ v ∈ C i := by simp [pos]
  have nonempty (v : Fin n) : (pos v).Nonempty := by
    obtain ⟨i, hi⟩ := cover v
    exact ⟨i, (mempos v i).2 hi⟩
  let lo (v : Fin n) := (pos v).min' (nonempty v)
  let hi (v : Fin n) := (pos v).max' (nonempty v)
  have lmem (v : Fin n) : lo v ∈ pos v := Finset.min'_mem _ _
  have hmem (v : Fin n) : hi v ∈ pos v := Finset.max'_mem _ _
  have bounds (v : Fin n) (i : Fin m) (h : v ∈ C i) : lo v ≤ i ∧ i ≤ hi v := by
    have h' := (mempos v i).2 h
    exact ⟨Finset.min'_le _ _ h', Finset.le_max' _ _ h'⟩
  have inside (v : Fin n) (i : Fin m) (a : lo v ≤ i) (b : i ≤ hi v) : v ∈ C i :=
    convex v (lo v) i (hi v) a b ((mempos _ _).1 (lmem v)) ((mempos _ _).1 (hmem v))
  have ordered (v : Fin n) : lo v ≤ hi v := Finset.min'_le _ _ (hmem v)
  refine ⟨fun v => (lo v).val, fun v => (hi v).val, ordered, ?_⟩
  intro u v huv
  rw [edges u v huv]
  change (∃ i, u ∈ C i ∧ v ∈ C i) ↔ lo u ≤ hi v ∧ lo v ≤ hi u
  constructor
  · rintro ⟨i, hu, hv⟩
    obtain ⟨ul, ur⟩ := bounds u i hu
    obtain ⟨vl, vr⟩ := bounds v i hv
    exact ⟨ul.trans vr, vl.trans ur⟩
  · rintro ⟨uv, vu⟩
    let i := max (lo u) (lo v)
    exact ⟨i, inside u i (le_max_left _ _) (max_le (ordered u) vu),
      inside v i (le_max_right _ _) (max_le uv (ordered v))⟩

/-- The exact endpoint task adopted by the OpenGoat library lead. -/
theorem OG.S971afd61aa2419a22b451e38d30858d8 :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (m : ℕ) (C : Fin m → Finset (Fin n)), ((∀ v : Fin n, ∃ i : Fin m, v ∈ C i) ∧ (∀ (v : Fin n) (i j k : Fin m), i ≤ j → j ≤ k → v ∈ C i → v ∈ C k → v ∈ C j) ∧ (∀ u v : Fin n, u ≠ v → (adj u v = true ↔ ∃ i : Fin m, u ∈ C i ∧ v ∈ C i))) → ∃ l r : Fin n → ℕ, (∀ v : Fin n, l v ≤ r v) ∧ ∀ u v : Fin n, u ≠ v → (adj u v = true ↔ l u ≤ r v ∧ l v ≤ r u) :=
  consecutiveCliqueBagsGiveIntervals
