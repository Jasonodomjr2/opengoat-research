import EnginePSound41
import CorePlans4
import CorePlans3
/-
  PlanOK41: a decidable test that a plan has a branch with given class sizes, and the two plans used
  by the classification accept every admissible sequence of sizes.  (Jasonodomjr2 / Claude.)
-/
namespace C41
open Finset

/-- The plan has a branch with exactly these class sizes; a flagged class has the size of the class
    before it (`prev`). -/
def planOK : Plan → Nat → List Nat → Bool
  | .del, _, sizes => sizes.isEmpty
  | .alt p q, prev, sizes => planOK p prev sizes || planOK q prev sizes
  | .cls n flag next, prev, sizes =>
    match sizes with
    | [] => false
    | s :: rest => Nat.beq s n && (!flag || Nat.beq n prev) && planOK next n rest

/-- A list of classes that can be chosen one after the other inside `Q`: rows of a class pairwise
    disjoint, each row meets all rows of the earlier classes of the list, and a class of the same size
    as the class before lies below the largest row of that class (`m` = that row + 1). -/
def ChainOK (T : Tab) : (Nat → Prop) → Nat → Nat → List (Finset Nat) → Prop
  | _, _, _, [] => True
  | Q, prev, m, S :: rest =>
      (∀ r ∈ S, Q r) ∧ Disj T S ∧ (S.card = prev → ∀ r ∈ S, r + 1 < m) ∧
      ChainOK T (fun i => Q i ∧ Meets T S i) S.card (S.sup (· + 1)) rest

theorem solPlan_of (T : Tab) : ∀ (plan : Plan) (prev : Nat) (comp : List (Finset Nat))
    (Q : Nat → Prop) (m : Nat),
    planOK plan prev (comp.map Finset.card) = true → ChainOK T Q prev m comp → SolPlan T plan Q m comp
  | .del, prev, comp, Q, m, h, _ => by
    cases comp with
    | nil => rfl
    | cons S rest => simp [planOK] at h
  | .alt p q, prev, comp, Q, m, h, hc => by
    simp only [planOK, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl (solPlan_of T p prev comp Q m h hc)
    · exact Or.inr (solPlan_of T q prev comp Q m h hc)
  | .cls n flag next, prev, comp, Q, m, h, hc => by
    cases comp with
    | nil => simp [planOK] at h
    | cons S rest =>
      simp only [planOK, List.map_cons, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have hn : S.card = n := Nat.eq_of_beq_eq_true h1
      obtain ⟨hQ, hd, ho, hrest⟩ := hc
      refine ⟨S, rest, rfl, hn, hQ, hd, ?_, ?_⟩
      · intro hf
        rcases h2 with h2 | h2
        · rw [hf] at h2; exact absurd h2 (by decide)
        · exact ho (by rw [hn]; exact Nat.eq_of_beq_eq_true h2)
      · rw [hn] at hrest
        exact solPlan_of T next n rest _ _ h3 hrest

/-- Root with four rows: sizes of the other four classes in decreasing order, at most three classes of
    four rows in all, at least 13 rows in all. -/
theorem plan4_ok : ∀ n1 n2 n3 n4 : Fin 5, n4 ≤ n3 → n3 ≤ n2 → n2 ≤ n1 →
    ¬ (n1.val = 4 ∧ n2.val = 4 ∧ n3.val = 4) → 9 ≤ n1.val + n2.val + n3.val + n4.val →
    planOK PL4_62 0 ([n1.val, n2.val, n3.val, n4.val].filter (fun s => s != 0)) = true := by
  decide +kernel

/-- Root with three rows (no class has four): at least 13 rows in all. -/
theorem plan3_ok : ∀ n1 n2 n3 n4 : Fin 4, n4 ≤ n3 → n3 ≤ n2 → n2 ≤ n1 →
    10 ≤ n1.val + n2.val + n3.val + n4.val →
    planOK PL3_11 0 ([n1.val, n2.val, n3.val, n4.val].filter (fun s => s != 0)) = true := by
  decide +kernel

end C41
