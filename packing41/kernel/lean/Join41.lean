import Chart41
/-
  Join41: lemmas for assembling a refutation from independently checked sub-states
  ("smaller independently verified subtrees").  (Jasonodomjr2 / Claude.)
-/
namespace C41

/-- One branching step as a function: `(candidates after taking the picked row, base after taking it,
    candidates after discarding it)`. -/
def splitOf (T : Tab) (pick : Nat → Nat) (cand base : Nat) : Nat × Nat × Nat :=
  force (pick cand) fun w =>
  force (Nat.xor cand (Nat.land cand (Nat.pow 2 w))) fun clr =>
  match T.row w with
  | (a0, a1) => (Nat.land clr a0, Nat.land base a1, clr)

theorem join {T : Tab} {pick : Nat → Nat} {fuel c need base : Nat} {rest : List Nat} {c1 b1 c2 : Nat}
    (hs : splitOf T pick (c+1) base = (c1, b1, c2))
    (h1 : refute T pick fuel c1 need b1 rest = true)
    (h2 : refute T pick fuel c2 (need+1) base rest = true) :
    refute T pick (fuel+1) (c+1) (need+1) base rest = true := by
  simp only [splitOf, force_eq, Prod.mk.injEq] at hs
  obtain ⟨e1, e2, e3⟩ := hs
  subst e1 e2 e3
  simp only [refute, force_eq, h1, h2, Bool.and_self]

theorem next {T : Tab} {pick : Nat → Nat} {fuel cand base n : Nat} {rest : List Nat}
    (h : refute T pick fuel base n base rest = true) :
    refute T pick (fuel+1) cand 0 base (n :: rest) = true := by
  simp only [refute, h]

theorem t5_of {rows : List Nat} {b : Nat} (hb : baseOf rows FULL = b)
    (h : refute tab hbit 100000 b 4 b [4, 1] = true) : t5 rows = true := by
  unfold t5
  rw [force_eq, hb]
  exact h

theorem all_nil (p : List Nat → Bool) : ∀ x ∈ ([] : List (List Nat)), p x = true := by
  intro x hx; cases hx

theorem all_cons {p : List Nat → Bool} {r : List Nat} {l : List (List Nat)} (h : p r = true)
    (hl : ∀ x ∈ l, p x = true) : ∀ x ∈ r :: l, p x = true := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hl x hx

end C41
