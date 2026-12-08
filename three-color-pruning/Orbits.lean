import PinnedCount

namespace PinnedCount
open Color

def swapGB : Color → Color
  | .green => .blue
  | .blue => .green
  | .red => .red

theorem swap_involutive (x : Color) : swapGB (swapGB x) = x := by cases x <;> rfl
theorem swap_preserves (G : Graph V) (c : V → Color) (h : Proper G c) :
    Proper G (fun x => swapGB (c x)) := by
  intro x y edge eq
  have hh := congrArg swapGB eq
  exact h x y edge (by simpa [swap_involutive] using hh)

/-- The initial vertex is already red. The first non-red in the tail, if
    any, is green. A green first entry frees the entire remaining suffix. -/
def tails : Nat → List (List Color)
  | 0 => [[]]
  | k+1 => (tails k).map (red :: ·) ++ (words colorList k).map (green :: ·)

theorem all_words (w : List Color) : w ∈ words colorList w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    change w ∈ words [red, green, blue] w.length at ih
    cases a <;> simp [words,colorList, ih]

theorem representative (w : List Color) :
    w ∈ tails w.length ∨ w.map swapGB ∈ tails w.length := by
  induction w with
  | nil => simp [tails]
  | cons a w ih =>
    cases a with
    | red =>
      rcases ih with h | h
      · exact Or.inl (by simp [tails,h])
      · exact Or.inr (by simp [tails,swapGB,h])
    | green => exact Or.inl (by simp [tails,all_words])
    | blue =>
      have h := all_words (w.map swapGB)
      simp only [List.length_map] at h
      exact Or.inr (by simp [tails,swapGB,h])

theorem first_red_solution_iff (ok : List Color → Prop)
    (invariant : ∀ w, ok w → ok (w.map swapGB)) (k : Nat) :
    (∃ w, w.length = k ∧ ok (red :: w)) ↔
      (∃ w, w.length = k ∧ w ∈ tails k ∧ ok (red :: w)) := by
  constructor
  · rintro ⟨w,rfl,hw⟩
    rcases representative w with h | h
    · exact ⟨w,rfl,h,hw⟩
    · exact ⟨w.map swapGB, List.length_map _, h, invariant _ hw⟩
  · rintro ⟨w,l,_,h⟩
    exact ⟨w,l,h⟩

theorem raw_length (k : Nat) : (words colorList k).length = 3^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [words, colorList, List.flatMap, show (words [red, green, blue] k).length = 3^k from ih,
      Nat.pow_succ] <;> omega

theorem exact_tails (k : Nat) : 2 * (tails k).length = 3^k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tails,List.length_append,List.length_map,raw_length,Nat.pow_succ]
    omega

theorem universal_budget_targets (k : Nat) (nonempty_tail : 0 < k) :
    3 * (tails k).length ≤ 2 * (words colorList k).length ∧
    1000 * (tails k).length ≤ 999 * (words colorList k).length ∧
    100 * (tails k).length ≤ 99 * (words colorList k).length := by
  rw [raw_length]
  have h := exact_tails k
  cases k with
  | zero => contradiction
  | succ k =>
    have pos : 0 < 3^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at *
    omega

end PinnedCount
