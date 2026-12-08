import PinnedCount

namespace PinnedCount

/-- Using the exact mask convention in the OpenGoat discussion, vertices 0,1
    are the tips, 2,3 the spine, and 4,5,6 the red, green, blue palette. -/
def encode7 : Sum (Fin 4) Color → Nat
  | .inl v => v.val
  | .inr .red => 4
  | .inr .green => 5
  | .inr .blue => 6

def maskFor : Color → Nat
  | .red => 1690686
  | .green => 1688766
  | .blue => 1625278

theorem exact_masks (b : Color) (u v : Sum (Fin 4) Color) :
    pinned diamond (tips b) u v = OrderedColorCount.adj (maskFor b) (encode7 u) (encode7 v) := by
  cases b <;> cases u with
  | inl u =>
    cases v with
    | inl v => revert u v; decide
    | inr v => cases v <;> revert u <;> decide
  | inr u =>
    cases u <;> cases v with
    | inl v => revert v; decide
    | inr v => cases v <;> decide

theorem exact_counts (b : Color) : OrderedColorCount.markedCount 7 (maskFor b) = 0 := by
  cases b <;> decide

theorem proper_child_iff (b : Color) :
    Colorable (pinned diamond (tips b)) ↔ b = Color.red :=
  (ordinary_pinned_iff _ _).trans (tips_extend_iff b)

end PinnedCount
