import RunBasics

/- Jasonodomjr2 with ChatGPT. Capacity estimates for the current and
   remaining permutation classes. The last class has at most one row
   whenever the omitted-row restriction is active. -/
namespace Packing43.Run

private theorem capacity {n size : ℕ} {R : List (List T)}
    (h : (size :: R.map List.length).Pairwise (· ≥ ·))
    (small : n > 0 → ((size :: R.map List.length).getLast? = some 1 ∨
      (size :: R.map List.length).getLast? = some 0)) :
    size + R.flatten.length ≤ size * (R.length + 1) ∧
    (n = 0 ∨ size + R.flatten.length ≤ size * R.length + 1) := by
  induction R generalizing size with
  | nil =>
    simp only [List.flatten_nil, List.length_nil, Nat.add_zero, Nat.zero_add,
      Nat.mul_one, Nat.mul_zero, List.map_nil, List.getLast?_singleton,
      Option.some.injEq] at *
    omega
  | cons a R ih =>
    rw [List.map_cons,List.pairwise_cons] at h
    have le : a.length ≤ size := h.1 _ List.mem_cons_self
    simp only [List.map_cons,List.getLast?_cons_cons] at small
    have next := ih h.2 small
    have up := Nat.mul_le_mul_right (R.length+1) le
    rw [Nat.mul_succ size R.length] at up
    have bound := Nat.mul_le_mul_right R.length le
    rw [List.flatten_cons,List.length_append,List.length_cons,
      Nat.mul_succ size (R.length+1),Nat.mul_succ size R.length]
    omega

theorem sizes {n k size need : ℕ} {R : List (List T)}
    (len : R.length + k = 5)
    (h : (size :: R.map List.length).Pairwise (· ≥ ·))
    (small : n > 0 → ((size :: R.map List.length).getLast? = some 1 ∨
      (size :: R.map List.length).getLast? = some 0))
    (eq : need = size + R.flatten.length) :
    need ≤ size * (6-k) ∧ (n = 0 ∨ need ≤ size * (5-k) + 1) := by
  rw [eq, show 6-k = R.length + 1 by omega, show 5-k = R.length by omega]
  exact capacity h small

theorem lastCap {n k size : ℕ} {R : List (List T)}
    (len : R.length + k = 5)
    (h : (size :: R.map List.length).Pairwise (· ≥ ·))
    (small : n > 0 → ((size :: R.map List.length).getLast? = some 1 ∨
      (size :: R.map List.length).getLast? = some 0)) :
    n > 0 → k = 5 → size ≤ 1 := by
  intro hn hk
  have b := (capacity h small).2.resolve_left (by omega)
  rw [show R.length = 0 by omega,Nat.mul_zero] at b
  omega

end Packing43.Run
#print axioms Packing43.Run.sizes
#print axioms Packing43.Run.lastCap
