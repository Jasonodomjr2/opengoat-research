/-
  Engine41: a bit-mask refutation engine for class-structured row selections.
  (Research direction: Jasonodomjr2.  Written by Claude, an AI system; modelled on the certificate
  checkers of the 43-point proof in this research line.)

  Rows are natural numbers (indices into a catalogue).  A table `T` gives for each row `w` two masks:
  `(T.row w).1` — the rows *disjoint* from `w`, `(T.row w).2` — the rows meeting `w` in *exactly one* point.

  `refute T pick fuel cand need base rest = true` is meant to say: there is no way to choose `need`
  pairwise disjoint rows from the mask `cand`, and then classes of sizes `rest` (rows of one class
  pairwise disjoint, rows of different classes meeting exactly once, all inside `base`).
  The function `pick` only chooses the branching row; soundness does not depend on it.
  Running out of fuel returns `false`, which proves nothing.

  The definitions use only kernel-accelerated `Nat` primitives, and force every intermediate mask to
  a literal (`force`), so that `decide +kernel` can evaluate them.
-/
namespace C41

structure Tab where
  row : Nat → Nat × Nat

/-- Evaluate `x` to a numeral before continuing (in the kernel the match forces `x`). -/
@[inline] def force {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n+1 => k (n+1)

theorem force_eq {α : Type} (x : Nat) (k : Nat → α) : force x k = k x := by
  cases x <;> rfl

def refute (T : Tab) (pick : Nat → Nat) : Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, cand, need, base, rest =>
    match need with
    | 0 =>
      match rest with
      | [] => false
      | n :: rest' => refute T pick fuel base n base rest'
    | need'+1 =>
      match cand with
      | 0 => true
      | c+1 =>
        force (pick (c+1)) fun w =>
        force (Nat.xor (c+1) (Nat.land (c+1) (Nat.pow 2 w))) fun clr =>
        match T.row w with
        | (a0, a1) =>
          force (Nat.land clr a0) fun cand' =>
          force (Nat.land base a1) fun base' =>
            refute T pick fuel cand' need' base' rest && refute T pick fuel clr (need'+1) base rest

end C41
