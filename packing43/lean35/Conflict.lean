import SearchMasks

/- Jasonodomjr2 with ChatGPT.
   A certificate for upper bounds on compatible families of length-six
   tails. Each node computes its own set of covered vertices. A binary
   split handles families containing a particular vertex separately from
   families avoiding it. Merging two certificates adds their bounds.
   The generator supplies no graph, adjacency facts or trusted bounds. -/
namespace Packing43.Seeds
open Finset

inductive Cover where
  | empty
  | merge (l r : Cover)
  | branch (v : Tail) (yes no : Cover)

namespace Cover

def limit : Cover → ℕ
  | empty => 0
  | merge l r => l.limit + r.limit
  | branch _ l r => max (l.limit + 1) r.limit

def bits : Cover → ℕ
  | empty => 0
  | merge l r => l.bits ||| r.bits
  | branch v l r =>
    (1 <<< encode v) ||| (r.bits &&& (l.bits ||| (allWords ^^^ compat v)))

/-- A list of vertices gives a certificate of bound one. If the
vertices are not mutually incompatible, some are removed by branch. -/
def color : List Tail → Cover
  | [] => empty
  | v :: vs => branch v empty (color vs)

def groups : List (List Tail) → Cover
  | [] => empty
  | g :: gs => merge (color g) (groups gs)

def Sparse (T : Finset Tail) := ∀ w ∈ T, ∀ v ∈ T, w ≠ v → overlap w v ≤ 1

private theorem sparseSubset {T U : Finset Tail} (h : Sparse T) (sub : U ⊆ T) :
    Sparse U := fun w hw v hv => h w (sub hw) v (sub hv)

private theorem splitMask {v w : Tail} {l r : Cover}
    (h : (branch v l r).bits.testBit (encode w) = true) (ne : v ≠ w) :
    r.bits.testBit (encode w) = true ∧
      (l.bits.testBit (encode w) = true ∨ (compat v).testBit (encode w) = false) := by
  have distinct : encode v ≠ encode w := fun e => ne (encode_inj e)
  have aw := allWords_ok w
  simp only [bits, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
    decide_eq_false distinct, Bool.false_or, Nat.testBit_and, Bool.and_eq_true,
    Nat.testBit_xor, aw, Bool.or_eq_true] at h
  simpa using h


theorem sound (b : Cover) (T : Finset Tail) (s : Sparse T)
    (sub : ∀ w ∈ T, b.bits.testBit (encode w) = true) : T.card ≤ b.limit := by
  induction b generalizing T with
  | empty =>
    have he : T = ∅ := eq_empty_of_forall_notMem fun w hw => by
      have := sub w hw
      simp [bits] at this
    rw [he, card_empty]
    exact Nat.zero_le _
  | merge l r il ir =>
    let p (v : Tail) := l.bits.testBit (encode v) = true
    have left := il (T.filter p) (sparseSubset s (filter_subset _ _))
      (fun _ hv => (mem_filter.mp hv).2)
    have right : (T.filter fun v => ¬ p v).card ≤ r.limit := by
      refine ir _ (sparseSubset s (filter_subset _ _)) ?_
      intro v hv
      obtain ⟨vt, vp⟩ := mem_filter.mp hv
      have := sub v vt
      rw [bits, Nat.testBit_or, Bool.or_eq_true] at this
      exact this.resolve_left vp
    rw [limit, ← card_filter_add_card_filter_not (s := T) p]
    exact Nat.add_le_add left right
  | branch v l r il ir =>
    rw [limit]
    by_cases hv : v ∈ T
    · have yes : (T.erase v).card ≤ l.limit := by
        refine il _ (sparseSubset s (erase_subset _ _)) ?_
        intro w hw
        obtain ⟨ne, wt⟩ := mem_erase.mp hw
        have c := (compat_ok v w).mpr (s v hv w wt ne.symm)
        exact (splitMask (sub w wt) ne.symm).2.resolve_right (by simp [c])
      rw [card_erase_of_mem hv] at yes
      omega
    · apply le_trans _ (le_max_right _ _)
      exact ir T s fun w hw => (splitMask (sub w hw) (fun e => hv (e ▸ hw))).1

def accepts (D : List Tail) (b : Cover) : Bool :=
  (b.limit < 16) && ((candidates D &&& b.bits) == candidates D)

theorem excludes (D : List Tail) (b : Cover) (ok : accepts D b = true)
    {T : Finset Tail} (h : SeedCase false D.toFinset T) : False := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨lt, eq⟩ := ok
  have le : T.card ≤ b.limit := by
    refine sound b T
      (fun w hw v hv => h.sparse w (mem_union_right _ hw) v (mem_union_right _ hv)) ?_
    intro w hw
    have z := candidates_ok h w hw
    have zw := z
    rw [← eq, Nat.testBit_and, z, Bool.true_and] at zw
    exact zw
  exact (Nat.not_lt_of_ge (h.restSize ▸ le)) lt

end Cover
end Packing43.Seeds

