import SearchMasks

/- Jasonodomjr2 with ChatGPT. Enforce the available leave budget
   using a bit mask threshold on zeroes and missed seed rows. -/
namespace Packing43.Seeds
open Finset

def atMost (n : ℕ) : List ℕ → ℕ
  | [] => allWords
  | x :: xs => ((x ^^^ allWords) &&& atMost n xs) |||
    (if n = 0 then 0 else atMost (n - 1) xs)

def affordable (D : List Tail) (n : ℕ) : ℕ :=
  allowed true &&& common compat D &&&
    atMost (n + 1) ((sixPlaces.map fun i => M i 0) ++ D.map derange)

def excessFast (w : Tail) : ℕ :=
  (if w 0 = 0 then 1 else 0) + (if w 1 = 0 then 1 else 0) +
  (if w 2 = 0 then 1 else 0) + (if w 3 = 0 then 1 else 0) +
  (if w 4 = 0 then 1 else 0) + (if w 5 = 0 then 1 else 0) - 1

theorem atMost_ok (n : ℕ) (xs : List ℕ) (v : Tail) :
    (atMost n xs).testBit (encode v) = true ↔
      xs.countP (fun x => x.testBit (encode v)) ≤ n := by
  induction xs generalizing n with
  | nil => simp only [atMost, allWords_ok, List.countP_nil, Nat.zero_le]
  | cons x xs ih =>
    rw [atMost, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, allWords_ok, List.countP_cons]
    cases n <;> cases h : x.testBit (encode v) <;>
      simp [Bool.or_eq_true, Nat.zero_testBit, ih]; omega

private theorem zeroes_count (w : Tail) :
    (sixPlaces.map fun i => M i 0).countP (fun x => x.testBit (encode w)) = zeroes w := by
  have six : sixPlaces.toFinset = univ := by decide
  have nd : sixPlaces.Nodup := by decide
  rw [List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (nd.filter _), List.toFinset_filter, six]
  unfold zeroes
  congr 1
  exact filter_congr fun i _ => M_spec w i 0

private theorem missed_count (D : List Tail) (hn : D.Nodup) (w : Tail) :
    (D.map derange).countP (fun x => x.testBit (encode w)) =
      (D.toFinset.filter fun x => overlap w x = 0).card := by
  rw [List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hn.filter _), List.toFinset_filter]
  congr 1
  apply filter_congr
  intro x _
  have h : overlap w x = overlap x w := by
    unfold overlap
    congr 1
    exact filter_congr (fun _ _ => eq_comm)
  rw [h]
  exact derange_ok x w

theorem affordable_ok {D : List Tail} {T : Finset Tail} (h : SeedCase true D.toFinset T)
    (hn : D.Nodup) (n : ℕ) (w : Tail) (hw : w ∈ T) (hc : cost D.toFinset w ≤ n) :
    (affordable D n).testBit (encode w) = true := by
  rw [affordable, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true,
    common_ok, atMost_ok, List.countP_append, zeroes_count, missed_count D hn]
  have m := mem_union_right D.toFinset hw
  refine ⟨⟨allowed_ok w (h.good w m), ?_⟩, ?_⟩
  · intro x hx
    have hx' := List.mem_toFinset.mpr hx
    apply (compat_ok x w).mpr
    exact h.sparse x (mem_union_left _ hx') w m
      (by rintro rfl; exact disjoint_left.mp h.separate hx' hw)
  · unfold cost excess at hc
    omega

theorem excessFast_eq (w : Tail) : excessFast w = excess w := by
  have six : sixPlaces.toFinset = univ := by decide
  have nd : sixPlaces.Nodup := by decide
  unfold excess zeroes
  rw [card_filter, ← six, List.sum_toFinset _ nd]
  simp only [excessFast, sixPlaces, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, add_assoc]

theorem seedBudgetFast {D : List Tail} {T : Finset Tail} (h : SeedCase true D.toFinset T)
    (hn : D.Nodup) : ∑ w ∈ T, cost D.toFinset w ≤ 12 - (2 * (D.map excessFast).sum) := by
  have b := h.budget rfl
  rw [List.sum_toFinset _ hn] at b
  rw [show excessFast = excess from funext excessFast_eq]
  change 2 * (D.map excess).sum + (∑ w ∈ T, cost D.toFinset w) ≤ 12 at b
  omega

end Packing43.Seeds
