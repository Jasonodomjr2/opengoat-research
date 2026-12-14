import BitMasks

/- Jasonodomjr2 with ChatGPT. All bits index base-six words, including
   the words that fail the validity test. -/
namespace Packing43.Seeds
open Finset

def allWords : ℕ := (1 <<< 46656) - 1
def sixPlaces : List (Fin 6) := [0,1,2,3,4,5]

/-- The first mask records zero agreements, the second at most one. -/
def meetMasks (w : Tail) : List (Fin 6) → ℕ × ℕ
  | [] => (allWords, allWords)
  | i :: is =>
    let b := meetMasks w is
    let different := allWords ^^^ M i (w i)
    (b.1 &&& different, b.1 ||| (b.2 &&& different))

def compat (w : Tail) : ℕ := (meetMasks w sixPlaces).2
def derange (w : Tail) : ℕ := (meetMasks w sixPlaces).1

def common (f : α → ℕ) : List α → ℕ
  | [] => allWords
  | x :: xs => f x &&& common f xs

def allowed (spare : Bool) : ℕ :=
  common (fun s => compat (fun _ => s))
    (if spare then [1,2,3,4,5] else sixPlaces)

def candidates (D : List Tail) := allowed false &&& common compat D
def further (spare : Bool) (D : List Tail) := allowed spare &&& common derange D


set_option exponentiation.threshold 50000 in
theorem allWords_ok (w : Tail) : allWords.testBit (encode w) = true := by
  rw [allWords, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (encode_lt _)

theorem common_ok (f : α → ℕ) (xs : List α) (v : Tail) :
    (common f xs).testBit (encode v) = true ↔ ∀ x ∈ xs, (f x).testBit (encode v) = true := by
  induction xs with
  | nil => simp only [common, allWords_ok, List.not_mem_nil, false_implies, implies_true]
  | cons x xs ih =>
    rw [common, Nat.testBit_and, Bool.and_eq_true, ih, List.forall_mem_cons]

private theorem meetMasks_ok (w v : Tail) (xs : List (Fin 6)) (nd : xs.Nodup) :
    ((meetMasks w xs).1.testBit (encode v) = true ↔
      (xs.toFinset.filter fun j => w j = v j).card = 0) ∧
    ((meetMasks w xs).2.testBit (encode v) = true ↔
      (xs.toFinset.filter fun j => w j = v j).card ≤ 1) := by
  induction xs with
  | nil => simp [meetMasks, allWords_ok]
  | cons i xs ih =>
    obtain ⟨hn, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨h0, h1⟩ := ih nd
    have n : i ∉ xs.toFinset.filter (fun j => w j = v j) :=
      fun m => hn (List.mem_toFinset.mp (mem_filter.mp m).1)
    have neq : (allWords ^^^ M i (w i)).testBit (encode v) = true ↔ w i ≠ v i := by
      rw [Nat.testBit_xor, allWords_ok]
      have d := M_spec v i (w i)
      rw [ne_comm, Ne, ← d]
      cases (M i (w i)).testBit (encode v) <;> decide
    simp only [meetMasks, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true,
      h0, h1, neq, List.toFinset_cons, Finset.filter_insert]
    split
    · next e => rw [card_insert_of_notMem n]; omega
    · omega

private theorem sixPlaces_eq : sixPlaces.toFinset = univ := by decide

theorem compat_ok (w v : Tail) :
    (compat w).testBit (encode v) = true ↔ overlap w v ≤ 1 := by
  have h := (meetMasks_ok w v sixPlaces (by decide)).2
  rwa [sixPlaces_eq] at h

theorem derange_ok (w v : Tail) :
    (derange w).testBit (encode v) = true ↔ overlap w v = 0 := by
  have h := (meetMasks_ok w v sixPlaces (by decide)).1
  rwa [sixPlaces_eq] at h

theorem allowed_ok {spare : Bool} (w : Tail) (h : valid spare w) :
    (allowed spare).testBit (encode w) = true := by
  rw [allowed, common_ok]
  intro s hs
  rw [compat_ok]
  apply card_le_one.mpr
  intro i hi j hj
  have e : s = w i := (mem_filter.mp hi).2
  have f : s = w j := (mem_filter.mp hj).2
  rcases h i j (e.symm.trans f) with eq | ⟨z, sp⟩
  · exact eq
  · rw [e.trans z, sp] at hs
    contradiction

theorem candidates_ok {D : List Tail} {T : Finset Tail} (h : SeedCase false D.toFinset T) :
    ∀ w ∈ T, (candidates D).testBit (encode w) = true := by
  intro w hw
  rw [candidates, Nat.testBit_and, Bool.and_eq_true, common_ok]
  have m := mem_union_right D.toFinset hw
  refine ⟨allowed_ok w (h.good w m), ?_⟩
  intro x hx
  have n := List.mem_toFinset.mpr hx
  apply (compat_ok x w).mpr
  exact h.sparse x (mem_union_left _ n) w m
    (by rintro rfl; exact disjoint_left.mp h.separate n hw)

theorem further_ok {spare : Bool} (D : List Tail) (w : Tail) (v : valid spare w)
    (h : ∀ x ∈ D, overlap x w = 0) : (further spare D).testBit (encode w) = true := by
  rw [further, Nat.testBit_and, Bool.and_eq_true, common_ok]
  exact ⟨allowed_ok w v, fun x hx => (derange_ok x w).mpr (h x hx)⟩

end Packing43.Seeds
