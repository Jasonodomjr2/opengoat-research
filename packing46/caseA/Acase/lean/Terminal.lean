import Std

/- Each group is the list of support masks of its eligible points.
   Each bit represents one of the 20 plain rows. -/
namespace Packing46.CaseA

abbrev Groups := List (List Nat)

inductive Fits : Groups → Nat → List Nat → Prop
| nil (u : Nat) : Fits [] u []
| cons {g : List Nat} {gs : Groups} {u x : Nat} {xs : List Nat}
    (mem : x ∈ g) (disjoint : u &&& x = 0)
    (tail : Fits gs (u ||| x) xs) : Fits (g::gs) u (x::xs)

def options : Groups → Nat → List (List Nat)
| [], _ => [[]]
| g::gs, u => g.flatMap fun x =>
    if u &&& x = 0 then (options gs (u ||| x)).map (x :: ·) else []

theorem included {gs : Groups} {u : Nat} {w : List Nat}
    (h : Fits gs u w) : w ∈ options gs u := by
  induction h with
  | nil => simp [options]
  | @cons g gs u x xs hm hd _ ih =>
    rw [options]
    apply List.mem_flatMap.mpr
    refine ⟨x, hm, ?_⟩
    simp only [hd, ite_true]
    exact List.mem_map.mpr ⟨xs, ih, rfl⟩

def test (gs : Groups) : Bool := decide ((options gs 0).length ≤ 1)

theorem unique {gs : Groups} (h : test gs = true) {x y : List Nat}
    (hx : Fits gs 0 x) (hy : Fits gs 0 y) : x = y := by
  have h1 : (options gs 0).length ≤ 1 := of_decide_eq_true h
  have hx' := included hx
  have hy' := included hy
  cases e : options gs 0 with
  | nil => simp [e] at hx'
  | cons a l =>
    cases l with
    | nil =>
      simp [e] at hx' hy'
      exact hx'.trans hy'.symm
    | cons b l => simp [e] at h1

end Packing46.CaseA
#print axioms Packing46.CaseA.unique
