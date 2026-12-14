import Seeds

/- Jasonodomjr2 with ChatGPT. A 6 by 6 grid has 35 occupied
   intersections. Its missing intersection (0,0) is replaced by two
   points u=36 and v=37. The three types are permutations (0), rows
   through v alone (1), and rows through u alone (2). -/
namespace Packing43.Mixed
open Finset Seeds

abbrev TRow := Fin 3 × Tail

def loc (i j : Fin 6) : Fin 38 :=
  ⟨6*i.val + j.val, by omega⟩

def direct (w : Tail) : Finset (Fin 38) :=
  (univ.erase (0 : Fin 6)).image fun i => loc i (w i)

def transpose (w : Tail) : Finset (Fin 38) :=
  (univ.erase (0 : Fin 6)).image fun j => loc (w j) j

def chart (r : TRow) : Finset (Fin 38) :=
  if r.1 = 0 then
    if r.2 0 = 0 then insert 36 (insert 37 (direct r.2))
    else insert (loc 0 (r.2 0)) (direct r.2)
  else if r.1 = 1 then insert 37 (direct r.2)
  else insert 36 (transpose r.2)

def allowed (r : TRow) : Prop :=
  if r.1 = 0 then Function.Injective r.2
  else r.2 0 = 0 ∧ ∀ i j, i ≠ 0 → j ≠ 0 → r.2 i = r.2 j → i = j

theorem loc_inj {i j a b : Fin 6} (eq : loc i j = loc a b) :
    i = a ∧ j = b := by
  have rel : 6*i.val + j.val = 6*a.val + b.val := congrArg Fin.val eq
  omega

theorem loc_small (i j : Fin 6) : (loc i j).val < 36 := by
  change 6*i.val + j.val < 36
  omega

end Packing43.Mixed
