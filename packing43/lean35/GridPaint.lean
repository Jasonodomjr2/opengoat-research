import GridSeed

/- Jasonodomjr2 with ChatGPT. Check that a specified set of
   ordinary rows has no coloring by the three remaining labels. -/
namespace Packing43.Mixed
open Finset Seeds

namespace Paint
def bit (i : Fin 38) : ℕ := 1 <<< i.val

def positions : List (Fin 6) := [1,2,3,4,5]
def bits (f : Fin 6 → Fin 38) : List (Fin 6) → ℕ
  | [] => 0
  | i :: is => bit (f i) ||| bits f is

def code (r : TRow) : ℕ :=
  if r.1 = 2 then bit 36 ||| bits (fun j => loc (r.2 j) j) positions
  else (if r.1 = 1 then bit 37 else bit (loc 0 (r.2 0))) |||
    bits (fun i => loc i (r.2 i)) positions

abbrev Label := Fin 3
def conflict (x : ℕ) (k : Label) (a : ℕ × Label) : Bool :=
  k == a.2 && x != a.1 && (x &&& a.1 != 0)

def check : List ℕ → List (ℕ × Label) → Bool
  | [], _ => false
  | x :: xs, seen =>
      [0,1,2].all fun k : Label =>
        seen.any (conflict x k) || check xs ((x,k)::seen)

def ordinary (r : TRow) : Bool := !(r.1 == 0 && r.2 0 == 0)

end Paint

def paintTest (L : List TRow) (order : List ℕ) : Bool :=
  let W := order.map fun i => L.getD i default
  (order.all fun i => decide (i < L.length)) &&
    W.all Paint.ordinary && Paint.check (W.map Paint.code) []

end Packing43.Mixed
