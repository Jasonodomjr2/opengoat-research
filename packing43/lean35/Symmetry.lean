import SearchMasks

/- Jasonodomjr2 with ChatGPT.
   A symmetry certificate gives the next row, target index,
   symbol relabeling and coordinate relabeling, respectively. -/
namespace Packing43.Seeds
open Finset

structure SymCert where
  w : Tail
  e : ℕ
  f : Tail
  p : Tail

def permTest (f : Tail) : Bool :=
  ((1 <<< (f 0).val) ||| (1 <<< (f 1).val) ||| (1 <<< (f 2).val) |||
   (1 <<< (f 3).val) ||| (1 <<< (f 4).val) ||| (1 <<< (f 5).val) : ℕ) == 63

def rowTest (f p w v : Tail) : Bool :=
  (f (w 0)).val == (v (p 0)).val && (f (w 1)).val == (v (p 1)).val &&
  (f (w 2)).val == (v (p 2)).val && (f (w 3)).val == (v (p 3)).val &&
  (f (w 4)).val == (v (p 4)).val && (f (w 5)).val == (v (p 5)).val

def checkCert (spare : Bool) (D : List Tail) (targets : Array (List Tail))
    (c : SymCert) : Bool :=
  let E := targets.getD c.e []
  permTest c.f && permTest c.p && (!spare || (c.f 0).val == 0) &&
    decide (E.length ≤ D.length + 1) &&
    (c.w :: D).all (fun w => E.any (rowTest c.f c.p w))


def proposed : List SymCert → ℕ
  | [] => 0
  | c :: cs => (1 <<< encode c.w) ||| proposed cs

def checkStep (spare final : Bool) (D : List Tail)
    (targets : Array (List Tail)) (cs : List SymCert) : Bool :=
  (further final D &&& proposed cs == further final D) &&
    cs.all (checkCert spare D targets)

