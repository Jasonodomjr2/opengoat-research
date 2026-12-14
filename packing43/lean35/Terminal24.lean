import SeedSix24
import BitMasks

/- Jasonodomjr2 with ChatGPT.
   For each vertex w, greedily match pairs of its disjoint neighbors
   which agree with each other. At least one vertex in each pair must
   lie outside w's first-symbol group, costing one directed leave edge. -/
namespace Packing43.Seeds
open Finset

def noAgreement (w v : Tail) : Bool :=
  (w 0).val != (v 0).val && (w 1).val != (v 1).val && (w 2).val != (v 2).val &&
  (w 3).val != (v 3).val && (w 4).val != (v 4).val && (w 5).val != (v 5).val

def greedyPairs : ℕ → List Tail → ℕ
  | 0, _ => 0
  | _, [] => 0
  | n+1, w :: ws =>
    match ws.find? (fun v => !noAgreement w v) with
    | some z => 1 + greedyPairs n (ws.filter fun u => encode u != encode z)
    | none => greedyPairs n ws

def pairPrice (U : List Tail) (w : Tail) : ℕ :=
  greedyPairs 10 (U.filter (noAgreement w))

def terminalOK (U : List Tail) : Bool :=
  U.length == 18 && decide (20 < (U.map (pairPrice U)).sum)

