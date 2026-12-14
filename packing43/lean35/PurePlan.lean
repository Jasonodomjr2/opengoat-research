import PureDefs
import PriceSearch
import Terminal24

/- Jasonodomjr2 with ChatGPT.

   Pack edge-disjoint paths of length two in the graph whose edges
   join tails with no agreement. The endpoints of each path agree in
   some coordinate, so at least one of the two edges has different
   labels and counts as a miss. A path uses three four-bit indices
   into the current list. The used mask records directed edges. -/
namespace Packing43.Sparse.Packing
open Seeds

def arc (i j : ℕ) := (1 : ℕ) <<< (i*16+j)

def slots (i j k : ℕ) :=
  (arc i j ||| arc j i) ||| (arc i k ||| arc k i)

def item (L : List Tail) (i : ℕ) : Tail := L.getD i (fun _ => 0)

def wedges (L : List Tail) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | q+1, x, used =>
      let i := x % 16
      let j := (x / 16) % 16
      let k := (x / 256) % 16
      let bits := slots i j k
      decide (i < L.length) && decide (j < L.length) && decide (k < L.length) &&
      (j != k) && ((used &&& bits) == 0) &&
      noAgreement (item L i) (item L j) && noAgreement (item L i) (item L k) &&
      !noAgreement (item L j) (item L k) && wedges L q (x / 4096) (used ||| bits)

def discount (D : List Tail) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => discount D m k + thin 16 (m &&& atMost k (D.map derange))

inductive Plan where
  | few
  | leaf (t count data : ℕ)
  | split (v : Tail) (yes no : Plan)

def audit (D : List Tail) (b c : ℕ) : Plan → ℕ → ℕ → List Tail → Bool
  | .few, m, n, _ => decide (thin 16 m < n)
  | .leaf t q data, m, n, L =>
      let d := discount D m t
      decide (c + d < n*t) || (decide (b + d < n*t + q) && wedges L q data 0)
  | .split v yes no, m, n, L =>
      audit D b c yes (m &&& compat v) (n-1) (v :: L) &&
      audit D b c no (eraseBit m v) n L

def verify (D : List Tail) (n b c : ℕ) (p : Plan) :=
  audit D b c p (candidates D) (n - D.length) []

end Packing43.Sparse.Packing

