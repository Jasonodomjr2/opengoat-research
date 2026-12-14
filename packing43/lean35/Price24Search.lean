import PriceSearch
import Defs24

/- Jasonodomjr2 with ChatGPT. For the 24-row problem a few survivor
   branches require checking the leave among the fourteen new tails. -/
namespace Packing43.Seeds

inductive Plan24 where
  | few
  | price (threshold : ℕ)
  | extra
  | split (v : Tail) (price : ℕ) (yes no : Plan24)

def fastMiss (picked : List Tail) :=
  (picked.map fun w => picked.countP fun v => (derange w).testBit (encode v)).sum

def audit24 (D : List Tail) : Plan24 → ℕ → ℕ → ℕ → List Tail → Bool
  | .few, m, n, _, _ => decide (thin 16 m < n)
  | .price k, m, n, b, _ => decide (b + load D m k < n*k)
  | .extra, _, n, b, picked =>
      (n == 0) && decide (76 < 2 * (10 - b) + fastMiss picked)
  | .split v c yes no, m, n, b, picked =>
      (c == 0 || !(affordable D (c-1)).testBit (encode v)) &&
      (decide (b < c) || audit24 D yes (m &&& compat v) (n-1) (b-c) (v :: picked)) &&
      audit24 D no (eraseBit m v) n b picked

def verify24 (D : List Tail) (p : Plan24) :=
  audit24 D p (allowed true &&& common compat D) 14 10 []

end Packing43.Seeds
