import Thin
import Spend

/- Jasonodomjr2 with ChatGPT. A search certificate for the two
   selected classes of five rows. The mask m may include spurious
   candidates. A leaf bounds the number of remaining rows, or the sum
   of their unavoidable costs. In the latter case every row costing c
   contributes c plus max(k-c, 0), at least k. -/
namespace Packing43.Seeds
open Finset

inductive Plan where
  | few
  | price (threshold : ℕ)
  | split (v : Tail) (price : ℕ) (yes no : Plan)

def load (D : List Tail) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => load D m k + thin 16 (m &&& affordable D k)

def eraseBit (m : ℕ) (v : Tail) := m &&& (allWords ^^^ (1 <<< encode v))

def audit (D : List Tail) : Plan → ℕ → ℕ → ℕ → Bool
  | .few, m, n, _ => decide (thin 16 m < n)
  | .price k, m, n, b => decide (b + load D m k < n*k)
  | .split v c yes no, m, n, b =>
      (c == 0 || !(affordable D (c-1)).testBit (encode v)) &&
      (decide (b < c) || audit D yes (m &&& compat v) (n-1) (b-c)) &&
      audit D no (eraseBit m v) n b

def verifyFive (D : List Tail) (p : Plan) :=
  audit D p (allowed true &&& common compat D) 16 (12 - (2 * (D.map excessFast).sum))

end Packing43.Seeds
