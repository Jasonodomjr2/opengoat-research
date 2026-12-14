import Price24Search
import Defs13

/- Jasonodomjr2 with ChatGPT. For the 24-row problem a few survivor
   branches require checking the leave among the fourteen new tails. -/
namespace Packing43.Seeds

inductive Plan13 where
  | few
  | price (threshold : ℕ)
  | band (fields : List ℕ)
  | extra
  | split (v : Tail) (price : ℕ) (yes no : Plan13)

def firstPlace (u : ℕ) : Fin 6 := ⟨u / 216 % 6, Nat.mod_lt _ (by decide)⟩
def secondPlace (u : ℕ) : Fin 6 := ⟨u / 6 % 6, Nat.mod_lt _ (by decide)⟩
def fiberBit (u : ℕ) : ℕ :=
  if (firstPlace u).val == (secondPlace u).val then 0 else
  M (firstPlace u) ⟨u / 36 % 6, Nat.mod_lt _ (by decide)⟩ &&&
  M (secondPlace u) ⟨u % 6, Nat.mod_lt _ (by decide)⟩

def bands : List ℕ → ℕ
  | [] => 0
  | u :: us => fiberBit u ||| bands us

def bandCost (D : List Tail) (m : ℕ) (fields : List ℕ) :=
  thin 16 (m &&& affordable D 0) +
  thin 16 ((m &&& affordable D 1) &&& (allWords ^^^ bands fields)) + fields.length


def audit13 (D : List Tail) : Plan13 → ℕ → ℕ → ℕ → List Tail → Bool
  | .few, m, n, _, _ => decide (thin 16 m < n)
  | .price k, m, n, b, _ => decide (b + load D m k < n*k)
  | .band fields, m, n, b, _ => decide (b + bandCost D m fields < n*2)
  | .extra, _, n, b, picked =>
      (n == 0) && decide (78 < 2 * (13 - b) + fastMiss picked)
  | .split v c yes no, m, n, b, picked =>
      (c == 0 || !(affordable D (c-1)).testBit (encode v)) &&
      (decide (b < c) || audit13 D yes (m &&& compat v) (n-1) (b-c) (v :: picked)) &&
      audit13 D no (eraseBit m v) n b picked

def verify13 (D : List Tail) (p : Plan13) :=
  audit13 D p (allowed true &&& common compat D) 14 (13 - (D.map excessFast).sum) []

end Packing43.Seeds
