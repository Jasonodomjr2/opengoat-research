import GridPaint
import MixedMasks
import Thin

namespace Packing43.Mixed

def atMost (n : ℕ) : List ℕ → ℕ
  | [] => usable
  | x :: xs => ((x ^^^ usable) &&& atMost n xs) |||
    (if n = 0 then 0 else atMost (n - 1) xs)

def discount (D : List TRow) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => discount D m k + Seeds.thin 18 (m &&& atMost k (D.map der))

def candidates : List TRow → ℕ
  | [] => usable
  | v :: vs => adj v &&& candidates vs

def eraseBit (m : ℕ) (v : TRow) :=
  m &&& (usable ^^^ (1 <<< idNum v))

end Packing43.Mixed
