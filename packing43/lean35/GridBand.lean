import GridPlan

namespace Packing43.Mixed

def firstCell (u : ℕ) : Fin 38 := ⟨u % 38, Nat.mod_lt _ (by decide)⟩
def secondCell (u : ℕ) : Fin 38 := ⟨(u / 38) % 38, Nat.mod_lt _ (by decide)⟩

def fiberBit (u : ℕ) : ℕ :=
  if (firstCell u).val == (secondCell u).val then 0
  else MCell (firstCell u) &&& MCell (secondCell u)

def bands : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q+1, x => fiberBit (x % 2048) ||| bands q (x / 2048)

def bandLimit (L : List TRow) (m k q data : ℕ) : ℕ :=
  discount L m k + Seeds.thin 18 ((m &&& atMost k (L.map der)) &&& (usable ^^^ bands q data)) + q

end Packing43.Mixed
