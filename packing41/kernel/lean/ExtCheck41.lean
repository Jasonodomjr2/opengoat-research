import EngineD41
/-
  ExtCheck41: kernel-checkable tests for the extended catalogue (definitions only).
  (Jasonodomjr2 / Claude.)

  * `tCheck t`: the point mask of partial row `t` is below 2^34 and bit `t` of every incidence mask of
    XPTL says whether the row contains the point;
  * `dfs 34 0 0 6`: every 6-subset of the 34 chart points which meets each grid block at most once
    occurs in the catalogue (exhaustive enumeration of all 6-subsets by take/skip over the points).
-/
namespace C41
noncomputable section

/-- Binary search for a point mask in the (increasing) catalogue. -/
def findX (m : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f+1, lo, hi =>
    force (Nat.div (Nat.add lo hi) 2) fun mid =>
    bif Nat.ble (extPts mid) m then findX m f mid hi else findX m f lo mid

def inX (m : Nat) : Bool :=
  force (findX m 16 0 NX) fun t => Nat.blt t NX && Nat.beq (extPts t) m

/-- The point set `m` meets every listed block in at most one point. -/
def gridOK (m : Nat) : List Nat → Bool
  | [] => true
  | g :: gs =>
    force (Nat.land m g) fun x => (Nat.beq x 0 || Nat.beq (Nat.land x (Nat.pred x)) 0) && gridOK m gs

def leafOK (m : Nat) : Bool := !(gridOK m GRIDM) || inX m

/-- All 6-subsets extending `tm` by `need` points among the points `x, x+1, …` (there are `n` of them). -/
def dfs : Nat → Nat → Nat → Nat → Bool
  | _, _, tm, 0 => leafOK tm
  | 0, _, _, _+1 => true
  | n+1, x, tm, need+1 =>
    (force (Nat.lor tm (Nat.pow 2 x)) fun tm' => dfs n (Nat.succ x) tm' need) && dfs n (Nat.succ x) tm (need+1)

theorem dfs_join {n x tm need tm' : Nat} (h0 : Nat.lor tm (Nat.pow 2 x) = tm')
    (h1 : dfs n (Nat.succ x) tm' need = true) (h2 : dfs n (Nat.succ x) tm (need+1) = true) :
    dfs (n+1) x tm (need+1) = true := by
  subst h0
  simp only [dfs, force_eq, h1, h2, Bool.and_self]

/-- Bit `t` of each incidence mask agrees with the point mask `pm` of row `t`. -/
def xptRow (pm t : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (b, p) :: l =>
    Nat.beq (Nat.mod (Nat.shiftRight p t) 2) (bif Nat.beq (Nat.land pm b) 0 then 0 else 1) && xptRow pm t l

def tCheck (t : Nat) : Bool :=
  force (extPts t) fun pm => Nat.blt pm 17179869184 && xptRow pm t XPTL

/-- `tCheck` for `s, s+1, …, s+n-1`. -/
def tChecks : Nat → Nat → Bool
  | _, 0 => true
  | s, n+1 => tCheck s && force (Nat.add s 1) fun s' => tChecks s' n

theorem tChecks_spec : ∀ (n s : Nat), tChecks s n = true → ∀ v, s ≤ v → v < s + n → tCheck v = true
  | 0, s, _, v, h1, h2 => by omega
  | n+1, s, h, v, h1, h2 => by
    simp only [tChecks, force_eq, Bool.and_eq_true] at h
    by_cases hv : v = s
    · subst hv; exact h.1
    · exact tChecks_spec n (s+1) h.2 v (by omega) (by omega)

end
end C41
