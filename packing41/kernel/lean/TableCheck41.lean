import Chart41
import Pts41
/-
  TableCheck41: recompute the two masks of every catalogue row from the point masks and compare with
  the stored table (obligation O1 of VERIFICATION_PLAN.md, computational part).  (Jasonodomjr2 / Claude.)

  `rowOK v = true` says: the stored pair `rowOf v` equals the pair computed by `calcRow` from the list
  `PTS` of point masks, i.e.
    bit u of the first mask  <->  PTS[u] and PTS[v] have no common point,
    bit u of the second mask <->  PTS[u] and PTS[v] have exactly one common point
  (the second statement through the test `x ≠ 0 ∧ x &&& (x-1) = 0` for a single bit).
  The lemma turning `calcRow` into these bit statements is not in this file yet.
-/
namespace C41

/-- Point mask stored at leaf `w` of the table. -/
def ptsOf (w : Nat) : Nat :=
  match TAB.get 1024 w with
  | .leaf _ _ p => p
  | .node _ _ => 0

/-- Fold over the point masks: collect the indices disjoint from `pv` and those meeting it in one point. -/
def calcRow (pv : Nat) : List Nat → Nat → Nat → Nat → Nat × Nat
  | [], _, a0, a1 => (a0, a1)
  | pu :: l, u, a0, a1 =>
    force (Nat.land pu pv) fun x =>
    match x with
    | 0 => force (Nat.lor a0 (Nat.pow 2 u)) fun a0' => force (Nat.add u 1) fun u' => calcRow pv l u' a0' a1
    | y+1 =>
      bif Nat.beq (Nat.land (y+1) y) 0 then
        force (Nat.lor a1 (Nat.pow 2 u)) fun a1' => force (Nat.add u 1) fun u' => calcRow pv l u' a0 a1'
      else force (Nat.add u 1) fun u' => calcRow pv l u' a0 a1

def pairEq (a b : Nat × Nat) : Bool := Nat.beq a.1 b.1 && Nat.beq a.2 b.2

def rowOK (v : Nat) : Bool := pairEq (calcRow (ptsOf v) PTS 0 0 0) (rowOf v)

/-- `rowOK` for the rows `s, s+1, ..., s+n-1`. -/
def rowsOK : Nat → Nat → Bool
  | _, 0 => true
  | s, n+1 => rowOK s && force (Nat.add s 1) fun s' => rowsOK s' n

theorem rowsOK_spec : ∀ (n s : Nat), rowsOK s n = true → ∀ v, s ≤ v → v < s + n → rowOK v = true
  | 0, s, _, v, h1, h2 => by omega
  | n+1, s, h, v, h1, h2 => by
    simp only [rowsOK, force_eq, Bool.and_eq_true] at h
    by_cases hv : v = s
    · subst hv; exact h.1
    · exact rowsOK_spec n (s+1) h.2 v (by omega) (by omega)

/-- The list `PTS` agrees with the point masks stored in the table (entries `u, u+1, ...`). -/
def ptsListOK : List Nat → Nat → Bool
  | [], _ => true
  | p :: l, u => Nat.beq (ptsOf u) p && force (Nat.add u 1) fun u' => ptsListOK l u'

end C41
