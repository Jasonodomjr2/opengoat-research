import GridAtoms
import GridBand

/- Jasonodomjr2 with ChatGPT.
   Check the completion of a class of mutually disjoint grid rows.
   A node either branches on a named admissible row, shows that there
   are too few candidates, rules out an internal 3-coloring, or proves
   a lower bound on the number of misses. A band of two cells can
   contain at most one selected row. -/
namespace Packing43.Mixed

inductive Plan where
  | few
  | cap (t : ℕ)
  | band (k q data : ℕ)
  | paint (order : List ℕ)
  | split (v : Atom) (yes no : Plan)

def audit (D : List TRow) : Plan → ℕ → ℕ → List TRow → Bool
  | .few, m, n, _ => decide (Seeds.thin 18 m < n)
  | .cap t, m, n, _ => decide (3 + discount D m t < n*t)
  | .band k q data, m, n, _ => decide (3 + bandLimit D m k q data < n*(k+1))
  | .paint order, _, _, L => paintTest L order
  | .split v yes no, m, n, L =>
      audit D yes (m &&& adj v.row) (n-1) (v.row :: L) &&
      audit D no (eraseBit m v.row) n L

def verify (D : List TRow) (p : Plan) : Bool :=
  decide (D.map idNum).Nodup && audit D p (candidates D) (18 - D.length) []

def checkBlock : List (List TRow) → List Plan → Bool
  | [], _ => true
  | _::_, [] => false
  | d::ds, p::ps => verify d p && checkBlock ds ps

def Blocked (ds : List (List TRow)) := ∀ d ∈ ds, ∃ p, verify d p = true

theorem checked {ds : List (List TRow)} (ps : List Plan) (h : checkBlock ds ps = true) :
    Blocked ds := by
  induction ds generalizing ps with
  | nil => simp [Blocked]
  | cons d ds ih =>
    cases ps with
    | nil => simp [checkBlock] at h
    | cons p ps =>
      rw [checkBlock, Bool.and_eq_true] at h
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact ⟨p,h.1⟩
      · exact ih ps h.2 e he

theorem appBlocked {a b : List (List TRow)} (ha : Blocked a) (hb : Blocked b) :
    Blocked (a ++ b) := by
  intro d hd
  exact (List.mem_append.mp hd).elim (ha d) (hb d)

end Packing43.Mixed
