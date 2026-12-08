import Std
/-!
Formal verification accompanying Ermelinda DeLaViña's
"An induced path bound in terms of girth and the degrees on radial circles",
October 28, 2026. The mathematical proof is credited to DeLaViña.
Vertex sequences use indices 0,...,n-1. Values of the sequence outside this
range are immaterial. Path order and cycle length both count vertices.
-/
namespace WOW136

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x

namespace Graph

variable {V : Type} (G : Graph V)

structure Segment (p : Nat → V) (n : Nat) : Prop where
  distinct : ∀ i j, i < n → j < n → p i = p j → i = j
  next : ∀ i, i + 1 < n → G.adj (p i) (p (i+1))

structure Cycle (p : Nat → V) (n : Nat) : Prop extends G.Segment p n where
  size : 3 ≤ n
  close : G.adj (p (n-1)) (p 0)

structure InducedPath (p : Nat → V) (n : Nat) : Prop extends G.Segment p n where
  noChord : ∀ i j, i + 1 < j → j < n → ¬ G.adj (p i) (p j)

def HasPath (n : Nat) := ∃ p, G.InducedPath p n

/-- A shortest cycle exists, and every simple cycle is at least this long. -/
structure IsGirth (g : Nat) : Prop where
  attained : ∃ p, G.Cycle p g
  least : ∀ p k, G.Cycle p k → g ≤ k

theorem chord_bound {p : Nat → V} {n i j g : Nat} (hg : G.IsGirth g)
    (hs : G.Segment p n) (hij : i + 1 < j) (hj : j < n)
    (edge : G.adj (p i) (p j)) : g ≤ j-i+1 := by
  apply hg.least (fun k => p (i+k))
  refine ⟨⟨?_, ?_⟩, by omega, ?_⟩
  · intro a b ha hb eq
    have := hs.distinct (i+a) (i+b) (by omega) (by omega) eq
    omega
  · intro a ha
    exact hs.next (i+a) (by omega)
  · simpa [show i + (j-i) = j by omega] using G.symm edge

theorem shortestCycle_path (g : Nat) (hg : G.IsGirth g) : G.HasPath (g-1) := by
  obtain ⟨p, hp⟩ := hg.attained
  refine ⟨p, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro i j hi hj h
    exact hp.distinct i j (by omega) (by omega) h
  · intro i hi
    exact hp.next i (by omega)
  · intro i j hs hj he
    have := chord_bound G hg hp.toSegment hs (by omega) he
    omega

/-- The inequality is cross-multiplied, so no integer division can weaken it. -/
theorem degree_at_least_two {g d : Nat} (hg : G.IsGirth g) (hd : 2 ≤ d) :
    ∃ n, G.HasPath n ∧ g + 1 ≤ n*d := by
  obtain ⟨p, hp⟩ := hg.attained
  have h3 := hp.size
  refine ⟨g-1, shortestCycle_path G g hg, ?_⟩
  have h := Nat.mul_le_mul_left (g-1) hd
  omega

/-- The combinatorial step (2) of DeLaViña's Lemma 6. Applied to a periodic
predicate on natural indices, it gives two supported vertices two steps apart. -/
theorem two_apart (S : Nat → Prop) (cover : ∀ i, S i ∨ S (i+1)) :
    ∃ i, S i ∧ S (i+2) := by
  classical
  apply Classical.byContradiction
  intro hn
  have h (a : Nat) (ha : S a) : ¬ S (a+2) := fun hb => hn ⟨a,ha,hb⟩
  obtain ⟨a, ha⟩ : ∃ a, S a := (cover 0).elim (fun x => ⟨0,x⟩) (fun x => ⟨1,x⟩)
  have h2 := h a ha
  have h1 := (cover (a+1)).resolve_right h2
  have h3 := (cover (a+2)).resolve_left h2
  exact h (a+1) h1 h3

end Graph
end WOW136
