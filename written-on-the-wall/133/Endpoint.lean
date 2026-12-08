import Std

/-! Endpoint spacing for Written on the Wall II, #133.
The edge relation is undirected. Cycles are simple and may have chords.
Indices along the induced path start at its endpoint. -/
namespace WOW133

variable {V : Type} (A : V → V → Prop)

def SimpleCycle (m : Nat) (v : Nat → V) : Prop :=
  (∀ i j, i < j → j < m → v i ≠ v j) ∧
  (∀ i, i+1 < m → A (v i) (v (i+1))) ∧ A (v (m-1)) (v 0)

def NoShort (g : Nat) : Prop :=
  ∀ m, 4 ≤ m → m < g → ∀ v, ¬ SimpleCycle A m v

structure PathSegment (p : Nat → V) (n : Nat) : Prop where
  distinct : ∀ i j, i < j → j < n → p i ≠ p j
  edge : ∀ i, i+1 < n → A (p i) (p (i+1))

def Outside (p : Nat → V) (n : Nat) (x : V) : Prop :=
  ∀ i, i < n → x ≠ p i

variable {A} {p : Nat → V} {n : Nat}

/-- A neighbor of the endpoint meeting the path again at index i closes an
(i+2)-cycle. The first attachment at index 1 is handled separately in the
paper by omitting the clique of the path's first edge. -/
theorem first_gap {g i : Nat} {x : V} (h : NoShort A g)
    (P : PathSegment A p n) (hi : i < n) (hpos : 2 ≤ i)
    (outside : Outside p n x) (hin : A (p i) x) (hout : A x (p 0)) :
    g ≤ i+2 := by
  have ii : ¬ i+1 ≤ i := by omega
  apply Nat.le_of_not_gt
  intro short
  let v := fun t => if t ≤ i then p t else x
  apply h (i+2) (by omega) short v
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab hb
    by_cases hbi : b ≤ i
    · simpa (disch := omega) [v, hbi, show a ≤ i by omega] using P.distinct a b hab (by omega)
    · simpa (disch := omega) [v, hbi, show a ≤ i by omega] using Ne.symm (outside a (by omega))
  · intro t ht
    by_cases hti : t+1 ≤ i
    · simpa (disch := omega) [v, hti, show t ≤ i by omega] using P.edge t (by omega)
    · have : t = i := by omega
      subst t
      simpa (disch := omega) [v, ii] using hin
  · simpa (disch := omega) [v, ii] using hout

/-- Distinct outside neighbors blocked at indices i ≤ j close a cycle through
both neighbors and the endpoint, even when the two indices coincide. -/
theorem successive_gap {g i j : Nat} {x y : V} (h : NoShort A g)
    (P : PathSegment A p n) (hi : 0 < i) (hij : i ≤ j) (hj : j < n)
    (ox : Outside p n x) (oy : Outside p n y) (xy : x ≠ y)
    (x0 : A (p 0) x) (xi : A x (p i)) (jy : A (p j) y) (y0 : A y (p 0)) :
    g ≤ (j-i)+4 := by
  let d := j-i
  have hd : i+d = j := by dsimp [d]; omega
  apply Nat.le_of_not_gt
  intro short
  have d1 : ¬ d+1 ≤ d := by omega
  have d2 : ¬ d+2 ≤ d := by omega
  have d3 : ¬ d+3 ≤ d := by omega
  -- Sequence: p_i, ..., p_j, y, p_0, x, then back to p_i.
  let v := fun t => if t ≤ d then p (i+t) else if t = d+1 then y
    else if t = d+2 then p 0 else x
  apply h (d+4) (by omega) short v
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab hb
    by_cases ha : a ≤ d
    · by_cases hbb : b ≤ d
      · simpa (disch := omega) [v, d1, d2, d3, ha, hbb] using P.distinct (i+a) (i+b) (by omega) (by omega)
      · by_cases b1 : b = d+1
        · simpa (disch := omega) [v, d1, d2, d3, ha, hbb, b1] using Ne.symm (oy (i+a) (by omega))
        · by_cases b2 : b = d+2
          · simpa (disch := omega) [v, d1, d2, d3, ha, hbb, b1, b2] using Ne.symm (P.distinct 0 (i+a) (by omega) (by omega))
          · simpa (disch := omega) [v, d1, d2, d3, ha, hbb, b1, b2] using Ne.symm (ox (i+a) (by omega))
    · have cases : (a = d+1 ∧ b = d+2) ∨ (a = d+1 ∧ b = d+3) ∨
            (a = d+2 ∧ b = d+3) := by omega
      rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simpa (disch := omega) [v, d1, d2, d3] using oy 0 (by omega)
      · simpa (disch := omega) [v, d1, d2, d3] using Ne.symm xy
      · simpa (disch := omega) [v, d1, d2, d3] using Ne.symm (ox 0 (by omega))
  · intro t ht
    by_cases htd : t < d
    · simpa (disch := omega) [v, d1, d2, d3, show t ≤ d by omega, show t+1 ≤ d by omega, Nat.add_assoc]
        using P.edge (i+t) (by omega)
    · have cases : t = d ∨ t = d+1 ∨ t = d+2 := by omega
      rcases cases with rfl | rfl | rfl
      · simpa (disch := omega) [v, d1, d2, d3, hd] using jy
      · simpa (disch := omega) [v, d1, d2, d3] using y0
      · simpa (disch := omega) [v, d1, d2, d3] using x0
  · simpa (disch := omega) [v, d1, d2, d3] using xi

/-- Packed indices of blockers give a lower bound on the path order. -/
theorem packing (b : Nat → Nat) (m s n : Nat) (hm : 0 < m)
    (first : s+2 ≤ b 0) (step : ∀ t, t+1 < m → b t+s ≤ b (t+1))
    (last : b (m-1) < n) : m*s+3 ≤ n := by
  have bound (t : Nat) (ht : t < m) : (t+1)*s+2 ≤ b t := by
    induction t with
    | zero => simpa using first
    | succ t ih =>
      have a := ih (by omega)
      have c := step t (by omega)
      rw [Nat.succ_mul]
      omega
  have a := bound (m-1) (by omega)
  have e : m-1+1=m := by omega
  rw [e] at a
  omega

theorem radius_conclusion {p r k m : Nat} (core : k / 2 ≤ m)
    (spacing : m*4+3 ≤ p) (classicalBound : 2*r ≤ p+1) : r+k ≤ p := by
  omega

#print axioms first_gap
#print axioms successive_gap
#print axioms packing
#print axioms radius_conclusion
end WOW133
