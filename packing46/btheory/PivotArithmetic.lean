import Std

/-! Numerical obstruction for the all-triangles case in a hypothetical
    symmetric 46_7 configuration. Geometric reduction and determinant
    factorizations are given in Pivot.md. -/

namespace Packing46.PivotArithmetic

-- Direct Laplace expansion, using signed entries.
def det3 (a b c d e f g h i : Int) : Int :=
  a * (e*i - f*h) - b * (d*i - f*g) + c * (d*h - e*g)

def edge (n : Fin 64) (i : Nat) : Int :=
  if n.val.testBit i then 1 else -1

-- Determinant of 27I minus a signed K4. The six off-diagonal entries
-- in the upper triangle are chosen independently.
def signed (n : Fin 64) : Int :=
  let a := edge n 0
  let b := edge n 1
  let c := edge n 2
  let d := edge n 3
  let e := edge n 4
  let f := edge n 5
  27 * det3 27 d e d 27 f e f 27
  - a * det3 a d e b 27 f c f 27
  + b * det3 a 27 e b d f c e 27
  - c * det3 a 27 d b d 27 c e f

def d4 (i : Fin 3) : Nat :=
  match i.val with
  | 0 => 24*28^3
  | 1 => 30*26^3
  | _ => (27^2-5)*(27^2-1)

-- The four values from the six-vertex spectra.
def d6 (i : Fin 4) : Nat :=
  match i.val with
  | 0 => 24*30*27^4
  | 1 => 24*26*27^2*29^2
  | 2 => 24*30*24*28^3
  | _ => (24*30)^3

-- det(N Nᵀ) = 49/3 times the determinant of 6I minus the point leave.
def gram (u v : Nat) : Nat := 49 * 7^3 * 48^7 * (24*28^3) * u * v

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem signed_values : ∀ n : Fin 64, ∃ i : Fin 3, signed n = (d4 i : Int) := by
  decide +kernel

theorem residue : ∀ i : Fin 3, ∀ j : Fin 4, ∀ r : Fin 17,
    (r.val * r.val) % 17 ≠ gram (d4 i) (d6 j) % 17 := by
  decide +kernel

theorem impossible (i : Fin 3) (j : Fin 4) (m : Nat) :
    m * m ≠ gram (d4 i) (d6 j) := by
  intro eq
  let r : Fin 17 := ⟨m % 17, Nat.mod_lt _ (by decide)⟩
  apply residue i j r
  change (m % 17 * (m % 17)) % 17 = _
  rw [← Nat.mul_mod, eq]

theorem all_signs_impossible (n : Fin 64) (j : Fin 4) (m : Nat) :
    m * m ≠ gram (signed n).toNat (d6 j) := by
  obtain ⟨i, hi⟩ := signed_values n
  rw [hi, Int.toNat_natCast]
  exact impossible i j m

end Packing46.PivotArithmetic

#print axioms Packing46.PivotArithmetic.signed_values
#print axioms Packing46.PivotArithmetic.residue
#print axioms Packing46.PivotArithmetic.all_signs_impossible
