import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import MaskMore41
/-
  ChartPts41: the row/column structure of the 34 chart points.  (Jasonodomjr2 / Claude.)

  Point `y < 16` is the cell in row `y / 4` and column `y % 4`; `16 + 2i + a` are the two extra points
  of row block `i`, `24 + 2j + a` those of column block `j`; `32, 33` lie on no grid block.
-/
namespace C41
open Finset

def rowIdx (y : Fin 34) : Option (Fin 4) :=
  if h : y.val < 16 then some ⟨y.val / 4, by omega⟩
  else if h2 : y.val < 24 then some ⟨(y.val - 16) / 2, by omega⟩ else none

def colIdx (y : Fin 34) : Option (Fin 4) :=
  if h : y.val < 16 then some ⟨y.val % 4, by omega⟩
  else if h2 : 24 ≤ y.val ∧ y.val < 32 then some ⟨(y.val - 24) / 2, by omega⟩ else none

/-- Signature of a chart point: its row block and its column block, if any. -/
def sigY (y : Fin 34) : Option (Fin 4) × Option (Fin 4) := (rowIdx y, colIdx y)

def rowBlock (i : Fin 4) : Finset (Fin 34) := univ.filter fun y => rowIdx y = some i
def colBlock (j : Fin 4) : Finset (Fin 34) := univ.filter fun y => colIdx y = some j

theorem mask_rowBlock : ∀ i : Fin 4, maskOf (rowBlock i) ∈ GRIDM := by decide +kernel
theorem mask_colBlock : ∀ j : Fin 4, maskOf (colBlock j) ∈ GRIDM := by decide +kernel

/-- Number of chart points with a given signature. -/
def fibY : Option (Fin 4) × Option (Fin 4) → Nat
  | (some _, some _) => 1
  | _ => 2

theorem fibY_card : ∀ t, (univ.filter fun y : Fin 34 => sigY y = t).card = fibY t := by decide +kernel

end C41
