import ExtSpec41
import ExtTabC
import ExtComplC
/-
  ExtFinal41: the facts about the extended catalogue used by the soundness proof of the deleted-block
  engine.  (Jasonodomjr2 / Claude.)
-/
namespace C41
open Finset

/-- Completeness: every 6-subset of the 34 chart points which meets each grid block at most once is a
    partial row of the catalogue. -/
theorem ext_complete (T : Nat) (hb : ∀ i, bits T i → i < 34)
    (hc : ((Finset.range 34).filter (fun i => T.testBit i = true)).card = 6)
    (hg : ∀ g ∈ GRIDM, T &&& g = 0 ∨ Single (T &&& g)) : ∃ t, t < NX ∧ extPts t = T :=
  dfs_sound T hb hg 34 0 0 6 rfl dfs_all (fun i hi => absurd hi (Nat.not_lt_zero i))
    (fun i hi => absurd hi (bits_zero i)) (by simpa using hc)

theorem xpt_spec (t : Nat) (ht : t < NX) :
    extPts t < 2 ^ 34 ∧ ∀ bp ∈ XPTL, (bits bp.2 t ↔ extPts t &&& bp.1 ≠ 0) :=
  tCheck_spec (tcheck_all t ht)

theorem bits_XFULL (t : Nat) : bits XFULL t ↔ t < NX := by
  unfold bits
  rw [XFULL_eq, Nat.testBit_two_pow_sub_one]
  simp [NX]

end C41
