import Double34
import ZeroSum

namespace Packing43.Upgrade.ThirtyFour
open Finset

theorem eightShape (B : Idx → Finset Pt)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (cap : ∀ x, (pen B x).card ≤ 6)
    (test : No13) (one : (∑ x, z B x) = 1)
    (eight : (zeroRows B).card = 8) :
    (∀ i, g B i - 1 = charge B i) ∧ (∀ x ∈ good B, q B x = 5) := by
  have minq : ∀ x ∈ good B, 5 ≤ q B x :=
    fun x hx => (poolSmall B size linear cap test x hx).2
  have t := penaltyBudget B size linear cap one.le minq
  have h := zeroSum B size linear cap one.le one
  have ar : ∀ d : Fin 3, ∀ b : Fin 2,
      let p := if b.val = 0 then d.val * (d.val - 1) else d.val*d.val + 1 - 2*d.val
      d.val - 1 ≤ p ∧ (d.val - 1 = p → d.val - 1 ≤ b.val) := by decide
  have row (i : Idx) : g B i - 1 ≤ penalty B i ∧
      (g B i - 1 = penalty B i → g B i - 1 ≤ charge B i) :=
    ar ⟨_,Nat.lt_succ_of_le (doubleLimit B size linear cap minq one i)⟩
       ⟨_,Nat.lt_succ_of_le ((chargeLimit B i).trans one.le)⟩
  have lo : ∀ i ∈ (univ : Finset Idx), g B i - 1 ≤ penalty B i := fun i _ => (row i).1
  have v := sum_le_sum lo
  have eq := (sum_eq_sum_iff_of_le lo).mp (by omega)
  have ub : ∀ i ∈ (univ : Finset Idx), g B i - 1 ≤ charge B i :=
    fun i hi => (row i).2 (eq i hi)
  have := totalCharge B one.le
  refine ⟨fun i => (sum_eq_sum_iff_of_le ub).mp (by omega) i (mem_univ _),?_⟩
  intro x hx
  have := single_le_sum (f := fun y => q B y - 5) (fun _ _ => Nat.zero_le _) hx
  have := minq x hx
  omega

end Packing43.Upgrade.ThirtyFour
#print axioms Packing43.Upgrade.ThirtyFour.eightShape
