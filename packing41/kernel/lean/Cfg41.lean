import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import DelSound41
/-
  Cfg41: the chart form of a NoCore configuration.  (Jasonodomjr2 / Claude.)

  Five classes (the five points of the anchor block other than the two grid points).  Class `k` has
  core rows `R k` (catalogue rows), deleted blocks `D k` (point masks of partial rows) and a cap
  `cap k` (3 or 4, sum 18).  `miss k T` is the number of grid blocks and core rows outside class `k`
  which are disjoint from the deleted block `T`.
-/
namespace C41
open Finset

structure Cfg where
  R : Fin 5 → Finset Nat
  D : Fin 5 → List Nat
  cap : Fin 5 → Nat

def Cfg.miss (c : Cfg) (k : Fin 5) (T : Nat) : Nat :=
  (GRIDM.filter fun g => decide (T &&& g = 0)).length +
    ∑ k' : Fin 5, if k' = k then 0 else ((c.R k').filter fun r => T &&& ptsOf r = 0).card

structure CfgOK (c : Cfg) : Prop where
  lt : ∀ k, ∀ r ∈ c.R k, r < 1944
  disj : ∀ k, ∀ r ∈ c.R k, ∀ r' ∈ c.R k, r ≠ r' → ptsOf r &&& ptsOf r' = 0
  meet : ∀ k k', k ≠ k' → ∀ r ∈ c.R k, ∀ r' ∈ c.R k', Single (ptsOf r &&& ptsOf r')
  dpart : ∀ k, ∀ T ∈ c.D k, (∀ i, bits T i → i < 34) ∧ Card6 T ∧
    ∀ g ∈ GRIDM, T &&& g = 0 ∨ Single (T &&& g)
  down : ∀ k, ∀ T ∈ c.D k, ∀ r ∈ c.R k, T &&& ptsOf r = 0
  dpair : ∀ k, (c.D k).Pairwise fun T T' => T &&& T' = 0
  doth : ∀ k k', k ≠ k' → ∀ T ∈ c.D k, ∀ r ∈ c.R k', T &&& ptsOf r = 0 ∨ Single (T &&& ptsOf r)
  ddel : ∀ k k', k ≠ k' → ∀ T ∈ c.D k, ∀ T' ∈ c.D k', T &&& T' = 0 ∨ Single (T &&& T')
  miss1 : ∀ k, ∀ T ∈ c.D k, 1 ≤ c.miss k T
  budget : ∑ k, ((c.D k).map (c.miss k)).sum ≤ 5
  cap_eq : ∀ k, (c.R k).card + (c.D k).length = c.cap k
  cap34 : ∀ k, c.cap k = 3 ∨ c.cap k = 4
  cap_sum : ∑ k, c.cap k = 18

/-- The same configuration with the classes renumbered. -/
def Cfg.reindex (c : Cfg) (e : Equiv.Perm (Fin 5)) : Cfg :=
  ⟨fun k => c.R (e k), fun k => c.D (e k), fun k => c.cap (e k)⟩

theorem Cfg.miss_reindex (c : Cfg) (e : Equiv.Perm (Fin 5)) (k : Fin 5) (T : Nat) :
    (c.reindex e).miss k T = c.miss (e k) T := by
  unfold Cfg.miss Cfg.reindex
  congr 1
  rw [← Equiv.sum_comp e (fun k'' => if k'' = e k then 0 else
    ((c.R k'').filter fun r => T &&& ptsOf r = 0).card)]
  refine Finset.sum_congr rfl fun k' _ => ?_
  simp only [e.injective.eq_iff]

theorem CfgOK.reindex {c : Cfg} (h : CfgOK c) (e : Equiv.Perm (Fin 5)) : CfgOK (c.reindex e) where
  lt := fun k => h.lt (e k)
  disj := fun k => h.disj (e k)
  meet := fun k k' hne => h.meet (e k) (e k') (fun he => hne (e.injective he))
  dpart := fun k => h.dpart (e k)
  down := fun k => h.down (e k)
  dpair := fun k => h.dpair (e k)
  doth := fun k k' hne => h.doth (e k) (e k') (fun he => hne (e.injective he))
  ddel := fun k k' hne => h.ddel (e k) (e k') (fun he => hne (e.injective he))
  miss1 := fun k T hT => by
    rw [Cfg.miss_reindex]
    exact h.miss1 (e k) T hT
  budget := by
    have : ∑ k, (((c.reindex e).D k).map ((c.reindex e).miss k)).sum =
        ∑ k, ((c.D (e k)).map (c.miss (e k))).sum := by
      refine Finset.sum_congr rfl fun k _ => ?_
      show ((c.D (e k)).map ((c.reindex e).miss k)).sum = _
      congr 1
      exact List.map_congr_left fun T _ => Cfg.miss_reindex c e k T
    rw [this, Equiv.sum_comp e (fun k => ((c.D k).map (c.miss k)).sum)]
    exact h.budget
  cap_eq := fun k => h.cap_eq (e k)
  cap34 := fun k => h.cap34 (e k)
  cap_sum := by
    show ∑ k, c.cap (e k) = 18
    rw [Equiv.sum_comp e c.cap]
    exact h.cap_sum

end C41
