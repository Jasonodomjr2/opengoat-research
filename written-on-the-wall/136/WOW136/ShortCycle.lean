import WOW136.LowerGirth
import WOW136.BFSTree

namespace WOW136.Graph
variable {V : Type} {G : Graph V}

/-- In the rooted breadth-first tree, a non-tree edge of the cycle has both
ends below the leaf layer. Its two parent chains meet at the root. -/
theorem shortRadiusBound {p : Nat → V} {g r : Nat} (cycle : G.Cycle p g)
    (hg : G.IsGirth g) (D : G.Metric) {c : V} (hc : Center D c r)
    (leaves : ∀ y, D.d c y = r → ∃ a, G.LeafAt y a) : g / 2 < r := by
  let T := pickBFS D c
  obtain ⟨i, j, hi, hj, _, edge, off⟩ := T.exists_offTree_cycle_edge cycle
  have inside (k : Nat) (hk : k < g) : D.d (p k) c < r := by
    rw [D.symm]
    apply Nat.lt_of_le_of_ne (hc.bound _)
    intro far
    have onRing : cycle.ring.p k = p k := by
      change p (k % g) = p k
      rw [Nat.mod_eq_of_lt hk]
    exact notLeafOnCycle cycle.ring k (onRing ▸ leaves _ far)
  have bound := T.offTree_cycle hg edge off (Nat.le_refl _) (Nat.le_refl _)
    ((T.endRoot _).trans (T.endRoot _).symm)
  have first := inside i hi
  have second := inside j hj
  omega

/-- The one-page shortest-cycle proof of Ermelinda DeLaViña's Theorem 3.
The same cycle attachment argument applies for every girth at least five,
including the extremal case g = 2r - 1. -/
theorem shortTheorem3 {g r : Nat} (hg : G.IsGirth g) (D : G.Metric) {c : V}
    (hc : Center D c r) (leaves : ∀ y, D.d c y = r → ∃ a, G.LeafAt y a) :
    G.HasPath (g + 1) := by
  obtain ⟨_, cycle⟩ := hg.attained
  have radiusBound := shortRadiusBound cycle hg D hc leaves
  obtain ⟨y, far⟩ := hc.minimal c
  obtain ⟨_, leaf⟩ := leaves y (Nat.le_antisymm (hc.bound y) far)
  by_cases large : 5 ≤ g
  · exact long_path_large_girth cycle.ring hg large D hc (by omega) leaf
  · have three := cycle.size
    exact (leaf_path D hc (by omega) leaf).shrink (by omega)

end WOW136.Graph
