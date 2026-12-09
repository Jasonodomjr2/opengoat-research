import Windows
import Boundary

namespace NinePath.Pentagon

/-- A vertex five edges from the fifth vertex of the path suffices. -/
theorem eleven_from_middle {V : Type*} [Fintype V] {G : SimpleGraph V} (conn : G.Connected)
    (sq : SquareFree G) {H : Finset V} (high : ∀ v∈H, 4 ≤ localIndep G H v)
    {f : Nat → V} (e : Emb G H (seed 10) f) (mid : ∃ z, G.dist z (f 4) = 5) :
    InducedPathOn G 11 := by
  obtain ⟨h,hb,k,hk,z,fn,fit⟩ := attachment_from_middle conn e mid
  by_cases zero : h=0
  · subst h; exact on_path conn sq high hk fit
  have pass : ∃ data, entry h k data = true := by
    have hs : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl
    all_goals simp only [KeyOK,if_false,reduceCtorEq] at hk
    · exact all1 k hk.1 hk.2
    · exact all2 k hk.1 hk.2
    · exact all3 k hk.1 hk.2
    · exact all4 k hk.1 hk.2
    · exact all5 k hk.1 hk.2
  obtain ⟨_,ok⟩ := pass
  exact entry_sound conn sq high fit ok

/-- In the absence of an eleven-vertex path, this middle vertex reaches
    every vertex of the whole graph in at most four steps. -/
theorem midpoint_covers {V : Type*} [Fintype V] {G : SimpleGraph V} (conn : G.Connected)
    (sq : SquareFree G) {H : Finset V} (high : ∀ v∈H, 4 ≤ localIndep G H v)
    {f : Nat → V} (e : Emb G H (seed 10) f) (no : ¬InducedPathOn G 11)
    (v : V) : G.dist (f 4) v ≤ 4 := by
  by_contra! far
  obtain ⟨q,_,_,levels⟩ := initial_line conn (f 4) v
  exact no (eleven_from_middle conn sq high e ⟨q 5,SimpleGraph.dist_comm.trans (levels 5 (by omega))⟩)

theorem eleven_of_average_six_radius_at_least_five {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (conn : G.Connected) (rad : 5 ≤ G.radius.toNat)
    (noC4 : NoFourCycle G)
    (density : 6 * Fintype.card V ≤ ∑ v, localIndep G Finset.univ v) : InducedPathOn G 11 := by
  obtain ⟨H,high,p⟩ := core_ten_of_average_six G noC4 density
  obtain ⟨f,e⟩ := p
  by_contra no
  obtain ⟨v,hv⟩ := radius_five_vertex conn rad (f 4)
  have bound := midpoint_covers conn (squareFree_of_noFourCycle noC4) high e no v
  rw [SimpleGraph.dist_comm] at hv
  omega

theorem conjecture133_k6_radius5 {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (conn : G.Connected) (radius : G.radius = 5)
    (noC4 : NoFourCycle G)
    (k : (∑ v, localIndep G Finset.univ v) / Fintype.card V = 6) : InducedPathOn G 11 := by
  apply eleven_of_average_six_radius_at_least_five G conn (by rw [radius]; decide) noC4
  rw [← k]
  exact Nat.div_mul_le_self _ _

/-- A small diagram exhibiting an actual reroute around a pentagon. -/
example : copyOK ((((seed 10).push [3,9]).push [4,9]).push [5]) 11
    (fun i => [0,1,2,3,10,9,8,7,6,5,12][i]?.getD 0) = true := by native_decide

#print axioms conjecture133_k6_radius5
end NinePath.Pentagon
