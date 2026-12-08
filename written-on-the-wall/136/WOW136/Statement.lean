import WOW136.Manuscript
import WOW136.Interface

namespace WOW136
open SimpleGraph
variable {V : Type} (G : SimpleGraph V)

/-- Corollary 4 for each specified center; the inequality uses integer
cross-multiplication, exactly equivalent to its rational version. -/
theorem singleCenter [Fintype V] (hc : G.Connected) (cyc : ¬G.IsAcyclic)
    {c : V} (cc : c∈G.center) :
    G.girth+1 ≤ pathOrder G * radialDegree G c :=
  Interface.singleCenter G (@Graph.manuscriptTheorem3 V) hc cyc cc

/-- Graffiti.pc, Written on the Wall II, Conjecture 136, with the manuscript's
finite, simple, connected, cyclic domain and union of all radial circles. -/
theorem conjecture136 [Fintype V] (hc : G.Connected) (cyc : ¬G.IsAcyclic) :
    G.girth+1 ≤ pathOrder G * allRadialDegree G :=
  Interface.conjecture136 G (@Graph.manuscriptTheorem3 V) hc cyc

/-- The manuscript's stronger leaf-circle result, exposed directly in mathlib
terms and with the conclusion certified as an induced path embedding. -/
theorem leafCircle [Fintype V] (hc : G.Connected) (cyc : ¬G.IsAcyclic)
    {c : V} (cc : c∈G.center) (leaves : ∀ v,G.dist c v=G.radius.toNat →
      ∃ a,G.Adj v a ∧ ∀ z,G.Adj v z → z=a) :
    Nonempty (pathGraph (G.girth+1) ↪g G) :=
  Interface.leafCircle G (@Graph.manuscriptTheorem3 V) hc cyc cc leaves

/-- Corollary 5, a consequence of the leaf-circle theorem in its tight case. -/
theorem corollary5 [Fintype V] (hc : G.Connected) (cyc : ¬G.IsAcyclic)
    {c : V} (cc : c∈G.center) (hgr : G.girth+1=2*G.radius.toNat)
    (leaves : ∀ v,G.dist c v=G.radius.toNat → ∃ a,G.Adj v a ∧ ∀ z,G.Adj v z → z=a) :
    Nonempty (pathGraph (2*G.radius.toNat) ↪g G) :=
  Interface.corollary5 G (@Graph.manuscriptTheorem3 V) hc cyc cc hgr leaves

/-- Literal rational-division formulation of Conjecture 136. -/
theorem conjecture136_rational [Fintype V] (hc : G.Connected) (cyc : ¬G.IsAcyclic) :
    ((G.girth : ℚ)+1)/(allRadialDegree G : ℚ) ≤ (pathOrder G : ℚ) :=
  Interface.conjecture136_rational G (@Graph.manuscriptTheorem3 V) hc cyc

end WOW136
