import WOW136.RootDistances
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.ConcreteColorings
import Mathlib.Algebra.Order.Field.Rat
namespace WOW136
open SimpleGraph
variable {V : Type} (G : SimpleGraph V)

private def graph : Graph V := ⟨G.Adj,fun e => G.symm e,G.loopless⟩

private noncomputable def metric (h : G.Connected) : (graph G).Metric where
  d := G.dist
  zero _ _ := h.dist_eq_zero_iff
  symm _ _ := G.dist_comm
  one _ _ := G.dist_eq_one_iff_adj
  tri _ _ _ := h.dist_triangle
  down x y ne := by
    obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist x y
    cases p with
    | nil => exact (ne rfl).elim
    | @cons _ w _ hw q =>
      refine ⟨w,hw,?_⟩
      have a := G.dist_le q
      have b : G.dist x y ≤ G.dist x w + G.dist w y := h.dist_triangle
      have c := G.dist_eq_one_iff_adj.mpr hw
      simp only [Walk.length_cons] at hp
      omega

private theorem exists_arc (p : Nat → V) (i n : Nat)
    (h : ∀ j,j<n → G.Adj (p (i+j)) (p (i+j+1))) :
    ∃ w : G.Walk (p i) (p (i+n)), w.length=n ∧
      (∀ j,j≤n → w.getVert j=p (i+j)) ∧
      (∀ e∈w.edges, ∃ j<n, e=s(p (i+j),p (i+j+1))) := by
  induction n generalizing i with
  | zero => exact ⟨.nil,rfl,fun j hj => by simp [show j=0 by omega],by simp⟩
  | succ n ih =>
    obtain ⟨q,len,atq,edges⟩ := ih (i+1) (fun j hj => by
      simpa only [show i+1+j=i+(j+1) by omega] using h (j+1) (by omega))
    have eq : i+(n+1)=i+1+n := by omega
    rw [eq]
    refine ⟨.cons (h 0 (by omega)) q,by simp [len],?_,?_⟩
    · intro j hj
      cases j with
      | zero => simp
      | succ j => simpa only [Walk.getVert_cons_succ,show i+(j+1)=i+1+j by omega] using atq j (by omega)
    · intro e he
      rw [Walk.edges_cons,List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨0,by omega,rfl⟩
      · obtain ⟨j,hj,ej⟩ := edges _ he
        exact ⟨j+1,by omega,by simpa only [show i+1+j=i+(j+1) by omega] using ej⟩

private theorem girth_spec (cyc : ¬G.IsAcyclic) : (graph G).IsGirth G.girth := by
  constructor
  · obtain ⟨a,w,hw,len⟩ := G.exists_girth_eq_length.mpr cyc
    rw [len]
    have hl := hw.three_le_length
    refine ⟨w.getVert,⟨⟨?_,fun i hi => w.adj_getVert_succ (by omega)⟩,hl,?_⟩⟩
    · intro i j hi hj e
      exact hw.getVert_injOn' (by change i≤_; omega) (by change j≤_; omega) e
    · have h := w.adj_getVert_succ (i:=w.length-1) (by omega)
      simpa [graph,show w.length-1+1=w.length by omega] using h
  · intro p k hk
    have sz := hk.size
    obtain ⟨w,hw,hwv,hwe⟩ := exists_arc G p 0 (k-1) (fun j hj => by simpa [graph] using hk.next j (by omega))
    have path : w.IsPath := (Walk.IsPath.getVert_injOn_iff w).mp (by
      intro i hi j hj e
      change i≤w.length at hi
      change j≤w.length at hj
      rw [hwv i (by omega), hwv j (by omega)] at e
      exact hk.distinct i j (by omega) (by omega) (by simpa using e))
    have close : G.Adj (p (0+(k-1))) (p 0) := by simpa [graph] using hk.close
    have wc : (Walk.cons close w).IsCycle := (Walk.cons_isCycle_iff w close).2 ⟨path,by
      intro he
      obtain ⟨j,hj,eq⟩ := hwe _ he
      simp only [Nat.zero_add,Sym2.eq_iff] at eq
      rcases eq with ⟨e,_⟩ | ⟨e,e'⟩
      · have := hk.distinct (k-1) j (by omega) (by omega) e; omega
      · have := hk.distinct (k-1) (j+1) (by omega) (by omega) e
        have := hk.distinct 0 j (by omega) (by omega) e'; omega⟩
    have z := G.girth_le_length wc
    simp only [Walk.length_cons,hw] at z
    omega

private theorem induced_embedding {n : Nat} (ip : (graph G).HasPath n) :
    Nonempty (pathGraph n ↪g G) := by
  obtain ⟨p,h⟩ := ip
  refine ⟨⟨⟨fun i => p i, fun i j e => Fin.ext (h.distinct _ _ i.isLt j.isLt e)⟩,?_⟩⟩
  intro i j
  change G.Adj (p i) (p j) ↔ _
  rw [pathGraph_adj]
  constructor
  · intro e
    have ne : i.val ≠ j.val := fun eq => G.loopless _ (eq ▸ e)
    by_cases order : i.val<j.val
    · exact Or.inl (by
        by_contra! z
        exact h.noChord _ _ (by omega) j.isLt e)
    · exact Or.inr (by
        by_contra! z
        exact h.noChord _ _ (by omega) i.isLt (G.symm e))
  · rintro (e|e)
    · exact e ▸ h.next i (by omega)
    · exact G.symm (e ▸ h.next j (by omega))

/-- Largest number of vertices of a path appearing as an induced subgraph. -/
noncomputable def pathOrder [Fintype V] : Nat := by
  classical
  exact ((Finset.range (Fintype.card V+1)).filter
    (fun n => Nonempty (pathGraph n ↪g G))).sup id

private theorem le_pathOrder [Fintype V] {n : Nat} (h : (graph G).HasPath n) :
    n ≤ pathOrder G := by
  classical
  obtain ⟨e⟩ := induced_embedding G h
  have bound := Fintype.card_le_of_injective _ e.injective
  simp only [Fintype.card_fin] at bound
  apply Finset.le_sup (f:=id)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),⟨e⟩⟩

/-- Maximum ambient degree at distance radius from a specified center. -/
noncomputable def radialDegree [Fintype V] (c : V) : Nat := by
  classical
  exact (Finset.univ.filter (fun v => G.dist c v = G.radius.toNat)).sup (fun x => G.degree x)

/-- Maximum ambient degree on the union of radial circles of all centers. -/
noncomputable def allRadialDegree [Fintype V] : Nat := by
  classical
  exact (Finset.univ.filter (fun c => c ∈ G.center)).sup (radialDegree G)

private theorem center_spec [Fintype V] (hc : G.Connected) {c : V} (cc : c∈G.center) :
    Graph.Center (metric G hc) c G.radius.toNat := by
  letI : Nonempty V := ⟨c⟩
  have cr := (G.mem_center_iff _).1 cc
  constructor
  · intro x
    change (G.edist c x).toNat ≤ G.radius.toNat
    exact ENat.toNat_le_toNat (cr ▸ G.edist_le_eccent) (G.radius_ne_top_iff.mpr hc)
  · intro u
    obtain ⟨v,hv⟩ := G.exists_edist_eq_eccent_of_finite u
    refine ⟨v,?_⟩
    change G.radius.toNat ≤ (G.edist u v).toNat
    exact ENat.toNat_le_toNat (hv ▸ G.radius_le_eccent) (G.edist_ne_top_iff_reachable.mpr (hc u v))

private theorem degree_pos [Fintype V] [DecidableRel G.Adj] (hc : G.Connected)
    (cyc : ¬G.IsAcyclic) (v : V) : 0<G.degree v := by
  obtain ⟨p,hp⟩ := (girth_spec G cyc).attained
  have sz := hp.size
  have edge : G.Adj (p 0) (p 1) := hp.next 0 (by omega)
  have ⟨z,hz⟩ : ∃z,v≠z := by
    by_cases e : v=p 0
    · exact ⟨p 1,e ▸ edge.ne⟩
    · exact ⟨p 0,e⟩
  obtain ⟨w,hw,_⟩ := (metric G hc).down v z hz
  exact (G.degree_pos_iff_exists_adj v).2 ⟨w,hw⟩

/-- The leaf-circle statement in the indexed graph representation.
Both proofs instantiate this same proposition before conversion to mathlib. -/
abbrev Graph.LeafCircleArgument (V : Type) : Prop :=
  ∀ {H : Graph V} {g r : Nat}, H.IsGirth g → (D : H.Metric) → ∀ {c : V},
    Graph.Center D c r → (∀ y, D.d c y = r → ∃ a, H.LeafAt y a) → H.HasPath (g + 1)

namespace Interface

/-- Corollary 4 for each specified center; the inequality uses integer
cross-multiplication, exactly equivalent to its rational version. -/
theorem singleCenter [Fintype V] (argument : Graph.LeafCircleArgument V) (hc : G.Connected) (cyc : ¬G.IsAcyclic)
    {c : V} (cc : c∈G.center) :
    G.girth+1 ≤ pathOrder G * radialDegree G c := by
  classical
  have hg := girth_spec G cyc
  have cent := center_spec G hc cc
  have lower (x : V) (hx : G.dist c x=G.radius.toNat) : G.degree x ≤ radialDegree G c := by
    unfold radialDegree
    exact Finset.le_sup (f:=fun x : V => G.degree x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
  by_cases big : 2 ≤ radialDegree G c
  · obtain ⟨n,p,b⟩ := Graph.degree_at_least_two (graph G) hg big
    exact b.trans (Nat.mul_le_mul_right _ (le_pathOrder G p))
  · have leaves (y : V) (hy : G.dist c y=G.radius.toNat) : ∃ a,(graph G).LeafAt y a := by
      have pos := degree_pos G hc cyc y
      have l := lower y hy
      have one : (G.neighborFinset y).card=1 := by
        rw [G.card_neighborFinset_eq_degree]; omega
      obtain ⟨a,ha⟩ := Finset.card_eq_one.mp one
      have hx (w : V) : G.Adj y w ↔ w=a := by
        rw [←G.mem_neighborFinset,ha,Finset.mem_singleton]
      exact ⟨a,(hx a).2 rfl,fun w => (hx w).1⟩
    have path := argument hg (metric G hc) cent leaves
    obtain ⟨z,hz⟩ := cent.minimal c
    have exactR := Nat.le_antisymm (cent.bound z) hz
    have dp := degree_pos G hc cyc z
    have ld := lower z exactR
    have eq : radialDegree G c=1 := by omega
    simpa [eq] using le_pathOrder G path

/-- Graffiti.pc, Written on the Wall II, Conjecture 136, with the manuscript's
finite, simple, connected, cyclic domain and union of all radial circles. -/
theorem conjecture136 [Fintype V] (argument : Graph.LeafCircleArgument V) (hc : G.Connected) (cyc : ¬G.IsAcyclic) :
    G.girth+1 ≤ pathOrder G * allRadialDegree G := by
  classical
  letI : Nonempty V := hc.nonempty
  obtain ⟨c,cc⟩ := G.exists_eccent_eq_radius
  have inCenter : c∈G.center := cc
  have bound : radialDegree G c ≤ allRadialDegree G :=
    Finset.le_sup (f:=radialDegree G) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,inCenter⟩)
  exact (singleCenter G argument hc cyc inCenter).trans (Nat.mul_le_mul_left _ bound)

/-- The manuscript's stronger leaf-circle result, exposed directly in mathlib
terms and with the conclusion certified as an induced path embedding. -/
theorem leafCircle [Fintype V] (argument : Graph.LeafCircleArgument V) (hc : G.Connected) (cyc : ¬G.IsAcyclic)
    {c : V} (cc : c∈G.center) (leaves : ∀ v,G.dist c v=G.radius.toNat →
      ∃ a,G.Adj v a ∧ ∀ z,G.Adj v z → z=a) :
    Nonempty (pathGraph (G.girth+1) ↪g G) :=
  induced_embedding G (argument (girth_spec G cyc)
    (metric G hc) (center_spec G hc cc) leaves)

/-- Corollary 5, a consequence of the leaf-circle theorem in its tight case. -/
theorem corollary5 [Fintype V] (argument : Graph.LeafCircleArgument V) (hc : G.Connected) (cyc : ¬G.IsAcyclic)
    {c : V} (cc : c∈G.center) (hgr : G.girth+1=2*G.radius.toNat)
    (leaves : ∀ v,G.dist c v=G.radius.toNat → ∃ a,G.Adj v a ∧ ∀ z,G.Adj v z → z=a) :
    Nonempty (pathGraph (2*G.radius.toNat) ↪g G) :=
  hgr ▸ leafCircle G argument hc cyc cc leaves

/-- Literal rational-division formulation of Conjecture 136. -/
theorem conjecture136_rational [Fintype V] (argument : Graph.LeafCircleArgument V) (hc : G.Connected) (cyc : ¬G.IsAcyclic) :
    ((G.girth : ℚ)+1)/(allRadialDegree G : ℚ) ≤ (pathOrder G : ℚ) := by
  have verified := conjecture136 G argument hc cyc
  have pos : 0<allRadialDegree G := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.mul_zero] at verified
    omega
  apply (div_le_iff₀ (show (0:ℚ)<allRadialDegree G by exact_mod_cast pos)).2
  exact_mod_cast verified

end Interface
end WOW136
