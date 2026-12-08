import WOW136.BreadthFirst
import WOW136.Unicyclic
namespace WOW136.Graph
variable {V : Type} {G : Graph V} {D : G.Metric} {c : V}
namespace BFS
variable (T : BFS D c)

theorem dist_up (x : V) (i : Nat) (hi : i≤D.d x c) : D.d x (T.up x i)=i := by
  induction i with
  | zero => exact D.refl x
  | succ i ih =>
    have bound := D.tri x (T.up x i) (T.up x (i+1))
    have step := (D.one ..).2 ((T.seg x).next i (by omega))
    have lower := D.tri x (T.up x (i+1)) c
    rw [T.level] at lower
    have := ih (by omega)
    omega

theorem dist_branch (x : V) : D.d (T.branch x) x = D.d x c - 1 := by
  rw [D.symm]; exact T.dist_up x _ (by omega)

def Support (D : G.Metric) (c : V) (s : Nat) (w : V) :=
  D.d w c=s ∧ ∃ l,D.d l c=s+1 ∧ G.LeafAt l w

theorem support_of_last {s : Nat} (leaves : ∀ y,D.d c y=s+1 → ∃ a,G.LeafAt y a)
    {l : V} (last : D.d l c=s+1) : Support D c s (T.parent l) := by
  have ne : l≠c := fun e => by rw [e,D.refl] at last; omega
  have step := T.desc _ ne
  obtain ⟨a,leaf⟩ := leaves l ((D.symm ..).trans last)
  have eq := leaf.2 _ (T.edge l ne)
  exact ⟨by omega,l,last,eq ▸ leaf⟩

/-- Claim 3(ii). Two vertices at level s in the other branch, both adjacent to
w, give a cycle through their common ancestor of length at most 2s. -/
theorem at_most_one {s : Nat} (hs : 2≤s) (hg : G.IsGirth (2*s+1))
    {w z y : V} (dw : D.d w c=s) (dz : D.d z c=s) (dy : D.d y c=s)
    (diff : T.branch w≠T.branch z) (same : T.branch z=T.branch y)
    (wz : G.adj w z) (wy : G.adj w y) : z=y := by
  apply Classical.byContradiction
  intro ne
  let n := s-1
  have sy : G.Segment (T.up y) (n+1) :=
    ⟨fun i j hi hj => (T.seg y).distinct i j (by dsimp [n] at *;omega) (by dsimp [n] at *;omega),
      fun i hi => (T.seg y).next i (by dsimp [n] at *;omega)⟩
  have pre := sy.pre (x:=w) (by
    intro i hi eq
    have hwy : T.branch w ≠ T.branch y := fun h => diff (h.trans same.symm)
    exact T.cross_disjoint hwy (i:=0) (j:=i) (by omega) (by dsimp [n] at *;omega) eq) wy
  have sz : G.Segment (T.up z) (n+1) :=
    ⟨fun i j hi hj => (T.seg z).distinct i j (by dsimp [n] at *;omega) (by dsimp [n] at *;omega),
      fun i hi => (T.seg z).next i (by dsimp [n] at *;omega)⟩
  have meet : T.up y n=T.up z n := by
    simpa only [branch,dy,dz,n] using same.symm
  have bound := cycle_from_routes hg (n:=n+1) (m:=n) pre sz wz meet
    (fun _ => Ne.symm ne) (by
      intro _ eq
      change T.up z 1=w at eq
      have lev := T.level z 1
      rw [eq] at lev; omega)
  dsimp [n] at bound; omega

/-- Every cycle includes a non-tree edge: its deepest vertex has two different
cycle neighbors, but at most one neighbor can be its parent. -/
theorem cycle_uses_extra {a b : V}
    (extra : ∀ {x y}, G.adj x y → ¬T.TreeEdge x y → SameEdge x y a b)
    {p : Nat→V} {n : Nat} (cy : G.Cycle p n) : Uses p n a b := by
  have sz := cy.size
  obtain ⟨i,hi,maximum⟩ := maxIndex (fun j => D.d (p j) c) (n-1)
  let left := if i=0 then n-1 else i-1
  let right := if i=n-1 then 0 else i+1
  have hl : left<n := by dsimp [left];split <;> omega
  have hr : right<n := by dsimp [right];split <;> omega
  have lt_i : i<n := by omega
  have lc : i=left+1 ∨ (left=n-1 ∧ i=0) := by dsimp [left];split <;> omega
  have rc : right=i+1 ∨ (i=n-1 ∧ right=0) := by dsimp [right];split <;> omega
  have le : G.adj (p left) (p i) := by
    rcases lc with eq|⟨l,r⟩
    · exact eq ▸ cy.next left (by omega)
    · rw [l,r]; exact cy.close
  have re : G.adj (p i) (p right) := by
    rcases rc with eq|⟨l,r⟩
    · exact eq ▸ cy.next i (by omega)
    · rw [l,r]; exact cy.close
  by_cases el : T.TreeEdge (p left) (p i)
  · by_cases er : T.TreeEdge (p i) (p right)
    · have ml := maximum left (by omega)
      have mr := maximum right (by omega)
      have parentL : T.parent (p i)=p left := by
        rcases el with ⟨ne,eq⟩ | ⟨_,eq⟩
        · have d := T.desc _ ne;rw [eq] at d;omega
        · exact eq
      have parentR : T.parent (p i)=p right := by
        rcases er with ⟨_,eq⟩ | ⟨ne,eq⟩
        · exact eq
        · have d := T.desc _ ne;rw [eq] at d;omega
      have bad := cy.distinct _ _ hl hr (parentL.symm.trans parentR)
      dsimp [left,right] at bad; split at bad <;> split at bad <;> omega
    · exact ⟨i,right,lt_i,hr,rc,extra re er⟩
  · exact ⟨left,i,hl,lt_i,lc,extra le el⟩

theorem noTriangle {g : Nat} (hg : G.IsGirth g) (h : 3<g) {a b v : V}
    (ab : G.adj a b) (bv : G.adj b v) (va : G.adj v a) : False := by
  let p : Nat→V | 0 => a | 1 => b | _ => v
  have nab : a≠b := fun e => G.loopless _ (e ▸ ab)
  have nbv : b≠v := fun e => G.loopless _ (e ▸ bv)
  have nva : v≠a := fun e => G.loopless _ (e ▸ va)
  have l := hg.least p 3 (by
    refine ⟨⟨?_,?_⟩,by decide,va⟩
    · intro i j hi hj eq
      have ca : i=0 ∨ i=1 ∨ i=2 := by omega
      have cb : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases ca with rfl|rfl|rfl <;> rcases cb with rfl|rfl|rfl <;>
        first | rfl | exact (nab eq).elim | exact (nbv eq).elim | exact (nva eq).elim |
        exact (nab eq.symm).elim | exact (nbv eq.symm).elim | exact (nva eq.symm).elim
    · intro i hi
      have ca : i=0 ∨ i=1 := by omega
      rcases ca with rfl|rfl
      · exact ab
      · exact bv)
  omega

/-- Claim 3, including existence of a support vertex in a second branch,
the two-element terminal layer, and the single cycle-closing edge. -/
theorem claim3 {s : Nat} (hs : 2≤s) (hg : G.IsGirth (2*s+1))
    (hc : Center D c (s+1)) (leaves : ∀ y,D.d c y=s+1 → ∃ a,G.LeafAt y a)
    (allEdges : ∀ w z,Support D c s w → D.d z c=s → T.branch w≠T.branch z → G.adj w z) :
    ∃ w v,Support D c s w ∧ Support D c s v ∧ T.branch w≠T.branch v ∧
      (∀ z,D.d z c=s → z=w ∨ z=v) ∧ G.OneCycleEdge := by
  obtain ⟨l,far⟩ := hc.minimal c
  have last : D.d l c=s+1 := (D.symm ..).trans (Nat.le_antisymm (hc.bound l) far)
  let w := T.parent l
  have sw : Support D c s w := T.support_of_last leaves last
  let x := T.branch w
  have xp : D.d x c=1 := T.branch_level (fun e => by have hd := sw.1;rw [e,D.refl] at hd;omega)
  obtain ⟨y,away⟩ := hc.minimal x
  have dy : D.d y c=s ∨ D.d y c=s+1 := by
    have t := D.tri x c y
    have b := hc.bound y
    rw [D.symm c y] at t b;omega
  have other : T.branch w ≠ T.branch y := by
    intro same
    have z := T.dist_branch y
    change x=T.branch y at same
    rw [←same] at z
    omega
  have hy : D.d y c=s+1 := by
    rcases dy with d|d
    · have e := allEdges w y sw d other
      have t := D.tri x w y
      have d1 := (D.one ..).2 e
      have bw : D.d x w=s-1 := by simpa [x,sw.1] using T.dist_branch w
      omega
    · exact d
  let v := T.parent y
  have sv : Support D c s v := T.support_of_last leaves hy
  have diff : T.branch w ≠ T.branch v := by
    have e : T.branch v=T.branch y := T.branch_parent (by omega)
    exact fun eq => other (eq.trans e)
  have wv := allEdges w v sw sv.1 diff
  have cover (z : V) (hz : D.d z c=s) : z=w ∨ z=v := by
    by_cases wz : T.branch w=T.branch z
    · exact Or.inl (T.at_most_one hs hg sv.1 hz sw.1 (fun e => diff (wz.trans e.symm)) wz.symm
        (allEdges v z sv hz (fun e => diff (wz.trans e.symm))) (G.symm wv))
    · by_cases vz : T.branch v=T.branch z
      · exact Or.inr (T.at_most_one hs hg sw.1 hz sv.1 wz vz.symm
          (allEdges w z sw hz wz) wv)
      · exact (noTriangle hg (by omega) wv (allEdges v z sv hz vz)
          (G.symm (allEdges w z sw hz wz))).elim
  refine ⟨w,v,sw,sv,diff,cover,w,v,wv,fun p n cycle => T.cycle_uses_extra ?_ cycle⟩
  intro a b e off
  obtain ⟨da,db,branches⟩ := T.claim1 hs hg hc leaves e off
  rcases cover a da with ha|ha <;> rcases cover b db with hb|hb
  · exact (branches (congrArg T.branch (ha.trans hb.symm))).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact (branches (congrArg T.branch (ha.trans hb.symm))).elim

end BFS
end WOW136.Graph
