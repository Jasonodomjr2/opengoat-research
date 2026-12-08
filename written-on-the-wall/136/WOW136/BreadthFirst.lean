import WOW136.BFSTree
import WOW136.LowerGirth
namespace WOW136.Graph
variable {V : Type} {G : Graph V}
namespace BFS
variable {D : G.Metric} {c : V} (T : BFS D c)

/-- Claim 1, including the distinct-branches condition. -/
theorem claim1 {s : Nat} (hs : 2≤s) (hg : G.IsGirth (2*s+1))
    (hc : Center D c (s+1)) (leaves : ∀ y,D.d c y=s+1 → ∃ a,G.LeafAt y a)
    {x y : V} (e : G.adj x y) (off : ¬T.TreeEdge x y) :
    D.d x c=s ∧ D.d y c=s ∧ T.branch x≠T.branch y := by
  have below {a b : V} (ed : G.adj a b) (notParent : a≠c → T.parent a≠b) : D.d a c≤s := by
    have h := hc.bound a
    rw [D.symm] at h
    by_cases max : D.d a c=s+1
    · obtain ⟨z,l⟩ := leaves a ((D.symm ..).trans max)
      have ne : a≠c := fun eq => by rw [eq,D.refl] at max; omega
      exact (notParent ne ((l.2 _ (T.edge a ne)).trans (l.2 _ ed).symm)).elim
    · omega
  have hx := below e (fun ne eq => off (Or.inl ⟨ne,eq⟩))
  have hy := below (G.symm e) (fun ne eq => off (Or.inr ⟨ne,eq⟩))
  have z := T.offTree_cycle hg e off (Nat.le_refl _) (Nat.le_refl _)
    ((T.endRoot x).trans (T.endRoot y).symm)
  refine ⟨by omega,by omega,?_⟩
  intro same
  have := T.offTree_cycle hg e off (Nat.sub_le (D.d x c) 1) (Nat.sub_le (D.d y c) 1) same
  omega

/-- Any neighbor one level closer to c must be the chosen parent; hence a
different choice of breadth-first predecessors gives exactly the same tree. -/
theorem parent_unique {s : Nat} (hs : 2≤s) (hg : G.IsGirth (2*s+1))
    (hc : Center D c (s+1)) (leaves : ∀ y,D.d c y=s+1 → ∃ a,G.LeafAt y a)
    {x y : V} (edge : G.adj x y) (down : D.d y c+1=D.d x c) : T.parent x=y := by
  by_cases tr : T.TreeEdge x y
  · rcases tr with ⟨_,eq⟩ | ⟨ny,eq⟩
    · exact eq
    · have h := T.desc y ny; rw [eq] at h; omega
  · obtain ⟨a,b,_⟩ := T.claim1 hs hg hc leaves edge tr
    omega

theorem tree_level {x y : V} (e : T.TreeEdge x y) :
    D.d x c+1=D.d y c ∨ D.d y c+1=D.d x c := by
  rcases e with ⟨n,h⟩|⟨n,h⟩
  · exact Or.inr (h ▸ T.desc _ n)
  · exact Or.inl (h ▸ T.desc _ n)

theorem tree_branch {x y : V} (e : T.TreeEdge x y) (xp : 0<D.d x c) (yp : 0<D.d y c) :
    T.branch x=T.branch y := by
  rcases e with ⟨n,h⟩|⟨n,h⟩
  · have z := T.desc _ n; rw [h] at z
    exact (h ▸ T.branch_parent (x:=x) (by omega)).symm
  · have z := T.desc _ n; rw [h] at z
    exact h ▸ T.branch_parent (x:=y) (by omega)

/-- The tree path from a leaf to c and then up another branch (Claim 2). -/
theorem claim2 {s : Nat} (hs : 2≤s) (hg : G.IsGirth (2*s+1))
    (hc : Center D c (s+1)) (leaves : ∀ y,D.d c y=s+1 → ∃ a,G.LeafAt y a)
    {w z l : V} (dw : D.d w c=s) (dz : D.d z c=s) (leaf : G.LeafAt l w)
    (branches : T.branch w ≠ T.branch z) (nonedge : ¬G.adj w z) : G.HasPath (2*s+2) := by
  let f (i : Nat) := if i≤s then T.up w i else T.up z (2*s-i)
  have rootW : T.up w s=c := dw ▸ T.endRoot w
  have rootZ : T.up z s=c := dz ▸ T.endRoot z
  have cross {i j : Nat} (hi : i≤s) (hj : j<s) : T.up w i ≠ T.up z j := by
    by_cases lt : i<s
    · exact T.cross_disjoint branches (by omega) (by omega)
    · have ei : i=s := by omega
      intro e
      have h := T.level z j
      rw [←e,ei,rootW,D.refl] at h; omega
  have simple : G.Segment f (2*s+1) := by
    constructor
    · intro i j hi hj e
      dsimp [f] at e
      split at e <;> split at e
      · exact (T.seg w).distinct i j (by omega) (by omega) e
      · exact (cross (by omega) (by omega) e).elim
      · exact (cross (by omega) (by omega) e.symm).elim
      · have := (T.seg z).distinct (2*s-i) (2*s-j) (by omega) (by omega) e
        omega
    · intro i hi
      by_cases h : i<s
      · simpa [f,show i≤s by omega,show i+1≤s by omega] using (T.seg w).next i (by omega)
      · have next := G.symm ((T.seg z).next (2*s-(i+1)) (by omega))
        rw [show 2*s-(i+1)+1=2*s-i by omega] at next
        by_cases e : i=s
        · subst i
          simpa [f,show ¬s+1≤s by omega,show 2*s-s=s by omega,rootW,rootZ] using next
        · simpa [f,show ¬i≤s by omega,show ¬i+1≤s by omega] using next
  have lv (i : Nat) (hi : i≤2*s) : D.d (f i) c = if i≤s then s-i else i-s := by
    dsimp [f]; split <;> simp only [T.level,dw,dz] <;> omega
  have ends (i : Nat) (hi : i≤2*s) (hd : D.d (f i) c=s) : i=0 ∨ i=2*s := by
    rw [lv i hi] at hd; split at hd <;> omega
  have fw : f 0=w := by simp [f,up]
  have fz : f (2*s)=z := by simp [f,show ¬2*s≤s by omega,up]
  have path : G.InducedPath f (2*s+1) := by
    refine ⟨simple,?_⟩
    intro i j hij hj e
    by_cases tr : T.TreeEdge (f i) (f j)
    · have levels := T.tree_level tr
      rw [lv i (by omega),lv j (by omega)] at levels
      by_cases li : i<s
      · by_cases rj : s<j
        · have a : D.d (f i) c>0 := by rw [lv i (by omega),if_pos (by omega)]; omega
          have b : D.d (f j) c>0 := by rw [lv j (by omega),if_neg (by omega)]; omega
          have same := T.tree_branch tr a b
          simp only [f,if_pos (show i≤s by omega),if_neg (show ¬j≤s by omega)] at same
          rw [T.up_branch (by omega),T.up_branch (by omega)] at same
          exact branches same
        · simp only [if_pos (show i≤s by omega),if_pos (show j≤s by omega)] at levels; omega
      · by_cases mid : i=s
        · subst i; simp only [if_pos (Nat.le_refl _),if_neg (show ¬j≤s by omega)] at levels; omega
        · simp only [if_neg (show ¬i≤s by omega),if_neg (show ¬j≤s by omega)] at levels; omega
    · obtain ⟨di,dj,_⟩ := T.claim1 hs hg hc leaves e tr
      have ei := ends i (by omega) di
      have ej := ends j (by omega) dj
      have hi0 : i=0 := by omega
      have hjz : j=2*s := by omega
      rw [hi0,hjz,fw,fz] at e
      exact nonedge e
  have extended := path.pre (x:=l) (by
    intro i hi eq
    by_cases z0 : i=0
    · subst i; rw [fw] at eq; exact G.loopless _ (eq ▸ leaf.1)
    · by_cases z1 : i=1
      · subst i
        have e := simple.next 1 (by omega)
        rw [←eq] at e
        have bad := simple.distinct 2 0 (by omega) (by omega) ((leaf.2 _ e).trans fw.symm)
        omega
      · have e := G.symm (simple.next (i-1) (by omega))
        rw [show i-1+1=i by omega,←eq] at e
        have bad := simple.distinct (i-1) 0 (by omega) (by omega) ((leaf.2 _ e).trans fw.symm)
        omega) (fw ▸ leaf.1) (by
    intro i hi hin e
    have bad := simple.distinct i 0 hin (by omega) ((leaf.2 _ e).trans fw.symm)
    omega)
  exact ⟨_,extended⟩

end BFS
end WOW136.Graph
