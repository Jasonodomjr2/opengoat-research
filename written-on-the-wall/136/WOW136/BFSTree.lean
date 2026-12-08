import WOW136.RootDistances
namespace WOW136.Graph
variable {V : Type} {G : Graph V}

/-- The predecessor map of a breadth-first tree rooted at c. Following a parent
reduces the ordinary graph distance to the root by exactly one. -/
structure BFS (D : G.Metric) (c : V) where
  parent : V → V
  root : parent c=c
  edge : ∀ x,x≠c → G.adj x (parent x)
  desc : ∀ x,x≠c → D.d (parent x) c+1=D.d x c

noncomputable def pickBFS (D : G.Metric) (c : V) : BFS D c := by
  classical
  let parent (x : V) := if e : x=c then c else Classical.choose (D.down x c e)
  exact ⟨parent,by simp [parent],fun x e => by
    simpa [parent,e] using (Classical.choose_spec (D.down x c e)).1,fun x e => by
    simpa [parent,e] using (Classical.choose_spec (D.down x c e)).2⟩

namespace BFS
variable {D : G.Metric} {c : V} (T : BFS D c)

def up (T : BFS D c) (x : V) : Nat → V
  | 0 => x
  | i+1 => T.parent (T.up x i)

theorem up_add (x : V) (a b : Nat) : T.up x (a+b)=T.up (T.up x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg T.parent ih

theorem level (x : V) (i : Nat) : D.d (T.up x i) c=D.d x c-i := by
  induction i with
  | zero => simp [up]
  | succ i ih =>
    by_cases e : T.up x i=c
    · simp [up,e,T.root,D.refl] at *
      omega
    · have z := T.desc _ e
      change D.d (T.parent (T.up x i)) c=_
      omega

theorem endRoot (x : V) : T.up x (D.d x c)=c :=
  (D.zero ..).1 (by simp [T.level])

theorem seg (x : V) : G.Segment (T.up x) (D.d x c+1) where
  distinct i j hi hj h := by
    have eq := congrArg (fun v => D.d v c) h
    simp only [T.level] at eq; omega
  next i hi := T.edge (T.up x i) (fun e => by
    have z := T.level x i
    rw [e,D.refl] at z; omega)

def TreeEdge (x y : V) := (x≠c ∧ T.parent x=y) ∨ (y≠c ∧ T.parent y=x)

def branch (x : V) := T.up x (D.d x c-1)

theorem branch_level {x : V} (h : x≠c) : D.d (T.branch x) c=1 := by
  have l : D.d x c ≠ 0 := fun e => h ((D.zero x c).1 e)
  simp only [branch,T.level]; omega

theorem up_branch {x : V} {i : Nat} (h : i<D.d x c) : T.branch (T.up x i)=T.branch x := by
  unfold branch
  rw [T.level,←T.up_add,show i+(D.d x c-i-1)=D.d x c-1 by omega]

theorem branch_parent {x : V} (h : 1<D.d x c) : T.branch (T.parent x)=T.branch x :=
  T.up_branch (i:=1) h

theorem cross_disjoint {x y : V} (different : T.branch x≠T.branch y)
    {i j : Nat} (hi : i<D.d x c) (hj : j<D.d y c) : T.up x i ≠ T.up y j :=
  fun e => different ((T.up_branch hi).symm.trans ((congrArg T.branch e).trans (T.up_branch hj)))

theorem offTree_cycle {g : Nat} (hg : G.IsGirth g) {x y : V} (e : G.adj x y)
    (off : ¬T.TreeEdge x y) {i j : Nat} (hi : i≤D.d x c) (hj : j≤D.d y c)
    (meet : T.up x i=T.up y j) : g≤i+j+1 := by
  apply cycle_from_routes hg (p:=T.up x) (q:=T.up y) (n:=i) (m:=j)
    ⟨fun a b ha hb => (T.seg x).distinct a b (by omega) (by omega),
     fun a ha => (T.seg x).next a (by omega)⟩
    ⟨fun a b ha hb => (T.seg y).distinct a b (by omega) (by omega),
     fun a ha => (T.seg y).next a (by omega)⟩ e meet
  · intro pos eq
    exact off (Or.inl ⟨fun same => by rw [same,D.refl] at hi; omega,eq⟩)
  · intro pos eq
    exact off (Or.inr ⟨fun same => by rw [same,D.refl] at hj; omega,eq⟩)

/-- The highest vertex of a cycle cannot have both cycle neighbors as parents. -/
theorem exists_offTree_cycle_edge {p : Nat → V} {n : Nat} (cy : G.Cycle p n) :
    ∃ i j, i < n ∧ j < n ∧ (j = i+1 ∨ (i = n-1 ∧ j = 0)) ∧
      G.adj (p i) (p j) ∧ ¬T.TreeEdge (p i) (p j) := by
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
    · exact ⟨i,right,lt_i,hr,rc,re,er⟩
  · exact ⟨left,i,hl,lt_i,lc,le,el⟩

end BFS
end WOW136.Graph
