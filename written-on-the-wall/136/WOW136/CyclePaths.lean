import WOW136.Paths
namespace WOW136.Graph
variable {V : Type} {G : Graph V}

def Near (G : Graph V) (u v : V) := u = v ∨ G.adj u v
def LeafAt (G : Graph V) (u a : V) := G.adj u a ∧ ∀ z, G.adj u z → z = a

def prepend (x : V) (p : Nat → V) : Nat → V
  | 0 => x
  | i+1 => p i

theorem Segment.pre {p : Nat → V} {n : Nat} (h : G.Segment p n) {x : V}
    (fresh : ∀ i, i<n → x ≠ p i) (edge : G.adj x (p 0)) :
    G.Segment (prepend x p) (n+1) := by
  constructor
  · intro i j hi hj eq
    cases i <;> cases j <;> simp [prepend] at eq ⊢
    · exact (fresh _ (by omega) eq).elim
    · exact (fresh _ (by omega) eq.symm).elim
    · exact h.distinct _ _ (by omega) (by omega) eq
  · intro i hi
    cases i with
    | zero => exact edge
    | succ i => exact h.next i (by omega)

theorem InducedPath.pre {p : Nat → V} {n : Nat} (h : G.InducedPath p n) {x : V}
    (fresh : ∀ i, i<n → x ≠ p i) (edge : G.adj x (p 0))
    (no : ∀ i, 0<i → i<n → ¬G.adj x (p i)) :
    G.InducedPath (prepend x p) (n+1) := by
  refine ⟨h.toSegment.pre fresh edge, ?_⟩
  intro i j hij hj
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero => exact no j (by omega) (by omega)
    | succ i => exact h.noChord i j (by omega) (by omega)

def rev (p : Nat → V) (n i : Nat) := p (n-1-i)

theorem InducedPath.rev {p : Nat → V} {n : Nat} (h : G.InducedPath p n) :
    G.InducedPath (WOW136.Graph.rev p n) n := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j hi hj eq
    have := h.distinct (n-1-i) (n-1-j) (by omega) (by omega) eq
    omega
  · intro i hi
    have e := h.next (n-1-(i+1)) (by omega)
    simpa [Graph.rev, show n-1-(i+1)+1 = n-1-i by omega] using G.symm e
  · intro i j hij hj e
    exact h.noChord (n-1-j) (n-1-i) (by omega) (by omega) (G.symm e)

/-- An infinite periodic indexing lets us start at any vertex of a cycle. -/
structure Ring (G : Graph V) (g : Nat) where
  p : Nat → V
  size : 3 ≤ g
  eqmod : ∀ i j, p i = p j ↔ i % g = j % g
  step : ∀ i, G.adj (p i) (p (i+1))

theorem mod_succ_cases {i g : Nat} (hg : 0<g) :
    ((i+1)%g = i%g+1 ∧ i%g+1<g) ∨ ((i+1)%g = 0 ∧ i%g+1=g) := by
  have h := Nat.mod_lt i hg
  have e : (i+1)%g = (i%g+1)%g := (Nat.mod_add_mod i g 1).symm
  by_cases z : i%g+1<g
  · exact Or.inl ⟨e.trans (Nat.mod_eq_of_lt z),z⟩
  · have z' : i%g+1=g := by omega
    exact Or.inr ⟨by simp [e,z'], z'⟩

def Cycle.ring {p : Nat → V} {g : Nat} (h : G.Cycle p g) : G.Ring g where
  p i := p (i%g)
  size := h.size
  eqmod i j := ⟨fun eq => h.distinct _ _ (Nat.mod_lt _ (by have := h.size; omega))
      (Nat.mod_lt _ (by have := h.size; omega)) eq, congrArg p⟩
  step i := by
    cases mod_succ_cases (i:=i) (g:=g) (by have := h.size; omega) with
    | inl s => simpa [s.1] using h.next (i%g) s.2
    | inr s =>
      rw [s.1, show i%g = g-1 by omega]
      exact h.close

theorem Ring.period {g : Nat} (C : G.Ring g) (i : Nat) : C.p (i+g) = C.p i :=
  (C.eqmod _ _).2 (Nat.add_mod_right ..)

theorem Ring.at_residue {g : Nat} (C : G.Ring g) (i : Nat) : C.p (i%g) = C.p i :=
  (C.eqmod _ _).2 (Nat.mod_mod ..)

theorem Ring.window_inj {g : Nat} (C : G.Ring g) {a i j : Nat}
    (hi : i<g) (hj : j<g) (h : C.p (a+i) = C.p (a+j)) : i=j := by
  have e := (C.eqmod _ _).1 h
  have add (t : Nat) : ((a+t)%g + (g-a%g))%g = t%g := by
    have ha := Nat.mod_lt a (show 0<g by omega)
    rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.mod_add_mod a g, ← Nat.add_assoc]
    rw [show a%g + t + (g-a%g) = t+g by omega,Nat.add_mod_right]
  have s := congrArg (fun k => (k + (g-a%g))%g) e
  simpa [add, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using s

theorem Ring.segment {g n : Nat} (C : G.Ring g) (a : Nat) (hn : n≤g) :
    G.Segment (fun k => C.p (a+k)) n where
  distinct _ _ hi hj h := C.window_inj (by omega) (by omega) h
  next i _ := C.step (a+i)

theorem Ring.path {g : Nat} (C : G.Ring g) (hg : G.IsGirth g) (a : Nat) :
    G.InducedPath (fun k => C.p (a+k)) (g-1) := by
  refine ⟨C.segment a (by omega), ?_⟩
  intro i j hij hj h
  have := chord_bound G hg (C.segment a (Nat.le_refl g)) hij (by omega) h
  omega

def Ring.On {g : Nat} (C : G.Ring g) (x : V) := ∃ i, C.p i = x

/-- Clockwise distance from a to b. -/
def offset (g a b : Nat) := if a%g ≤ b%g then b%g-a%g else g-a%g+b%g

theorem Ring.offset_spec {g : Nat} (C : G.Ring g) (a b : Nat) :
    offset g a b < g ∧ C.p (a+offset g a b) = C.p b := by
  have h := C.size
  have ha := Nat.mod_lt a (by omega : 0<g)
  have hb := Nat.mod_lt b (by omega : 0<g)
  unfold offset
  split <;> rename_i hc
  · refine ⟨by omega,(C.eqmod _ _).2 ?_⟩
    rw [← Nat.mod_add_mod a g, show a%g + (b%g-a%g) = b%g by omega, Nat.mod_mod]
  · refine ⟨by omega,(C.eqmod _ _).2 ?_⟩
    rw [← Nat.mod_add_mod a g, show a%g + (g-a%g+b%g) = b%g+g by omega,Nat.add_mod_right, Nat.mod_mod]

theorem offset_sum {g a b : Nat} (h : a%g ≠ b%g) (pos : 0<g) :
    offset g a b + offset g b a = g := by
  have := Nat.mod_lt a pos
  have := Nat.mod_lt b pos
  unfold offset
  split <;> split <;> omega

theorem Ring.attachment_arc {g a k : Nat} (C : G.Ring g) (hg : G.IsGirth g) {x : V}
    (hx : ¬ C.On x) (h0 : G.adj x (C.p a)) (hk : G.adj x (C.p (a+k)))
    (hk0 : 0<k) (hk1 : k<g) : g ≤ k+2 := by
  let p := fun i => C.p (a+i)
  have seg := C.segment a (show k+1≤g by omega)
  have pre := seg.pre (x:=x) (fun i _ e => hx ⟨_,e.symm⟩) (by simpa using h0)
  apply hg.least (prepend x p) (k+2)
  refine ⟨pre, by omega, ?_⟩
  exact G.symm hk

theorem Ring.unique_attachment {g : Nat} (C : G.Ring g) (hg : G.IsGirth g) (h5 : 5≤g)
    {x : V} {a b : Nat} (hx : ¬C.On x) (ha : G.adj x (C.p a)) (hb : G.adj x (C.p b)) :
    C.p a = C.p b := by
  apply Classical.byContradiction
  intro ne
  have nm : a%g ≠ b%g := fun e => ne ((C.eqmod ..).2 e)
  have ab := C.offset_spec a b
  have ba := C.offset_spec b a
  have p : 0<offset g a b := by
    apply Nat.pos_of_ne_zero
    intro z
    exact ne (by simpa [z] using ab.2)
  have q : 0<offset g b a := by
    apply Nat.pos_of_ne_zero
    intro z
    exact ne (by simpa [z] using ba.2.symm)
  have h1 := C.attachment_arc hg hx ha (ab.2 ▸ hb) p ab.1
  have h2 := C.attachment_arc hg hx hb (ba.2 ▸ ha) q ba.1
  have := offset_sum nm (by omega)
  omega

end WOW136.Graph
