import WOW136.LowerGirth
namespace WOW136.Graph
variable {V : Type} {G : Graph V}

/-- An undirected edge, in either orientation. -/
def SameEdge (u v a b : V) := (u=a ∧ v=b) ∨ (u=b ∧ v=a)
def Uses (p : Nat → V) (n : Nat) (a b : V) :=
  ∃ i j, i<n ∧ j<n ∧ (j=i+1 ∨ (i=n-1 ∧ j=0)) ∧ SameEdge (p i) (p j) a b

/-- In a connected graph containing a cycle, this is the single-cycle condition:
one can delete a cycle edge and leave the graph acyclic. The edge is on a cycle,
so its deletion preserves connectivity. -/
def OneCycleEdge (G : Graph V) :=
  ∃ a b, G.adj a b ∧ ∀ p n, G.Cycle p n → Uses p n a b

theorem Uses.both {p : Nat→V} {n : Nat} {a b : V} (h : Uses p n a b) :
    (∃ i,i<n ∧ p i=a) ∧ (∃ j,j<n ∧ p j=b) := by
  obtain ⟨i,j,hi,hj,_,h⟩ := h
  rcases h with ⟨e,f⟩ | ⟨e,f⟩
  · exact ⟨⟨i,hi,e⟩,⟨j,hj,f⟩⟩
  · exact ⟨⟨j,hj,f⟩,⟨i,hi,e⟩⟩

theorem Ring.closed {g : Nat} (C : G.Ring g) : G.Cycle C.p g := by
  have pos := C.size
  refine ⟨(by simpa using C.segment 0 (Nat.le_refl g)), C.size,?_⟩
  have e := C.step (g-1)
  rw [show g-1+1=0+g by omega,C.period] at e
  exact e

/-- The attachment endpoints two steps apart cannot be adjacent in the
unicyclic case. The short arc contains its middle vertex; the complementary
arc omits that vertex, so the two resulting cycles cannot both use the
designated edge of the original cycle. -/
theorem Ring.ends_nonadjacent {g a : Nat} (C : G.Ring g) (hg : G.IsGirth g) (h5 : 5≤g)
    (single : G.OneCycleEdge) {x y : V} (ox : ¬C.On x) (oy : ¬C.On y)
    (ax : G.adj x (C.p a)) (ay : G.adj y (C.p (a+2))) : ¬G.adj x y := by
  intro edge
  obtain ⟨u,v,_,cut⟩ := single
  obtain ⟨⟨_,_,hu⟩,⟨_,_,hv⟩⟩ := (cut _ _ C.closed).both
  have ou : C.On u := ⟨_,hu⟩
  have ov : C.On v := ⟨_,hv⟩
  let p := fun j => C.p (a+j)
  let short := Graph.cap x p 3 y
  have sseg := (C.segment a (n:=3) (by omega)).cap (by decide)
    (C.distinct_attachments hg h5 ox ax ay) (fun _ _ e => ox ⟨_,e.symm⟩)
    (fun _ _ e => oy ⟨_,e.symm⟩) (by simpa using ax) ay
  have sc : G.Cycle short 5 := ⟨sseg,by decide,G.symm edge⟩
  obtain ⟨i,j,hi,hj,consecutive,se⟩ := cut short 5 sc
  have inner (k : Nat) (hk : k<5) (on : C.On (short k)) : 1≤k ∧ k≤3 := by
    have k0 : k≠0 := by intro e; subst k; exact ox on
    have k4 : k≠4 := by intro e; subst k; exact oy on
    omega
  have both : C.On (short i) ∧ C.On (short j) := by
    rcases se with ⟨e,f⟩ | ⟨e,f⟩
    · exact ⟨e ▸ ou,f ▸ ov⟩
    · exact ⟨e ▸ ov,f ▸ ou⟩
  have si := inner i hi both.1
  have sj := inner j hj both.2
  have mid : short 2 = C.p (a+1) := rfl
  have touches : u=C.p (a+1) ∨ v=C.p (a+1) := by
    have hit : i=2 ∨ j=2 := by rcases consecutive with _|⟨_,_⟩ <;> omega
    rcases hit with rfl|rfl <;> rcases se with ⟨e,f⟩|⟨e,f⟩ <;> first
      | exact Or.inl (e.symm.trans mid) | exact Or.inr (e.symm.trans mid)
      | exact Or.inl (f.symm.trans mid) | exact Or.inr (f.symm.trans mid)
  let q := fun j => C.p (a+2+j)
  let long := Graph.cap y q (g-1) x
  have last : q (g-1-1)=C.p a := by
    dsimp [q]; rw [show a+2+(g-1-1)=a+g by omega,C.period]
  have lseg := (C.segment (a+2) (n:=g-1) (by omega)).cap (by omega)
    (Ne.symm (C.distinct_attachments hg h5 ox ax ay))
    (fun _ _ e => oy ⟨_,e.symm⟩) (fun _ _ e => ox ⟨_,e.symm⟩) (by simpa using ay) (by change G.adj x (q _); rw [last]; exact ax)
  have lc : G.Cycle long (g-1+2) := by
    refine ⟨lseg,by omega,?_⟩
    simpa [long,cap,show g-1+2-1=g-1+1 by omega,show g-1+1≠0 by omega] using edge
  have missing (k : Nat) (hk : k<g-1+2) : long k ≠ C.p (a+1) := by
    dsimp [long,cap]
    split
    · exact fun e => oy ⟨_,e.symm⟩
    · split
      · exact fun e => ox ⟨_,e.symm⟩
      · intro e
        have eq : C.p (a+1+k)=C.p (a+1+0) := by
          simpa [q,show a+2+(k-1)=a+1+k by omega] using e
        have := C.window_inj (a:=a+1) (by omega) (by omega) eq
        omega
  obtain ⟨⟨i,hi,ei⟩,⟨j,hj,ej⟩⟩ := (cut _ _ lc).both
  rcases touches with l|l
  · exact missing i hi (ei.trans l)
  · exact missing j hj (ej.trans l)

/-- Lemma 6 of DeLaViña's paper, with no restriction on the attached trees. -/
theorem lemma6 {s r : Nat} (hs : 2≤s) (hg : G.IsGirth (2*s+1)) (single : G.OneCycleEdge)
    (D : G.Metric) {c : V} (hc : Center D c r) (hr : s+1≤r) :
    G.HasPath (2*s+2) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨p,hp⟩ := hg.attained
  let C := hp.ring
  have dom := C.dominates_of_no_path hg (by omega) D no
  have cover := C.cover D hc dom (by omega)
  obtain ⟨i,⟨x,ox,ax⟩,⟨y,oy,ay⟩⟩ := two_apart _ cover
  exact no (C.long_path hg (by omega) ox oy ax ay (C.ends_nonadjacent hg (by omega) single ox oy ax ay))

end WOW136.Graph
