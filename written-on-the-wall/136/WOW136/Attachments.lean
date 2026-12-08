import WOW136.RootDistances
namespace WOW136.Graph
variable {V : Type} {G : Graph V}

def cap (x : V) (p : Nat → V) (n : Nat) (y : V) (i : Nat) :=
  if i=0 then x else if i=n+1 then y else p (i-1)

theorem Segment.cap {p : Nat→V} {n : Nat} (h : G.Segment p n) (pos : 0<n) {x y : V}
    (ne : x≠y) (fx : ∀ i,i<n → x≠p i) (fy : ∀ i,i<n → y≠p i)
    (ex : G.adj x (p 0)) (ey : G.adj y (p (n-1))) :
    G.Segment (Graph.cap x p n y) (n+2) := by
  constructor
  · intro i j hi hj e
    simp only [Graph.cap] at e
    split at e <;> split at e
    all_goals try split at e
    all_goals try split at e
    all_goals first | omega | exact (ne e).elim | exact (ne e.symm).elim |
      exact (fx _ (by omega) e).elim | exact (fx _ (by omega) e.symm).elim |
      exact (fy _ (by omega) e).elim | exact (fy _ (by omega) e.symm).elim |
      (have := h.distinct (i-1) (j-1) (by omega) (by omega) e; omega)
  · intro i hi
    by_cases z : i=0
    · subst i; simpa [Graph.cap,show n≠0 by omega] using ex
    · by_cases last : i=n
      · subst i; simpa [Graph.cap,z] using G.symm ey
      · have e := h.next (i-1) (by omega)
        simpa [Graph.cap,z,last,show i≠n+1 by omega,show i+1≠n+1 by omega,
          show i-1+1=i by omega] using e

theorem InducedPath.cap {p : Nat→V} {n : Nat} (h : G.InducedPath p n) (pos : 0<n) {x y : V}
    (ne : x≠y) (fx : ∀ i,i<n → x≠p i) (fy : ∀ i,i<n → y≠p i)
    (ex : G.adj x (p 0)) (ey : G.adj y (p (n-1)))
    (onlyX : ∀ i,i<n → G.adj x (p i) → i=0)
    (onlyY : ∀ i,i<n → G.adj y (p i) → i=n-1)
    (ends : ¬G.adj x y) : G.InducedPath (Graph.cap x p n y) (n+2) := by
  refine ⟨h.toSegment.cap pos ne fx fy ex ey,?_⟩
  intro i j hij hj he
  by_cases left : i=0
  · subst i
    by_cases last : j=n+1
    · exact ends (by simpa [Graph.cap,last] using he)
    · have e : G.adj x (p (j-1)) := by simpa [Graph.cap,last,show j≠0 by omega] using he
      have := onlyX (j-1) (by omega) e; omega
  · by_cases last : j=n+1
    · have e : G.adj (p (i-1)) y := by simpa [Graph.cap,last,left,show i≠n+1 by omega] using he
      have := onlyY (i-1) (by omega) (G.symm e); omega
    · apply h.noChord (i-1) (j-1) (by omega) (by omega)
      simpa [Graph.cap,left,last,show i≠n+1 by omega,show j≠0 by omega] using he

def Ring.Dominated {g : Nat} (C : G.Ring g) (x : V) := ∃ i,G.Near x (C.p i)
def Ring.Attached {g : Nat} (C : G.Ring g) (i : Nat) := ∃ x, ¬C.On x ∧ G.adj x (C.p i)

theorem Ring.dominates_of_no_path {g : Nat} (C : G.Ring g) (hg : G.IsGirth g) (h5 : 5≤g)
    (D : G.Metric) (no : ¬G.HasPath (g+1)) (v : V) : C.Dominated v := by
  apply D.connectedInduction C.Dominated (C.p 0) ⟨0,Or.inl rfl⟩ _ v
  intro x y hx edge
  obtain ⟨i,hi⟩ := hx
  rcases hi with eq | adj
  · exact ⟨i,Or.inr (eq ▸ G.symm edge)⟩
  · by_cases on : C.On x
    · obtain ⟨j,ej⟩ := on; exact ⟨j,Or.inr (ej ▸ G.symm edge)⟩
    · apply Classical.byContradiction
      intro ny
      have front := (C.path hg i).pre (x:=x) (fun j _ e => on ⟨_,e.symm⟩) (by simpa using adj)
        (fun j hj hjn e => by
          have h := C.unique_attachment hg h5 on adj e
          have := C.window_inj (a:=i) (i:=0) (j:=j) (by omega) (by omega) (by simpa using h)
          omega)
      have both := front.pre (x:=y) (by
        intro j hj eq
        cases j with
        | zero => change y=x at eq; exact G.loopless x (eq ▸ edge)
        | succ j => exact ny ⟨_,Or.inl eq⟩) (G.symm edge) (by
        intro j pos hj e
        cases j with
        | zero => omega
        | succ j => exact ny ⟨_,Or.inr e⟩)
      apply no
      rw [← show (g-1+1+1)=g+1 by omega]
      exact ⟨_,both⟩

theorem Ring.distinct_attachments {g a : Nat} (C : G.Ring g) (hg : G.IsGirth g) (h5 : 5≤g)
    {x y : V} (ox : ¬C.On x) (ax : G.adj x (C.p a)) (ay : G.adj y (C.p (a+2))) :
    x ≠ y := by
  intro eq; subst y
  have he := C.unique_attachment hg h5 ox ax ay
  have := C.window_inj (a:=a) (i:=0) (j:=2) (by omega) (by omega) (by simpa using he)
  omega

theorem Ring.attachment_edge {g a : Nat} (C : G.Ring g) (hg : G.IsGirth g) (h5 : 5≤g)
    {x y : V} (ox : ¬C.On x) (oy : ¬C.On y)
    (ax : G.adj x (C.p a)) (ay : G.adj y (C.p (a+2))) (edge : G.adj x y) : g≤5 := by
  let p := fun i => C.p (a+i)
  have h := (C.segment a (n:=3) (by omega)).cap (by decide)
    (C.distinct_attachments hg h5 ox ax ay) (fun _ _ e => ox ⟨_,e.symm⟩)
    (fun _ _ e => oy ⟨_,e.symm⟩) (by simpa using ax) ay
  exact hg.least (Graph.cap x p 3 y) 5 ⟨h,by decide,G.symm edge⟩

theorem Ring.long_path {g a : Nat} (C : G.Ring g) (hg : G.IsGirth g) (h5 : 5≤g)
    {x y : V} (ox : ¬C.On x) (oy : ¬C.On y) (ax : G.adj x (C.p a))
    (ay : G.adj y (C.p (a+2))) (ends : ¬G.adj x y) : G.HasPath (g+1) := by
  let p := fun i => C.p (a+2+i)
  have last : C.p (a+2+(g-1-1))=C.p a := by
    rw [show a+2+(g-1-1)=a+g by omega, C.period]
  have q := (C.path hg (a+2)).cap (by omega)
    (Ne.symm (C.distinct_attachments hg h5 ox ax ay))
    (fun _ _ e => oy ⟨_,e.symm⟩) (fun _ _ e => ox ⟨_,e.symm⟩)
    (by simpa using ay) (last ▸ ax) (by
      intro j hj e
      have eq := C.unique_attachment hg h5 oy e ay
      exact C.window_inj (a:=a+2) (by omega) (by omega) (by simpa using eq)) (by
      intro j hj e
      have eq := C.unique_attachment hg h5 ox e ax
      exact C.window_inj (a:=a+2) (by omega) (by omega) (eq.trans last.symm))
    (fun e => ends (G.symm e))
  exact (show g-1+2=g+1 by omega) ▸ ⟨_,q⟩

end WOW136.Graph
