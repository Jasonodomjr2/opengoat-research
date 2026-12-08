import WOW136.CyclePaths
namespace WOW136.Graph
variable {V : Type} {G : Graph V}

/-- Unit graph metric, with shortest walks witnessed by strictly descending
distance to their destination. The fields characterize the ordinary distance. -/
structure Metric (G : Graph V) where
  d : V → V → Nat
  zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  one : ∀ x y, d x y = 1 ↔ G.adj x y
  down : ∀ x y, x ≠ y → ∃ w, G.adj x w ∧ d w y + 1 = d x y

theorem Metric.refl (D : G.Metric) (x : V) : D.d x x = 0 := (D.zero ..).2 rfl

/-- A center at radius r and a witness for the lower bound on every eccentricity. -/
structure Center (D : G.Metric) (c : V) (r : Nat) : Prop where
  bound : ∀ x, D.d c x ≤ r
  minimal : ∀ u, ∃ x, r ≤ D.d u x

theorem Metric.route (D : G.Metric) (v c : V) :
    ∃ p, p 0 = v ∧ p (D.d v c) = c ∧ G.Segment p (D.d v c+1) ∧
      ∀ i, i≤D.d v c → D.d (p i) c+i=D.d v c := by
  generalize h : D.d v c = n
  induction n generalizing v with
  | zero =>
    have e := (D.zero ..).1 h
    subst v
    refine ⟨fun _ => c, rfl, rfl, ⟨fun i j hi hj _ => by omega,fun i hi => by omega⟩,?_⟩
    intro i hi
    simp [D.refl,show i=0 by omega]
  | succ n ih =>
    obtain ⟨w,hw,hd⟩ := D.down v c (fun e => by rw [e,D.refl] at h; omega)
    have hn : D.d w c = n := by omega
    obtain ⟨p,hp0,hpn,hp,dec⟩ := ih w hn
    refine ⟨prepend v p,rfl,hpn,hp.pre ?_ (hp0 ▸ hw),?_⟩
    · intro i hi eq
      have := dec i (by omega)
      rw [←eq,h] at this
      omega
    · intro i hi
      cases i with
      | zero => simpa [prepend] using h
      | succ i => have := dec i (by omega); change D.d (p i) c + (i+1) = _; omega

theorem Metric.connectedInduction (D : G.Metric) (P : V → Prop) (root : V)
    (base : P root) (step : ∀ x y, P x → G.adj x y → P y) (v : V) : P v := by
  generalize h : D.d v root = n
  induction n generalizing v with
  | zero => exact (D.zero .. |>.1 h) ▸ base
  | succ n ih =>
    have ne : v ≠ root := fun e => by rw [e,D.refl] at h; omega
    obtain ⟨w,edge,dec⟩ := D.down v root ne
    exact step w v (ih w (by omega)) (G.symm edge)

theorem Metric.arcDist (D : G.Metric) {g : Nat} (C : G.Ring g) (i k : Nat) :
    D.d (C.p i) (C.p (i+k)) ≤ k := by
  induction k with
  | zero => simp [D.refl]
  | succ k ih =>
    have h := D.tri (C.p i) (C.p (i+k)) (C.p (i+k+1))
    have e := (D.one ..).2 (C.step (i+k))
    rw [show i+(k+1)=i+k+1 by omega]
    omega

theorem Ring.dist_pos {g : Nat} (C : G.Ring g) (D : G.Metric) (i j : Nat) :
    D.d (C.p i) (C.p j) ≤ offset g i j := by
  have h := D.arcDist C i (offset g i j)
  rwa [(C.offset_spec i j).2] at h

/-- If two paths from adjacent vertices meet, their disjoint initial segments
plus the joining edge give a cycle. This is the short-cycle argument for the
breadth-first levels in Section 3. -/
theorem cycle_from_routes {g : Nat} (hg : G.IsGirth g)
    {p q : Nat → V} {n m : Nat} (hp : G.Segment p (n+1)) (hq : G.Segment q (m+1))
    (join : G.adj (p 0) (q 0)) (meet : p n=q m)
    (pfirst : 0<n → p 1 ≠ q 0) (qfirst : 0<m → q 1 ≠ p 0) : g ≤ n+m+1 := by
  classical
  let F (t : Nat) := ∃ i j, i≤n ∧ j≤m ∧ p i=q j ∧ i+j=t
  have ex : ∃t,F t := ⟨_,n,m,Nat.le_refl _,Nat.le_refl _,meet,rfl⟩
  obtain ⟨t,ht,least⟩ : ∃ t,F t ∧ ∀ k,k<t → ¬F k := by
    obtain ⟨z,hz⟩ := ex
    induction z using Nat.strongRecOn with
    | ind z ih =>
      by_cases smaller : ∃ k,k<z ∧ F k
      · obtain ⟨k,hk,hf⟩ := smaller
        exact ih k hk hf
      · exact ⟨z,hz,fun k hk hf => smaller ⟨k,hk,hf⟩⟩
  obtain ⟨a,b,ha,hb,eq,hs⟩ := ht
  have dis (i j : Nat) (hi : i≤a) (hj : j≤b) (sm : i+j<a+b) :
      p i ≠ q j := fun e => least (i+j) (by omega) ⟨i,j,by omega,by omega,e,rfl⟩
  have size : 2≤a+b := by
    by_cases h0 : a=0
    · subst a
      by_cases h1 : b=0
      · subst b; exact (G.loopless _ (eq ▸ join)).elim
      · by_cases h2 : b=1
        · subst b; exact (qfirst (by omega) eq.symm).elim
        · omega
    · by_cases h1 : b=0
      · subst b
        by_cases h2 : a=1
        · subst a; exact (pfirst (by omega) eq).elim
        · omega
      · omega
  -- Trace p from its start to the meeting point, then q backwards.
  let f (k : Nat) := if k≤a then p k else q (a+b-k)
  have H : G.Cycle f (a+b+1) := by
    refine ⟨⟨?_,?_⟩,by omega,?_⟩
    · intro i j hi hj e
      dsimp [f] at e
      split at e <;> split at e
      · exact hp.distinct _ _ (by omega) (by omega) e
      · exact (dis i (a+b-j) (by omega) (by omega) (by omega) e).elim
      · exact (dis j (a+b-i) (by omega) (by omega) (by omega) e.symm).elim
      · have := hq.distinct (a+b-i) (a+b-j) (by omega) (by omega) e
        omega
    · intro i hi
      by_cases h : i<a
      · simpa [f,show i≤a by omega,show i+1≤a by omega] using hp.next i (by omega)
      · have hb1 : a+b-(i+1)+1=a+b-i := by omega
        have e := G.symm (hq.next (a+b-(i+1)) (by omega))
        rw [hb1] at e
        by_cases same : i=a
        · subst i
          simpa [f,eq,show ¬a+1≤a by omega] using e
        · simpa [f,show ¬i≤a by omega,show ¬i+1≤a by omega] using e
    · by_cases b0 : b=0
      · subst b; simpa [f,eq] using G.symm join
      · simpa [f,show ¬a+b≤a by omega] using G.symm join
  have := hg.least f _ H
  omega

theorem notLeafOnCycle {g : Nat} (C : G.Ring g) (i : Nat) :
    ¬ ∃ a,G.LeafAt (C.p i) a := by
  rintro ⟨a,_,unique⟩
  have sz := C.size
  let t := i+g-1
  have eq : C.p (t+1) = C.p i := by
    rw [show t+1=i+g by dsimp [t]; omega, C.period]
  have left := unique _ (eq ▸ G.symm (C.step t))
  have right := unique _ (C.step i)
  have inj := C.window_inj (a:=t) (i:=0) (j:=2) (by omega) (by omega)
  have e2 : C.p (t+2) = C.p (i+1) := by
    rw [show t+2=(i+1)+g by dsimp [t]; omega, C.period]
  exact (by decide : (0:Nat)≠2) (inj (by simpa [e2] using left.trans right.symm))

theorem maxIndex (f : Nat → Nat) (n : Nat) : ∃ j, j≤n ∧ ∀ i,i≤n → f i≤f j := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,fun _ h => by have := Nat.eq_zero_of_le_zero h; subst_vars; omega⟩
  | succ n ih =>
    obtain ⟨j,hj,hm⟩ := ih
    by_cases last : f j ≤ f (n+1)
    · exact ⟨n+1,Nat.le_refl _,fun i hi => by
        by_cases e : i=n+1
        · subst i; omega
        · exact Nat.le_trans (hm i (by omega)) last⟩
    · exact ⟨j,by omega,fun i hi => by
        by_cases e : i=n+1
        · subst i; omega
        · exact hm i (by omega)⟩

/-- The preliminary bound in DeLaViña's Theorem 3: a cycle whose vertices
are all at depths at most r-1 forces a cycle of length at most 2r-1. -/
theorem leaf_circle_girth {g r : Nat} (C : G.Ring g) (hg : G.IsGirth g)
    (D : G.Metric) {c : V} (hc : Center D c r)
    (leaves : ∀ y, D.d c y=r → ∃ a,G.LeafAt y a) : g+1 ≤ 2*r := by
  have sz := C.size
  have inside (i : Nat) : D.d (C.p i) c < r := by
    rw [D.symm]
    exact Nat.lt_of_le_of_ne (hc.bound _) (fun e => notLeafOnCycle C i (leaves _ e))
  obtain ⟨a,ha,hm⟩ := maxIndex (fun i => D.d (C.p i) c) (g-1)
  have maxd (i : Nat) : D.d (C.p i) c ≤ D.d (C.p a) c := by
    rw [←C.at_residue i]
    exact hm _ (by have := Nat.mod_lt i (show 0<g by omega); omega)
  obtain ⟨p,hp0,hpc,hp,dp⟩ := D.route (C.p a) c
  let t := a+g-1
  have t1 : C.p (t+1)=C.p a := by rw [show t+1=a+g by dsimp [t];omega, C.period]
  have t2 : C.p (t+2)=C.p (a+1) := by
    rw [show t+2=(a+1)+g by dsimp [t];omega, C.period]
  have distinct : C.p t ≠ C.p (a+1) := by
    intro e
    have := C.window_inj (a:=t) (i:=0) (j:=2) (by omega) (by omega) (by simpa [t2] using e)
    omega
  obtain ⟨b,edge,good⟩ : ∃ b,G.adj (C.p a) (C.p b) ∧ p 1 ≠ C.p b := by
    by_cases e : p 1=C.p (a+1)
    · exact ⟨t,t1 ▸ G.symm (C.step t),fun h => distinct (h.symm.trans e)⟩
    · exact ⟨a+1,C.step a,e⟩
  obtain ⟨q,hq0,hqc,hq,dq⟩ := D.route (C.p b) c
  have upper := cycle_from_routes hg hp hq (hp0 ▸ hq0 ▸ edge) (hpc.trans hqc.symm)
    (fun _ => hq0 ▸ good) (by
      intro pos e
      have hd := dq 1 (by omega)
      rw [e,hp0] at hd
      have m := maxd b
      omega)
  have := inside a
  have := inside b
  omega

theorem HasPath.shrink {m n : Nat} (h : G.HasPath n) (le : m≤n) : G.HasPath m := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,⟨⟨fun i j a b => hp.distinct i j (by omega) (by omega),
    fun i hi => hp.next i (by omega)⟩,fun i j a b => hp.noChord i j a (by omega)⟩⟩

/-- Section 3, Case B, in the stronger form with arbitrary radius ≥ 2:
a geodesic from a leaf's neighbor can be extended through that leaf. -/
theorem leaf_path {r : Nat} (D : G.Metric) {c y a : V} (hc : Center D c r)
    (hr : 2≤r) (leaf : G.LeafAt y a) : G.HasPath (r+2) := by
  obtain ⟨t,ht⟩ := hc.minimal a
  obtain ⟨p,h0,hend,hs,dec⟩ := D.route a t
  have ip : G.InducedPath p (D.d a t+1) := by
    refine ⟨hs,?_⟩
    intro i j hij hj edge
    have e := (D.one ..).2 edge
    have z := D.tri (p i) (p j) t
    have := dec i (by omega)
    have := dec j (by omega)
    omega
  have pre := ip.pre (x:=y) (by
    intro i hi same
    by_cases last : i=D.d a t
    · subst i
      have eq := same.trans hend
      have d := (D.one ..).2 (G.symm leaf.1)
      rw [eq] at d
      omega
    · have e := hs.next i (by omega)
      rw [←same] at e
      have bad := hs.distinct (i+1) 0 (by omega) (by omega) ((leaf.2 _ e).trans h0.symm)
      omega) (h0 ▸ leaf.1) (by
    intro i hi hin edge
    have := hs.distinct i 0 hin (by omega) ((leaf.2 _ edge).trans h0.symm)
    omega)
  exact HasPath.shrink (G:=G) ⟨_,pre⟩ (by omega)

end WOW136.Graph
