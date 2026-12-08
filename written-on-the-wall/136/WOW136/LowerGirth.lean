import WOW136.Attachments
namespace WOW136.Graph
variable {V : Type} {G : Graph V}

theorem Ring.halfDist {g : Nat} (C : G.Ring g) (D : G.Metric) (i j : Nat) :
    D.d (C.p i) (C.p j) ≤ g/2 := by
  by_cases e : i%g=j%g
  · rw [(C.eqmod ..).2 e,D.refl]; omega
  · have sz := C.size
    have sum := offset_sum e (by omega)
    have h := C.dist_pos D i j
    have h' := C.dist_pos D j i
    rw [D.symm (C.p j)] at h'
    omega

/-- Distance argument underlying (1) and (2) of Lemma 6. It only needs every
vertex to be on the cycle or within one edge of it. Even girth is included. -/
theorem Ring.antipodalMarks {g r : Nat} (C : G.Ring g) (D : G.Metric) {c : V} (hc : Center D c r)
    (dom : ∀ x,C.Dominated x) (large : g/2<r) (j : Nat) :
    C.Attached j ∨ (g % 2 = 1 ∧ C.Attached (j+1)) := by
  let k := g/2
  let u := j+(g-k)
  obtain ⟨x,far⟩ := hc.minimal (C.p u)
  have out : ¬C.On x := by
    rintro ⟨i,eq⟩
    have h := C.halfDist D u i
    rw [eq] at h
    omega
  obtain ⟨b,hb⟩ := dom x
  rcases hb with same | edge
  · exact (out ⟨b,same.symm⟩).elim
  · have triangle := D.tri (C.p u) (C.p b) x
    have de := (D.one ..).2 (G.symm edge)
    have lb : k≤D.d (C.p u) (C.p b) := by dsimp [k]; omega
    have sz := C.size
    have ne : u%g ≠ b%g := by
      intro e
      rw [(C.eqmod ..).2 e,D.refl] at lb
      dsimp [k] at lb; omega
    have sum := offset_sum ne (by omega)
    have h := C.dist_pos D u b
    have h' := C.dist_pos D b u
    rw [D.symm (C.p b)] at h'
    have eq := (C.offset_spec u b).2
    have cases : offset g u b=k ∨ offset g u b=k+1 := by dsimp [k] at *; omega
    rcases cases with ab | ab
    · rw [ab,show u+k=j+g by dsimp [u,k]; omega,C.period] at eq
      exact Or.inl ⟨x,out,eq ▸ edge⟩
    · rw [ab,show u+(k+1)=(j+1)+g by dsimp [u,k]; omega,C.period] at eq
      exact Or.inr ⟨by dsimp [k] at *; omega, x, out, eq ▸ edge⟩

/-- Every consecutive pair has a mark. At even girth the first alternative in
`antipodalMarks` is forced for every index. -/
theorem Ring.cover {g r : Nat} (C : G.Ring g) (D : G.Metric) {c : V} (hc : Center D c r)
    (dom : ∀ x,C.Dominated x) (large : g/2<r) (j : Nat) :
    C.Attached j ∨ C.Attached (j+1) :=
  (C.antipodalMarks D hc dom large j).imp_right And.right

/-- A direct version of the final cycle argument. For g ≥ 6, an extra edge
between the two attachments would produce a 5-cycle shorter than g. For g = 5
use an actual leaf for one endpoint. -/
theorem long_path_large_girth {g r : Nat} (C : G.Ring g) (hg : G.IsGirth g) (h5 : 5≤g)
    (D : G.Metric) {c : V} (hc : Center D c r) (large : g/2<r)
    {y a : V} (leaf : G.LeafAt y a) : G.HasPath (g+1) := by
  classical
  apply Classical.byContradiction
  intro no
  have dom := C.dominates_of_no_path hg h5 D no
  have cov := C.cover D hc dom large
  by_cases gt : 5<g
  · obtain ⟨i,⟨v,ov,av⟩,⟨w,ow,aw⟩⟩ := two_apart _ cov
    exact no (C.long_path hg h5 ov ow av aw (fun e => by
      have := C.attachment_edge hg h5 ov ow av aw e
      omega))
  · have five : g=5 := by omega
    have oy : ¬C.On y := by
      rintro ⟨i,eq⟩
      exact notLeafOnCycle C i ⟨a,eq ▸ leaf⟩
    obtain ⟨i,hi⟩ := dom y
    rcases hi with eq | ay
    · exact oy ⟨i,eq.symm⟩
    · have only := leaf.2 _ ay
      rcases cov (i+2) with ⟨w,ow,aw⟩ | ⟨w,ow,aw⟩
      · exact no (C.long_path hg h5 oy ow ay aw (fun e =>
          ow ⟨i,only.trans (leaf.2 _ e).symm⟩))
      · have eq : C.p ((i+2+1)+2)=C.p i := by
          rw [show (i+2+1)+2=i+g by omega, C.period]
        exact no (C.long_path hg h5 ow oy aw (eq ▸ ay) (fun e =>
          ow ⟨i,only.trans (leaf.2 _ (G.symm e)).symm⟩))

/-- Independent local proof of Section 3, Case A. The bound on g is the
case hypothesis. This discharges the application of the classical
Erdős--Saks--Sós theorem without taking it as a new axiom. -/
theorem lowGirthCase {g r : Nat} (hg : G.IsGirth g) (D : G.Metric) {c : V}
    (hc : Center D c r) (leaves : ∀ y,D.d c y=r → ∃ a,G.LeafAt y a)
    (small : g+2≤2*r) : G.HasPath (g+1) := by
  obtain ⟨p,hp⟩ := hg.attained
  have sz := hp.size
  obtain ⟨y,far⟩ := hc.minimal c
  obtain ⟨a,ha⟩ := leaves y (Nat.le_antisymm (hc.bound y) far)
  by_cases h : 5≤g
  · exact long_path_large_girth hp.ring hg h D hc (by omega) ha
  · exact (leaf_path D hc (by omega) ha).shrink (by omega)

end WOW136.Graph
