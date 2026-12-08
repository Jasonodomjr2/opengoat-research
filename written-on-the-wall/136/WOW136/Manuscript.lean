import WOW136.TerminalLayer
namespace WOW136.Graph
variable {V : Type} {G : Graph V}

/-- Section 3, Case A, given the classical induced-path theorem as used in the
manuscript. The exported theorem also has an independent proof of this case
below, so no external graph theorem is introduced as an axiom. -/
theorem caseA {g r : Nat} (small : g+2≤2*r) (classic : G.HasPath (2*r-1)) :
    G.HasPath (g+1) := classic.shrink (by omega)

/-- Section 3, Case C: follow Claims 1--3 and conclude by Lemma 6. -/
theorem caseC {s : Nat} (hs : 2≤s) (hg : G.IsGirth (2*s+1)) (D : G.Metric)
    {c : V} (hc : Center D c (s+1)) (leaves : ∀ y,D.d c y=s+1 → ∃ a,G.LeafAt y a) :
    G.HasPath (2*s+2) := by
  classical
  let T := pickBFS D c
  by_cases edges : ∀ w z,BFS.Support D c s w → D.d z c=s →
      T.branch w≠T.branch z → G.adj w z
  · obtain ⟨_,_,_,_,_,_,single⟩ := T.claim3 hs hg hc leaves edges
    exact lemma6 hs hg single D hc (Nat.le_refl _)
  · apply Classical.byContradiction
    intro no
    apply edges
    intro w z support dz br
    apply Classical.byContradiction
    intro missing
    obtain ⟨_,leafDepth,lw⟩ := support.2
    exact no (T.claim2 hs hg hc leaves support.1 dz lw br missing)

/-- Split exactly as in DeLaViña's Theorem 3. The lower-girth case is an
explicit local argument, so both the published dependency and its independent
replacement can be audited. -/
theorem manuscriptWithCaseA {g r : Nat} (hg : G.IsGirth g) (D : G.Metric)
    {c : V} (hc : Center D c r) (leaves : ∀ y,D.d c y=r → ∃ a,G.LeafAt y a)
    (low : g+2≤2*r → G.HasPath (g+1)) : G.HasPath (g+1) := by
  obtain ⟨p,hp⟩ := hg.attained
  have sz := hp.size
  have bound := leaf_circle_girth hp.ring hg D hc leaves
  by_cases a : g+2≤2*r
  · exact low a
  · by_cases b : r=2
    · obtain ⟨y,far⟩ := hc.minimal c
      obtain ⟨w,lw⟩ := leaves y (Nat.le_antisymm (hc.bound y) far)
      exact (leaf_path D hc (by omega) lw).shrink (by omega)
    · let s := r-1
      have rs : r=s+1 := by dsimp [s]; omega
      have gs : g=2*s+1 := by dsimp [s]; omega
      have p := caseC (s:=s) (by omega) (gs ▸ hg) D (rs ▸ hc) (rs ▸ leaves)
      simpa only [gs,Nat.add_assoc] using p

theorem manuscriptTheorem3 {g r : Nat} (hg : G.IsGirth g) (D : G.Metric) {c : V}
    (hc : Center D c r) (leaves : ∀ y,D.d c y=r → ∃ a,G.LeafAt y a) :
    G.HasPath (g+1) :=
  manuscriptWithCaseA hg D hc leaves (lowGirthCase hg D hc leaves)

/-- The same derivation with precisely the cited Erdős--Saks--Sós input. -/
theorem manuscriptWithInducedPathTheorem {g r : Nat} (hg : G.IsGirth g) (D : G.Metric)
    {c : V} (hc : Center D c r) (leaves : ∀ y,D.d c y=r → ∃ a,G.LeafAt y a)
    (classic : G.HasPath (2*r-1)) : G.HasPath (g+1) :=
  manuscriptWithCaseA hg D hc leaves (fun small => caseA small classic)

end WOW136.Graph
