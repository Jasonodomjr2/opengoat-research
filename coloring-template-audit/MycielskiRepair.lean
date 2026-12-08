import WalkBridge

namespace OpenGoat.ColoringWalks
open OpenGoat.CompactColoring
abbrev Bipartite (E : EdgeList) := ∃ b : Nat → Bool, ∀ e ∈ E, b e.1 ≠ b e.2

/-- Vertices i<n are original, n+i are their shadows and 2*n is the apex. -/
def mycielski (n : Nat) (E : EdgeList) : EdgeList :=
  E ++ (E.flatMap fun (u,v) => [(u,n+v),(v,n+u)]) ++
    (List.range n).map (fun u => (n+u,2*n))

private theorem myc_bounds {n : Nat} {E : EdgeList}
    (h : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    ∀ e ∈ mycielski n E, e.1 < e.2 ∧ e.2 < 2*n+1 := by
  rintro ⟨a,b⟩ he
  simp only [mycielski, List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range] at he
  rcases he with (he | ⟨⟨u,v⟩,hv,he⟩) | ⟨u,hu,he⟩
  · have := h _ he; dsimp at *; omega
  · have hh := h _ hv
    simp at he
    rcases he with he|he <;> obtain ⟨rfl,rfl⟩ := he <;> dsimp at * <;> omega
  · cases he; dsimp; omega

private def packTwo (a c : Fin 3) : Bool := if a = 0 then c == 1 else c == 0
private theorem packTwo_inj : ∀ a x y : Fin 3, x ≠ a → y ≠ a → x ≠ y →
    packTwo a x ≠ packTwo a y := by decide
private def paint (b : Bool) : Fin 3 := if b then 1 else 0
private theorem paint_ne {x y : Bool} (h : x ≠ y) : paint x ≠ paint y := by
  revert x y; decide
private theorem paint_ne_apex (x : Bool) : paint x ≠ 2 := by revert x; decide

/-- Exact repair on the whole family. A three-coloring of the expanded graph exists
if and only if the original graph has a two-coloring. -/
theorem mycielski_compact_iff {n : Nat} (E : EdgeList)
    (bounds : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    compactOfEdges (2*n+1) (mycielski n E) ∈ graphLanguage ↔ Bipartite E := by
  rw [compactOfEdges_iff _ _ (myc_bounds bounds), signs_iff]
  constructor
  · rintro ⟨f,proper⟩
    let a := f (2*n)
    let pick := fun u => if f u = a then f (n+u) else f u
    have spoke {u : Nat} (hu : u < n) : f (n+u) ≠ a :=
      proper (n+u,2*n) (by simp [mycielski,hu])
    have avoids {u : Nat} (hu : u < n) : pick u ≠ a := by
      dsimp [pick]; split <;> first | exact spoke hu | assumption
    refine ⟨fun u => packTwo a (pick u), ?_⟩
    rintro ⟨u,v⟩ he
    have hh := bounds _ he
    have h₁ : f u ≠ f v := proper (u,v) (by simp only [mycielski,List.mem_append]; exact Or.inl (Or.inl he))
    have h₂ : f u ≠ f (n+v) := proper (u,n+v) (by
      simp only [mycielski,List.mem_append,List.mem_flatMap]
      exact Or.inl (Or.inr ⟨(u,v),he,by simp⟩))
    have h₃ : f v ≠ f (n+u) := proper (v,n+u) (by
      simp only [mycielski,List.mem_append,List.mem_flatMap]
      exact Or.inl (Or.inr ⟨(u,v),he,by simp⟩))
    apply packTwo_inj a _ _ (avoids (hh.1.trans hh.2)) (avoids hh.2)
    dsimp [pick]
    split_ifs with hu hv hv
    · exact (h₁ (hu.trans hv.symm)).elim
    · exact Ne.symm h₃
    · exact h₂
    · exact h₁
  · rintro ⟨b,ok⟩
    let f : Nat → Fin 3 := fun u =>
      if u < n then paint (b u) else if u < 2*n then paint (b (u-n)) else 2
    have old {u} (hu : u < n) : f u = paint (b u) := by simp [f,hu]
    have twin {u} (hu : u < n) : f (n+u) = paint (b u) := by
      simp [f,show ¬ n+u < n by omega,show n+u < 2*n by omega]
    have top : f (2*n) = 2 := by simp [f,show ¬2*n < n by omega]
    refine ⟨f, ?_⟩
    rintro ⟨u,v⟩ he
    simp only [mycielski,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range] at he
    rcases he with (he | ⟨⟨a,b'⟩,he,edge⟩) | ⟨a,ha,edge⟩
    · have hh := bounds _ he
      exact (old (hh.1.trans hh.2)) ▸ (old hh.2) ▸ paint_ne (ok _ he)
    · have hh := bounds _ he
      have hh' := hh.1.trans hh.2
      simp at edge
      rcases edge with edge|edge <;> obtain ⟨rfl,rfl⟩ := edge <;> dsimp only
      · rw [old hh',twin hh.2]; exact paint_ne (ok _ he)
      · rw [old hh.2,twin hh']; exact paint_ne (Ne.symm (ok _ he))
    · cases edge; dsimp only; rw [twin ha,top]; exact paint_ne_apex _
end OpenGoat.ColoringWalks
