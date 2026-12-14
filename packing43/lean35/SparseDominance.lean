import SparseOrbit

/- Jasonodomjr2 with ChatGPT. Choosing the first possible seed in the
   ordered list of 40 representatives also allows a branch to be pruned
   as soon as an earlier triple appears in another largest class. -/
namespace Packing43.Sparse
open Finset Seeds

theorem forty : stage53.size = 40 := by decide +kernel

def rank (E : List Tail) : ℕ := stage53.toList.idxOf E

def Minimal (E : List Tail) (U : Finset Tail) (g : Tail → Fin 6) (z : Fin 6) : Prop :=
  ∀ v, v ≠ 0 → (group U g v).card = (group U g z).card →
  ∀ f p : Perm, f 0 = 0 → ∀ F ∈ stage53,
    F.toFinset ⊆ (group U g v).image (rename f p) → rank E ≤ rank F

def CheckMinimal : Prop :=
  ∀ E ∈ stage53, ∀ U g z, Root U g z → Pruned U g z →
    E.toFinset ⊆ group U g z → Minimal E U g z → False

theorem rootsOfMinimal (test : CheckMinimal) : CheckRoots := by
  classical
  intro E he U g z r _ s
  let active := stage53.toList.toFinset.filter fun F =>
    ∃ V G y, Root V G y ∧ F.toFinset ⊆ group V G y
  have one : E ∈ active := mem_filter.mpr
    ⟨List.mem_toFinset.mpr (Array.mem_def.mp he),U,g,z,r,s⟩
  obtain ⟨F,hF,least⟩ := exists_min_image active rank ⟨E,one⟩
  obtain ⟨fm,V,G,y,root,sub⟩ := mem_filter.mp hF
  have mem : F ∈ stage53 := Array.mem_def.mpr (List.mem_toFinset.mp fm)
  apply test F mem V G y root (prune root) sub
  intro v vn eq f p fz L lm incl
  have root' : Root V G v := by
    refine ⟨root.labeled,root.problem,vn,?_,?_⟩
    · intro w wn
      exact (root.maximal w wn).trans eq.ge
    · exact root.three.trans eq.ge
  obtain ⟨H,next,carry⟩ := relabel root' f p fz
  rw [←carry] at incl
  exact least L (mem_filter.mpr
    ⟨List.mem_toFinset.mpr (Array.mem_def.mp lm),_,H,v,next,incl⟩)

theorem checkOfMinimal (test : CheckMinimal) : Check := checkOfRoots (rootsOfMinimal test)

theorem sufficientMinimal (test : CheckMinimal) : M5A ∧ M5B ∧ FifteenSearch :=
  sufficient (checkOfMinimal test)

end Packing43.Sparse
#print axioms Packing43.Sparse.sufficientMinimal
