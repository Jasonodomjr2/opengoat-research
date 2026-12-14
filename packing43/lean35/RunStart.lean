import RunBasics
import RunTags
import RunParts

/- Jasonodomjr2 with ChatGPT. From a scheduled sparse counterexample,
   extract the first open class and its four successors. The fixed
   representative is the prefix of the first class. -/
namespace Packing43.Run
open Finset Seeds Sparse

variable {U : Finset T} {g : T → Fin 6} {z : Fin 6} {E : List T}
    {labels : List (Fin 6)} {rows : Fin 6 → List T} {extra : List T}

theorem start (he : E ∈ stage53) (r : Root U g z)
    (sub : E.toFinset ⊆ group U g z) (m : Minimal E U g z)
    (ord : Schedule key U g z E labels rows extra) :
    ∃ G L R, Root U G 1 ∧ E.toFinset ⊆ group U G 1 ∧ Minimal E U G 1 ∧
      (L :: R).flatten.Nodup ∧ (L :: R).flatten.toFinset =
        (U.filter Function.Injective) \ E.toFinset ∧
      R.length = 4 ∧ (∀ w ∈ L, (G w).val = 1) ∧ Tagged G 2 R ∧
      ((E.length + L.length) :: R.map List.length).Pairwise (· ≥ ·) ∧
      L.Pairwise (fun a b => key a < key b) ∧ Sorted R ∧
      (FourCase U G → (R.map List.length).getLast? = some 1 ∨
        (R.map List.length).getLast? = some 0) := by
  obtain ⟨G,P,root,first,minimal,o⟩ := reindexSchedule r sub m ord
  obtain ⟨L,hL,sorted⟩ := o.seed
  let R := [P 2,P 3,P 4,P 5]
  obtain ⟨nd,eq⟩ := o.flatRest root L hL
  have tag (v : Fin 6) (w : T) (hw : w ∈ P v) : (G w).val = v.val :=
    congrArg Fin.val ((o.rowMem v w).mp hw).2.2
  refine ⟨G,L,R,root,first,minimal,nd,eq,rfl,?_,?_,?_,sorted.increasing,?_,?_⟩
  · intro w hw
    exact tag 1 w (hL.symm ▸ List.mem_append_right E hw)
  · exact ⟨tag 2,tag 3,tag 4,tag 5,trivial⟩
  · have mon : (([1,2,3,4,5] : List (Fin 6)).map (fun v => (P v).length)).Pairwise (· ≥ ·) := by
      rw [List.pairwise_map]
      exact o.decreasing.imp fun {a b} h => by
        change (P b).length ≤ (P a).length
        rw [o.rowLength b,o.rowLength a]
        exact h
    change ((P 1).length :: R.map List.length).Pairwise (· ≥ ·) at mon
    rw [hL,List.length_append] at mon
    exact mon
  · intro l hl
    change l ∈ ([2,3,4,5] : List (Fin 6)).map P at hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    exact (o.others v hv).increasing
  · intro q
    have small := o.lastGroup root q
    change some (P 5).length = some 1 ∨ some (P 5).length = some 0
    simp only [Option.some.injEq]
    omega

end Packing43.Run
#print axioms Packing43.Run.start
