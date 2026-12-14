import RunRelabel

/- Jasonodomjr2 with ChatGPT. Lengths, tie rules and membership tests
   for the schedule after the first-symbol labels have been put in order. -/
namespace Packing43.Sparse.Schedule
open Finset Seeds
variable {U : Finset Tail} {g : Tail → Fin 6} {E : List Tail}
    {code : Tail → ℕ} {rows : Fin 6 → List Tail} {extra : List Tail}
    (o : Schedule code U g 1 E [2,3,4,5] rows extra)

include o

theorem rowMem (v : Fin 6) (w : Tail) :
    w ∈ rows v ↔ w ∈ U ∧ Function.Injective w ∧ g w = v := by
  rw [← List.mem_toFinset,(o.complete v).1]
  simp only [group,mem_filter,and_assoc]

theorem extraMem (w : Tail) :
    w ∈ extra ↔ w ∈ U ∧ ¬Function.Injective w := by
  rw [← List.mem_toFinset,o.extras.enumerates,mem_filter]

theorem rowLength (v : Fin 6) : (rows v).length = (group U g v).card := by
  rw [← List.toFinset_card_of_nodup (o.complete v).2,(o.complete v).1]

theorem extraLength :
    extra.length = (U.filter fun w => ¬Function.Injective w).card := by
  rw [← List.toFinset_card_of_nodup o.extras.distinct,o.extras.enumerates]

theorem rowCap (r : Root U g 1) (v : Fin 6) : (rows v).length ≤ 6 := by
  rw [o.rowLength v]
  exact (groupSmall U g v).trans (capacity r.labeled v)

theorem rowLower (r : Root U g 1) : 3 ≤ (rows 1).length := by
  rw [o.rowLength 1]
  exact r.three

theorem rowOrder (v : Fin 6) (hv : 1 < v) :
    Ordered code (group U g v) (rows v) := by
  apply o.others v
  exact (show ∀ j : Fin 6, 1 < j → j ∈ ([2,3,4,5] : List (Fin 6)) by decide) v hv

theorem rowMono (a b : Fin 6) (ha : a ≠ 0) (ab : a ≤ b) :
    (rows b).length ≤ (rows a).length := by
  by_cases eq : a = b
  · rw [eq]
  let L : List (Fin 6) := [1,2,3,4,5]
  let i : Fin 5 := ⟨a.val - 1,by omega⟩
  let j : Fin 5 := ⟨b.val - 1,by omega⟩
  have get : ∀ k : Fin 5, L.get k = k.succ := by
    intro k
    fin_cases k <;> rfl
  have ei : L.get i = a := by rw [get]; ext; simp only [i,Fin.val_succ]; omega
  have ej : L.get j = b := by rw [get]; ext; simp only [j,Fin.val_succ]; omega
  have t := List.pairwise_iff_get.mp o.decreasing i j (by
    change a.val - 1 < b.val - 1; omega)
  rw [o.rowLength b,o.rowLength a,← ei,← ej]
  exact t

theorem lastGroup (r : Root U g 1) (q : FourCase U g) : (rows 5).length ≤ 1 := by
  obtain ⟨_,v,vn,one,_⟩ := restrict r.labeled q
  apply (o.rowMono v 5 vn (by omega)).trans
  rw [o.rowLength v]
  exact (groupSmall U g v).trans one

end Packing43.Sparse.Schedule

namespace Packing43.Sparse.Schedule
open Finset Seeds
variable {U : Finset Tail} {g : Tail → Fin 6} {E : List Tail}
    {code : Tail → ℕ} {rows : Fin 6 → List Tail} {extra : List Tail}
    (o : Schedule code U g 1 E [2,3,4,5] rows extra)
include o

theorem flatRows (r : Root U g 1) :
    let full := (([1,2,3,4,5] : List (Fin 6)).map rows).flatten
    full.Nodup ∧ full.toFinset = U.filter Function.Injective := by
  intro full
  constructor
  · refine List.nodup_flatten.mpr ⟨?_,?_⟩
    · intro l hl
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
      exact (o.complete v).2
    · rw [List.pairwise_map]
      have nd : ([1,2,3,4,5] : List (Fin 6)).Pairwise (· ≠ ·) := o.distinct
      refine nd.imp ?_
      intro v u vu w wm wn
      exact vu (((o.rowMem v w).mp wm).2.2.symm.trans ((o.rowMem u w).mp wn).2.2)
  · ext w
    rw [List.mem_toFinset,mem_filter]
    constructor
    · intro h
      obtain ⟨l,hl,wm⟩ := List.mem_flatten.mp h
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
      obtain ⟨u,i,_⟩ := (o.rowMem v w).mp wm
      exact ⟨u,i⟩
    · rintro ⟨u,i⟩
      have m : g w ∈ ([1,2,3,4,5] : List (Fin 6)) := by
        rw [← List.mem_toFinset,o.all]
        exact mem_erase.mpr ⟨r.labeled.labels w u,mem_univ _⟩
      exact List.mem_flatten.mpr ⟨rows (g w),List.mem_map.mpr ⟨g w,m,rfl⟩,
        (o.rowMem _ _).mpr ⟨u,i,rfl⟩⟩

theorem flatRest (r : Root U g 1) (L : List Tail) (hs : rows 1 = E ++ L) :
    let rest := [L,rows 2,rows 3,rows 4,rows 5].flatten
    rest.Nodup ∧ rest.toFinset = (U.filter Function.Injective) \ E.toFinset := by
  intro rest
  obtain ⟨nd,eq⟩ := o.flatRows r
  have total : (([1,2,3,4,5] : List (Fin 6)).map rows).flatten = E ++ rest := by
    change rows 1 ++ [rows 2,rows 3,rows 4,rows 5].flatten = _
    rw [hs,List.append_assoc]
    rfl
  rw [total] at nd eq
  obtain ⟨_,fresh,sep⟩ := List.nodup_append.mp nd
  refine ⟨fresh,?_⟩
  rw [← eq,List.toFinset_append]
  ext w
  simp only [mem_sdiff,mem_union,List.mem_toFinset]
  exact ⟨fun h => ⟨.inr h,fun m => sep w m w h rfl⟩,fun h => h.1.resolve_left h.2⟩

end Packing43.Sparse.Schedule
