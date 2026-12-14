import Array13

/- Jasonodomjr2 with ChatGPT. Realize a 24-word code as a packing on
   42 cells plus one unused point. The unused block indices are empty. -/
namespace Packing43
open Finset Normal
namespace Words24

private def cell (c : Fin 7) (a : Fin 6) : Pt :=
  ⟨6*c.val + a.val + 1, by omega⟩
private def column (x : Pt) : Fin 7 := ⟨(x.val-1)/6, by omega⟩

private theorem colCell (c : Fin 7) (a : Fin 6) : column (cell c a) = c := by
  apply Fin.ext
  simp only [column, cell]
  omega

private theorem cellNe (c : Fin 7) (a : Fin 6) : cell c a ≠ 0 := by
  intro e
  have z := congrArg Fin.val e
  simp [cell] at z

private theorem cellInj (c : Fin 7) : Function.Injective (cell c) := by
  intro a b e
  have z := congrArg Fin.val e
  simp only [cell] at z
  omega

private theorem width (c : Fin 7) :
    (univ.filter fun x : Pt => x ≠ 0 ∧ column x = c).card = 6 := by
  have eq : (univ.filter fun x : Pt => x ≠ 0 ∧ column x = c) = univ.image (cell c) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨ne, rfl⟩
      refine ⟨⟨(x.val-1)%6, by omega⟩, ?_⟩
      apply Fin.ext
      simp only [cell, column]
      have hx : x.val ≠ 0 := fun e => ne (Fin.ext e)
      have hm := Nat.mod_add_div (x.val-1) 6
      omega
    · rintro ⟨a, rfl⟩
      exact ⟨cellNe _ _, colCell _ _⟩
  rw [eq, card_image_of_injective _ (cellInj c)]
  simp

private def row (w : Word) := univ.image fun c => cell c (w c)

private theorem rowInj (w : Word) : Function.Injective (fun c => cell c (w c)) := by
  intro c d h
  simpa only [colCell] using congrArg column h

private theorem rowCount (w : Word) : (row w).card = 7 := by
  rw [row, card_image_of_injective _ (rowInj w)]
  simp

private theorem rowCol (w : Word) (c : Fin 7) :
    ((row w).filter fun x => column x = c).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨cell c (w c), ?_⟩
  ext x
  simp only [row, mem_filter, mem_image, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨⟨d, rfl⟩, e⟩
    rw [colCell] at e
    subst d
    rfl
  · rintro rfl
    exact ⟨⟨c, rfl⟩,colCell _ _⟩

private theorem rowOverlap (u v : Word) :
    (row u ∩ row v).card = agreements u v := by
  have eq : row u ∩ row v =
      (univ.filter fun c => u c = v c).image (fun c => cell c (u c)) := by
    ext x
    simp only [row, mem_inter, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨c,rfl⟩,⟨d,h⟩⟩
      have hd : d = c := by simpa only [colCell] using congrArg column h
      subst d
      exact ⟨c,cellInj c h.symm,rfl⟩
    · rintro ⟨c,h,rfl⟩
      exact ⟨⟨c,rfl⟩, ⟨c, by rw [h]⟩⟩
  rw [eq, card_image_of_injective _ (rowInj u)]
  rfl

private def ix : Fin 24 ↪ Ix :=
  ⟨fun i => ⟨i.val, by omega⟩, by
    intro i k h
    exact Fin.ext (congrArg (fun j : Ix => j.val) h)⟩

private def selected : Finset Ix := univ.map ix

private def blocks (W : Fin 24 → Word) : Blocks :=
  fun i => if h : i.val < 24 then row (W ⟨i.val,h⟩) else ∅

private theorem blocksIx (W : Fin 24 → Word) (i : Fin 24) :
    blocks W (ix i) = row (W i) := by
  change (if h : i.val < 24 then row (W ⟨i.val,h⟩) else ∅) = _
  rw [dite_eq_left i.isLt]

private theorem sparseBlocks (W : Fin 24 → Word)
    (sparse : ∀ i k, i ≠ k → agreements (W i) (W k) ≤ 1) :
    ∀ i k, i ≠ k → (blocks W i ∩ blocks W k).card ≤ 1 := by
  intro i k ne
  unfold blocks
  split <;> split
  · rw [rowOverlap]
    apply sparse
    intro e
    exact ne (Fin.ext (congrArg (fun j : Fin 24 => j.val) e))
  all_goals simp

private theorem array (W : Fin 24 → Word) : arrayAt (blocks W) selected 0 := by
  refine ⟨?_, column, width, ?_⟩
  · intro i hi zero
    obtain ⟨k,_,rfl⟩ := mem_map.mp hi
    rw [blocksIx] at zero
    obtain ⟨c,_,e⟩ := mem_image.mp zero
    exact cellNe _ _ e
  · intro i hi c
    obtain ⟨k,_,rfl⟩ := mem_map.mp hi
    rw [blocksIx]
    exact rowCol _ _

private theorem cardRow (W : Fin 24 → Word) :
    ∀ i ∈ selected, (blocks W i).card = 7 := by
  intro i hi
  obtain ⟨k,_,rfl⟩ := mem_map.mp hi
  rw [blocksIx, rowCount]

private theorem misses (W : Fin 24 → Word) :
    edges2 (blocks W) selected =
      ∑ i, ∑ k, if agreements (W i) (W k) = 0 then 1 else 0 := by
  unfold edges2 selected
  rw [sum_map]
  refine sum_congr rfl fun i _ => ?_
  trans ∑ k ∈ univ.map ix, if (blocks W (ix i) ∩ blocks W k).card = 0 then (1 : ℕ) else 0
  · rw [← sum_filter]; simp
  rw [sum_map]
  refine sum_congr rfl fun k _ => ?_
  rw [blocksIx, blocksIx, rowOverlap]

private theorem symmetric (u v : Word) : agreements u v = agreements v u := by
  rw [← rowOverlap, ← rowOverlap, inter_comm]

private theorem diag (u : Word) : agreements u u = 7 := by
  rw [← rowOverlap, inter_self, rowCount]

/-- Count each unordered miss once, using the smaller index first. -/
theorem doubleCount (W : Fin 24 → Word) :
    (∑ i, ∑ k, if agreements (W i) (W k) = 0 then 1 else 0) =
      2 * ∑ i, ∑ k, if i < k ∧ agreements (W i) (W k) = 0 then 1 else 0 := by
  let q (i k : Fin 24) : ℕ := if i < k ∧ agreements (W i) (W k) = 0 then 1 else 0
  have both (i k : Fin 24) :
      (if agreements (W i) (W k) = 0 then 1 else 0) = q i k + q k i := by
    unfold q
    rcases lt_trichotomy i k with h | h | h
    · simp only [h, not_lt_of_ge h.le, false_and, true_and, ite_false, add_zero]
    · subst k
      simp [diag]
    · rw [symmetric (W k) (W i)]
      simp only [h, not_lt_of_ge h.le, true_and, false_and, ite_false, zero_add]
  calc
    _ = ∑ i, ∑ k, (q i k + q k i) := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => both i k
    _ = (∑ i, ∑ k, q i k) + ∑ i, ∑ k, q k i := by simp only [sum_add_distrib]
    _ = 2 * ∑ i, ∑ k, q i k := by
      rw [two_mul]
      exact congrArg ((∑ i, ∑ k, q i k) + ·) sum_comm

/-- A 24-row code of length seven over six symbols with at most one
    agreement per pair has at least 28 ordered pairs with no agreements. -/
theorem orderedMisses (W : Fin 24 → Word)
    (sparse : ∀ i k, i ≠ k → agreements (W i) (W k) ≤ 1) :
    28 ≤ ∑ i, ∑ k, if agreements (W i) (W k) = 0 then 1 else 0 := by
  have more : ¬edges2 (blocks W) selected ≤ 26 :=
    Array13.noProjection (blocks W) (sparseBlocks W sparse) selected 0
      (cardRow W) (array W) (by simp [selected])
  rw [misses, doubleCount] at more
  rw [doubleCount]
  omega

theorem unorderedMisses (W : Fin 24 → Word)
    (sparse : ∀ i k, i ≠ k → agreements (W i) (W k) ≤ 1) :
    14 ≤ ∑ i, ∑ k, if i < k ∧ agreements (W i) (W k) = 0 then 1 else 0 := by
  have h := orderedMisses W sparse
  rw [doubleCount] at h
  omega

end Words24
end Packing43
#print axioms Packing43.Words24.orderedMisses
#print axioms Packing43.Words24.unorderedMisses
