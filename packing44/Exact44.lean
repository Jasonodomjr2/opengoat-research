import Exact43
import Witness44
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- A(44,12,7) = 38. Jason Odom (Jasonodomjr2) with ChatGPT.
   Point deletion, adapted from the 42-point argument to the indexed families
   used in Exact43. Only the 43-point theorem is needed for the upper bound. -/
namespace Packing44
open Finset

variable {n m : ℕ}

/-- Renumber the points after deleting x. -/
private def relabel (x : Fin (n+1)) (b : Finset (Fin (n+1))) : Finset (Fin n) :=
  univ.filter fun i => x.succAbove i ∈ b

private theorem restore {x : Fin (n+1)} {b : Finset (Fin (n+1))} (hx : x ∉ b) :
    (relabel x b).image x.succAbove = b := by
  ext y
  constructor
  · intro hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hi).2
  · intro hy
    have hne : y ≠ x := fun e => hx (e ▸ hy)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩

/-- The blocks missing x give a packing on the remaining n points. -/
theorem delete_one (B : Fin m → Finset (Fin (n+1))) (sz : ∀ i, (B i).card = 7)
    (meet : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) (x : Fin (n+1)) :
    HasBlocks n (univ.filter fun i => x ∉ B i).card := by
  let S := univ.filter fun i => x ∉ B i
  let e := S.equivFin.symm
  have misses (i : Fin S.card) : x ∉ B (e i).val :=
    (mem_filter.mp (e i).property).2
  refine ⟨fun i => relabel x (B (e i).val), ?_, ?_⟩
  · intro i
    rw [← card_image_of_injective _ (Fin.succAbove_right_injective (p := x)),
        restore (misses i)]
    exact sz _
  · intro i j hij
    have hne : (e i).val ≠ (e j).val :=
      fun he => hij (e.injective (Subtype.ext he))
    rw [← card_image_of_injective _ (Fin.succAbove_right_injective (p := x))]
    apply le_trans (card_le_card (image_inter_subset x.succAbove _ _))
    rw [restore (misses i), restore (misses j)]
    exact meet _ _ hne

/-- Each block is counted once for each point outside it. -/
theorem point_deletion {c : ℕ} (upper : ∀ k, HasBlocks n k → k ≤ c)
    (h : HasBlocks (n+1) m) : (n+1-7) * m ≤ (n+1) * c := by
  obtain ⟨B, sz, meet⟩ := h
  have count (i : Fin m) :
      (∑ x : Fin (n+1), if x ∉ B i then 1 else 0) = n+1-7 := by
    rw [← sum_filter, ← card_eq_sum_ones, filter_notMem_eq_sdiff,
        card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, sz i]
  calc
    (n+1-7) * m = ∑ i : Fin m, ∑ x : Fin (n+1), if x ∉ B i then 1 else 0 := by
      simp only [count]
      simp [Nat.mul_comm]
    _ = ∑ x : Fin (n+1), (univ.filter fun i => x ∉ B i).card := by
      rw [sum_comm]
      simp only [card_eq_sum_ones, sum_filter]
    _ ≤ ∑ _x : Fin (n+1), c :=
      sum_le_sum fun x _ => upper _ (delete_one B sz meet x)
    _ = (n+1) * c := by simp

/-- There are 44 deletions, each retaining at most 32 blocks.
    Every block survives 37 times, so 37m ≤ 1408. -/
theorem packing44_le38 (h : HasBlocks 44 m) : m ≤ 38 := by
  have h43 : ∀ k, HasBlocks 43 k → k ≤ 32 := fun _ hk => Packing43.maximum.2 hk
  have hcount : 37 * m ≤ 44 * 32 := point_deletion (n := 43) h43 h
  omega

theorem no39 : ¬ HasBlocks 44 39 := by
  intro h
  have := packing44_le38 h
  omega

theorem maximum : IsGreatest {k : ℕ | HasBlocks 44 k} 38 :=
  ⟨exists38, fun _ h => packing44_le38 h⟩

open Packing43.Binary

/-- The distance between two weight-seven words is 14 minus twice the
    size of their support intersection. -/
theorem code_iff (n m : ℕ) : HasCode n 12 7 m ↔ HasBlocks n m := by
  constructor
  · rintro ⟨C, size, apart⟩
    refine ⟨fun i => support (C i), size, ?_⟩
    intro i j h
    have d := distance_add (C i) (C j)
    rw [size i, size j] at d
    have := apart i j h
    change (support (C i) ∩ support (C j)).card ≤ 1
    omega
  · rintro ⟨B, size, meet⟩
    let C (i : Fin m) (x : Fin n) : Fin 2 := if x ∈ B i then 1 else 0
    have eq (i : Fin m) : support (C i) = B i := by
      ext x
      simp [support, C]
    refine ⟨C, fun i => by rw [eq, size], ?_⟩
    intro i j h
    have d := distance_add (C i) (C j)
    rw [eq, eq, size, size] at d
    have := meet i j h
    omega

theorem A44 : IsGreatest {k : ℕ | HasCode 44 12 7 k} 38 := by
  simpa only [Packing44.code_iff] using maximum

end Packing44

#check Packing44.maximum
#check Packing44.A44
#print axioms Packing44.exists38
#print axioms Packing44.point_deletion
#print axioms Packing44.packing44_le38
#print axioms Packing44.no39
#print axioms Packing44.maximum
#print axioms Packing44.A44
