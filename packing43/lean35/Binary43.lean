import Packing43
import Mathlib.Order.Bounds.Defs

/- Jasonodomjr2 with ChatGPT. Binary constant-weight codes and
   seven-point packings describe the same sizes. -/
namespace Packing43.Binary
open Finset

def support {n : ℕ} (x : Fin n → Fin 2) : Finset (Fin n) :=
  univ.filter fun i => x i = 1

def distance {n : ℕ} (x y : Fin n → Fin 2) : ℕ :=
  (univ.filter fun i => x i ≠ y i).card

theorem distance_add {n : ℕ} (x y : Fin n → Fin 2) :
    distance x y + 2 * (support x ∩ support y).card = (support x).card + (support y).card := by
  have h : (univ.filter fun i => x i ≠ y i) =
      (support x ∪ support y) \ (support x ∩ support y) := by
    ext i
    simp only [support,mem_sdiff,mem_union,mem_inter,mem_filter,mem_univ,true_and]
    omega
  unfold distance
  rw [h]
  have a := card_sdiff_add_card_eq_card (inter_subset_union (s := support x) (t := support y))
  have b := card_union_add_card_inter (support x) (support y)
  omega

def HasCode (n d w m : ℕ) : Prop :=
  ∃ C : Fin m → Fin n → Fin 2, (∀ i, (support (C i)).card = w) ∧
    ∀ i j, i ≠ j → d ≤ distance (C i) (C j)

theorem code_iff (m : ℕ) : HasCode 43 12 7 m ↔ HasBlocks m := by
  constructor
  · rintro ⟨C,size,apart⟩
    refine ⟨fun i => support (C i),size,?_⟩
    intro i j h
    have d := distance_add (C i) (C j)
    rw [size i,size j] at d
    have := apart i j h
    change (support (C i) ∩ support (C j)).card ≤ 1
    omega
  · rintro ⟨B,size,meet⟩
    let C (i : Fin m) (x : Fin 43) : Fin 2 := if x ∈ B i then 1 else 0
    have eq (i : Fin m) : support (C i) = B i := by
      ext x
      simp [support,C]
    refine ⟨C,fun i => by rw [eq,size],?_⟩
    intro i j h
    have d := distance_add (C i) (C j)
    rw [eq,eq,size,size] at d
    have := meet i j h
    omega

theorem codeMaximum (h : IsGreatest {m : ℕ | HasBlocks m} 32) :
    IsGreatest {m : ℕ | HasCode 43 12 7 m} 32 := by
  simpa only [code_iff] using h

end Packing43.Binary
#print axioms Packing43.Binary.codeMaximum

