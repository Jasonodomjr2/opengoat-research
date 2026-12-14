import Base46
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union

namespace Packing46
open Finset
abbrev P := Fin 46
variable {m : ℕ}
abbrev Family (m : ℕ) := Fin m → Finset P
def Regular (B : Family m) := ∀ i, (B i).card = 7
def Linear (B : Family m) := ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1
def pencil (B : Family m) (x : P) : Finset (Fin m) :=
  univ.filter fun i => x ∈ B i
def covered (B : Family m) (x : P) : Finset P :=
  (pencil B x).biUnion fun i => (B i).erase x
def leave (B : Family m) (x : P) := (univ.erase x) \ covered B x

variable {B : Family m}

theorem cover_count (sz : Regular B) (lin : Linear B) (x : P) :
    (covered B x).card = (pencil B x).card * 6 := by
  have has (i) (h : i ∈ pencil B x) : x ∈ B i := (mem_filter.mp h).2
  unfold covered
  rw [card_biUnion]
  · apply sum_const_nat
    intro i hi
    rw [card_erase_of_mem (has i hi), sz]
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨hne, hy⟩ := mem_erase.mp hy
    exact hne (card_le_one_iff.mp (lin i j hij)
      (mem_inter.mpr ⟨hy, (mem_erase.mp hz).2⟩)
      (mem_inter.mpr ⟨has i hi, has j hj⟩))

theorem decomposition (sz : Regular B) (lin : Linear B) (x : P) :
    (leave B x).card + (pencil B x).card * 6 = 45 := by
  have hs : covered B x ⊆ univ.erase x := by
    intro y hy
    obtain ⟨i, _, h⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp h).1, mem_univ _⟩
  have c : (univ.erase x).card = 45 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [← cover_count sz lin, leave, card_sdiff_of_subset hs, Nat.sub_add_cancel (card_le_card hs), c]

theorem degree_le (sz : Regular B) (lin : Linear B) (x : P) :
    (pencil B x).card ≤ 7 := by
  have := decomposition sz lin x
  omega

theorem total (sz : Regular B) : ∑ x, (pencil B x).card = m * 7 := by
  simp only [pencil, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine (sum_const_nat (m := 7) ?_).trans ?_
  · intro i _
    rw [← sum_filter, ← card_eq_sum_ones]
    simpa using sz i
  · simp

theorem upper (h : HasBlocks 46 m) : m ≤ 46 := by
  obtain ⟨B, sz, lin⟩ := h
  have lim : ∑ x, (pencil B x).card ≤ ∑ _x : P, 7 :=
    sum_le_sum fun x _ => degree_le sz lin x
  rw [total sz] at lim
  have eq : (∑ _x : P, 7) = 46 * 7 := by simp
  omega

theorem regular_dual {F : Family 46} (sz : Regular F) (lin : Linear F) :
    Regular (pencil F) := by
  intro x
  have bd := degree_le sz lin x
  by_contra ne
  have lim : ∑ y, (pencil F y).card < ∑ _y : P, 7 :=
    sum_lt_sum (fun y _ => degree_le sz lin y) ⟨x, mem_univ _, by omega⟩
  rw [total sz] at lim
  have eq : (∑ _x : P, 7) = 46 * 7 := by simp
  omega

theorem linear_dual {F : Family 46} (lin : Linear F) : Linear (pencil F) := by
  intro x y ne
  apply card_le_one_iff.mpr
  intro i j hi hj
  by_contra hij
  simp only [mem_inter, pencil, mem_filter] at hi hj
  exact ne (card_le_one_iff.mp (lin i j hij)
    (mem_inter.mpr ⟨hi.1.2, hj.1.2⟩) (mem_inter.mpr ⟨hi.2.2, hj.2.2⟩))

theorem cubic {F : Family 46} (sz : Regular F) (lin : Linear F) :
    (∀ x, (leave F x).card = 3) ∧ (∀ i, (leave (pencil F) i).card = 3) := by
  have h {G : Family 46} (s : Regular G) (l : Linear G) (x : P) :
      (leave G x).card = 3 := by
    have e := decomposition s l x
    rw [regular_dual s l x] at e
    omega
  exact ⟨h sz lin, h (regular_dual sz lin) (linear_dual lin)⟩

theorem alternatives :
    IsGreatest {n | HasBlocks 46 n} 45 ∨ IsGreatest {n | HasBlocks 46 n} 46 := by
  by_cases h : HasBlocks 46 46
  · exact Or.inr ⟨h, fun _ hi => upper hi⟩
  left
  refine ⟨exists45, ?_⟩
  intro n hn
  have hle := upper hn
  have hne : n ≠ 46 := by rintro rfl; exact h hn
  omega
end Packing46
#print axioms Packing46.upper
#print axioms Packing46.regular_dual
#print axioms Packing46.linear_dual
#print axioms Packing46.cubic
#print axioms Packing46.alternatives
