import Mathlib.Tactic.FinCases
import RunCore
import SparseCost
import SparsePrune

namespace Packing43.Run
open Finset Seeds Sparse

theorem agr_eq (w v : T) : agr w v = Seeds.overlap w v := by
  rw [overlap, card_filter, show (univ : Finset (Fin 6)) = {0,1,2,3,4,5} by decide]
  simp [agr, add_assoc, -Finset.sum_boole]

theorem key_inj : Function.Injective key := by
  intro w v eq
  unfold key at eq
  funext i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> apply Fin.ext <;> omega

theorem all_vals (i : Fin 6) : i ∈ vals := by fin_cases i <;> decide
theorem mem_rows (w : T) : w ∈ allRows := by
  simp only [allRows, List.mem_flatMap, List.mem_map]
  exact ⟨w 0,all_vals _,w 1,all_vals _,w 2,all_vals _,w 3,all_vals _,w 4,all_vals _,w 5,
    all_vals _,by funext i; fin_cases i <;> rfl⟩

theorem mem_perms (w : T) (inj : Function.Injective w) : w ∈ perms := by
  refine List.mem_filter.mpr ⟨mem_rows w,?_⟩
  simp only [List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  exact fun i _ j _ => or_iff_not_imp_left.mpr (fun e => inj (not_not.mp e))

theorem mem_extras (w : T) (good : valid true w) (z : zeroes w = 2) : w ∈ extras := by
  refine List.mem_filter.mpr ⟨mem_rows w,?_⟩
  simp only [Bool.and_eq_true, List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · have ee : ((vals.filter (fun i => w i == 0)).toFinset) = univ.filter (fun i => w i = 0) :=
      by ext i; simp [all_vals]
    rw [← List.toFinset_card_of_nodup ((show vals.Nodup by decide).filter _),ee]
    exact z
  · intro i _ j _
    by_cases e : w i = w j
    · rcases good i j e with h|h
      · exact .inl (.inr h)
      · exact .inr h.1
    · exact .inl (.inl e)
end Packing43.Run
