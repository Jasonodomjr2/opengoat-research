import PureDefs
import SparsePrune

/- Jasonodomjr2 with ChatGPT. Extract a full first-symbol class at low
   cost. For 15 rows the key strict inequality is 5*15 > 5*10 + 2*12.
   For 16 rows, deleting a row of cost at least two gives 15 rows. -/
namespace Packing43.Sparse
open Finset Seeds

namespace PureChoice

variable {U : Finset Tail} {g : Tail → Fin 6}

def part (U : Finset Tail) (g : Tail → Fin 6) (z : Fin 6) :=
  U.filter fun w => g w = z

def charge (U : Finset Tail) (g : Tail → Fin 6) (z : Fin 6) :=
  ∑ w ∈ part U g z, misses U g w

theorem partSub (U : Finset Tail) (g : Tail → Fin 6) (z : Fin 6) :
    part U g z ⊆ U := filter_subset _ _

theorem within (U : Finset Tail) (g : Tail → Fin 6) (z : Fin 6) :
    price (part U g z) g = 0 := by
  unfold price
  refine sum_eq_zero fun w hw => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro v hv
  obtain ⟨hv,h⟩ := mem_filter.mp hv
  have same := (mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm
  rw [score, ite_eq_left same] at h
  omega

theorem across (U : Finset Tail) (g : Tail → Fin 6) (z : Fin 6)
    (w : Tail) (hw : w ∈ U \ part U g z) :
    misses (part U g z) g w = tailMiss (part U g z) w := by
  unfold misses tailMiss
  refine congrArg Finset.card (filter_congr fun v hv => ?_)
  have ne : g w ≠ g v := fun h =>
    (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,h.trans (mem_filter.mp hv).2⟩)
  rw [score, ite_eq_right ne, add_zero]

theorem chargeEq (U : Finset Tail) (g : Tail → Fin 6) (z : Fin 6) :
    charge U g z = ∑ w ∈ U \ part U g z, misses (part U g z) g w := by
  unfold charge
  rw [crossSwap]
  have eq := sum_union (disjoint_sdiff (s := part U g z) (t := U))
    (f := misses (part U g z) g)
  rw [union_sdiff_of_subset (partSub U g z)] at eq
  have h := within U g z
  unfold price at h
  rwa [h, zero_add] at eq

theorem priceEq (U : Finset Tail) (g : Tail → Fin 6) (z : Fin 6) :
    price U g = 2 * charge U g z + price (U \ part U g z) g := by
  have p := joinPrice (disjoint_sdiff (s := part U g z) (t := U)) g
  rwa [union_sdiff_of_subset (partSub U g z), within, zero_add, ← chargeEq] at p

theorem extract (lab : Labeled U g) (perm : ∀ w ∈ U, Function.Injective w)
    {n b c : ℕ} (sz : U.card = n) (bound : price U g ≤ 2*b)
    (z : Fin 6) (low : charge U g z ≤ c) :
    Pure (part U g z) (U \ part U g z) n b c := by
  have eq := union_sdiff_of_subset (partSub U g z)
  have cross : (∑ w ∈ U \ part U g z, tailMiss (part U g z) w) = charge U g z := by
    rw [chargeEq]
    exact sum_congr rfl fun w hw => (across U g z w hw).symm
  refine ⟨disjoint_sdiff, ?_, by rwa [eq], ?_, ?_, cross.le.trans low, g, ?_, ?_⟩
  · rw [← card_union_of_disjoint disjoint_sdiff, eq, sz]
  · intro w hw v hv ne
    exact disjointTails lab (mem_filter.mp hw).1 (mem_filter.mp hv).1 ne
      ((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm)
  · rw [eq]
    intro w hw v hv ne
    exact (Nat.le_add_right _ _).trans (lab.sparse _ hw _ hv ne)
  · exact ⟨fun w hw => lab.labels w (mem_sdiff.mp hw).1, fun w hw v hv =>
      lab.sparse w (mem_sdiff.mp hw).1 v (mem_sdiff.mp hv).1⟩
  · rw [cross, ← priceEq]
    exact bound


theorem fifteen (lab : Labeled U g) (perm : ∀ w ∈ U, Function.Injective w)
    (sz : U.card = 15) (bound : price U g ≤ 12) :
    ∃ D T : Finset Tail, 3 ≤ D.card ∧ D.card ≤ 6 ∧ PureCase D T := by
  let L := univ.erase (0 : Fin 6)
  have reaches : ∀ w ∈ U, g w ∈ L :=
    fun w hw => mem_erase.mpr ⟨lab.labels w hw,mem_univ _⟩
  have sizes : (∑ z ∈ L, (part U g z).card) = U.card :=
    (card_eq_sum_card_fiberwise (f := g) (s := U) (t := L) (fun _ h => reaches _ h)).symm
  have charges : (∑ z ∈ L, charge U g z) = price U g :=
    sum_fiberwise_of_maps_to reaches (misses U g)
  have existsLow : ∃ z ∈ L, 10 + 2 * charge U g z < 5 * (part U g z).card := by
    by_contra bad
    have cost : ∀ z ∈ L, 5 * (part U g z).card ≤ 10 + 2 * charge U g z :=
      fun z hz => not_lt.mp fun lt => bad ⟨z,hz,lt⟩
    have h := sum_le_sum cost
    rw [← mul_sum, sizes, sz, sum_add_distrib, sum_const, ← mul_sum, charges,
      show L.card = 5 by decide, nsmul_eq_mul, Nat.cast_id] at h
    omega
  obtain ⟨z,_,lt⟩ := existsLow
  have atMostSix : charge U g z ≤ 6 := by
    have := priceEq U g z
    omega
  have low : charge U g z ≤ pureCut (part U g z).card := by
    unfold pureCut
    split_ifs <;> omega
  exact ⟨part U g z,_,by omega,capacity lab z,.inl (extract lab perm sz bound z low)⟩

theorem sixteen (lab : Labeled U g) (perm : ∀ w ∈ U, Function.Injective w)
    (sz : U.card = 16) (bound : price U g ≤ 16) :
    ∃ D T : Finset Tail, 3 ≤ D.card ∧ D.card ≤ 6 ∧ PureCase D T := by
  by_cases high : ∃ w ∈ U, 2 ≤ misses U g w
  · obtain ⟨w,hw,two⟩ := high
    have dis : Disjoint (U.erase w) {w} := by simp
    have eq : U.erase w ∪ {w} = U := by rw [union_singleton, insert_erase hw]
    have su := joinPrice dis g
    rw [eq, sum_singleton] at su
    have mi := joinMisses dis g w
    rw [eq] at mi
    have self : misses {w} g w = 0 := by simp [misses,score]
    apply fifteen (U := U.erase w) (g := g)
    · exact ⟨fun v hv => lab.labels v (mem_erase.mp hv).2, fun v hv u hu =>
        lab.sparse v (mem_erase.mp hv).2 u (mem_erase.mp hu).2⟩
    · exact fun v hv => perm v (mem_erase.mp hv).2
    · rw [card_erase_of_mem hw, sz]
    · omega
  · obtain ⟨z,r⟩ := chooseRoot lab (.inl ⟨perm,.inr ⟨sz,bound⟩⟩)
    have limit := (prune r).limit
    unfold group at limit
    rw [filter_true_of_mem perm, sz] at limit
    have four : 4 ≤ (part U g z).card := by unfold part; omega
    have low : charge U g z ≤ (part U g z).card := by
      have t : ∀ w ∈ part U g z, misses U g w ≤ 1 := by
        intro w hw
        by_contra bad
        exact high ⟨w,(mem_filter.mp hw).1,by omega⟩
      simpa [charge] using sum_le_sum t
    exact ⟨_,_,by omega,capacity lab z,.inr ⟨four,extract lab perm sz bound z low⟩⟩

end PureChoice

theorem getPure {U : Finset Tail} {g : Tail → Fin 6} (lab : Labeled U g)
    (five : FiveCase U g) :
    ∃ D T : Finset Tail, 3 ≤ D.card ∧ D.card ≤ 6 ∧ PureCase D T := by
  rcases five with ⟨perm,⟨sz,bound⟩|⟨sz,bound⟩⟩
  · exact PureChoice.fifteen lab perm sz bound
  · exact PureChoice.sixteen lab perm sz bound
end Packing43.Sparse

#print axioms Packing43.Sparse.getPure

