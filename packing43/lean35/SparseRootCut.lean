import RunZero
import SearchMasks
import SymTables

/- Jasonodomjr2 with ChatGPT. A whole family of root obstructions.
   A permutation belonging to a different label needs a miss unless
   it hits every seed row once. These transversals can be checked
   directly using masks indexed by base-six words. -/
namespace Packing43.Sparse
open Finset Seeds

namespace RootCut

def one (v : Tail) := compat v &&& (allWords ^^^ derange v)

def transversalMask (E : List Tail) := allowed false &&& common one E

theorem transversalHit {E : List Tail} {w : Tail} (perm : Function.Injective w)
    (hit : ∀ v ∈ E, overlap v w = 1) :
    (transversalMask E).testBit (encode w) = true := by
  rw [transversalMask,Nat.testBit_and,Bool.and_eq_true,common_ok]
  refine ⟨allowed_ok _ (fun i j h => .inl (perm h)),?_⟩
  intro v hv
  have eq := hit v hv
  have no : (derange v).testBit (encode w) = false :=
    Bool.eq_false_iff.mpr fun z => (by omega : overlap v w ≠ 0) ((derange_ok v w).mp z)
  rw [one,Nat.testBit_and,Nat.testBit_xor,allWords_ok,no,
    (compat_ok v w).mpr eq.le]
  rfl

theorem noTransversal16 : transversalMask stage5_3_16 = 0 := by decide +kernel

variable {U : Finset Tail} {g : Tail → Fin 6} {z : Fin 6} {E : List Tail}

private theorem groupSub (U : Finset Tail) (g : Tail → Fin 6) (z : Fin 6) :
    group U g z ⊆ U.filter Function.Injective := filter_subset _ _

/-- At least six permutations lie outside the chosen label in the
    four-common-miss case. With just eleven permutations, all four
    ordinary labels carry an extra row, so a nonsingleton permutation
    class cannot occupy the common zero column. -/
theorem sixOutside (lab : Labeled U g) (four : FourCase U g) (z : Fin 6) :
    6 ≤ (U.filter Function.Injective \ group U g z).card := by
  let P := U.filter Function.Injective
  let X := U.filter fun w => ¬Function.Injective w
  let D := group U g z
  have sz : U.card = 15 := four.1
  have sum : P.card + X.card = U.card :=
    card_filter_add_card_filter_not Function.Injective
  have low : 11 ≤ P.card := four.2.1
  have cap : D.card ≤ 6 := (groupSmall U g z).trans (capacity lab z)
  rw [card_sdiff_of_subset (groupSub U g z)]
  change 6 ≤ P.card - D.card
  by_contra small
  have fourX : X.card = 4 := by omega
  have six : D.card = 6 := by omega
  obtain ⟨a,slot⟩ := Run.ZeroColumn.slots (X := X) lab four rfl
  have dis : Disjoint P X := disjoint_left.mpr fun w hp hx =>
    (mem_filter.mp hx).2 (mem_filter.mp hp).2
  have empty := slot.active P (filter_subset _ _) dis
  have inj : Set.InjOn (fun w : Tail => w a) ↑D := by
    intro w hw v hv h
    have wm := mem_filter.mp hw
    have vm := mem_filter.mp hv
    exact sameAt lab (mem_filter.mp wm.1).1 (mem_filter.mp vm.1).1
      (wm.2.trans vm.2.symm) a h
  have p : D.image (fun w => w a) ⊆ univ.erase 0 := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    refine mem_erase.mpr ⟨fun zero => ?_,mem_univ _⟩
    have positive : 0 < (Run.ZeroColumn.zeroAt (Run.ZeroColumn.repeated P g) a).card := by
      refine card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hw).1,?_⟩,zero⟩⟩
      rw [(mem_filter.mp hw).2]
      exact (by omega : 2 ≤ D.card)
    omega
  have := card_le_card p
  rw [card_image_of_injOn inj,card_erase_of_mem (mem_univ _),card_fin] at this
  omega


/-- Any subset of at most five root permutations has a common
    transversal among the exterior permutations. -/
theorem rootHasTransversal (r : Root U g z) {D : Finset Tail}
    (sub : D ⊆ group U g z) (size : D.card ≤ 5) :
    ∃ w ∈ (U.filter Function.Injective \ group U g z), ∀ v ∈ D, overlap v w = 1 := by
  let P := U.filter Function.Injective
  let A := group U g z
  let O := P \ A
  have inside : A ⊆ P := groupSub U g z
  have all : P ⊆ U := filter_subset _ _
  have du : D ⊆ U := Subset.trans sub (Subset.trans inside all)
  have out : O ⊆ U \ D := sdiff_subset_sdiff all sub
  let cost := ∑ w ∈ U \ D, misses D g w
  have join : 2 * cost ≤ price U g := by
    have p := joinPrice (disjoint_sdiff (s := D) (t := U)) g
    rw [union_sdiff_of_subset du] at p
    unfold cost
    omega
  have free : cost < O.card := by
    rcases r.problem with five|four
    · have cap : A.card ≤ 6 := (groupSmall U g z).trans (capacity r.labeled z)
      have eq : P = U := filter_true_of_mem five.1
      have count : O.card = U.card - A.card := by
        rw [show O = P \ A from rfl,card_sdiff_of_subset inside,eq]
      rcases five.2 with ⟨sz,price⟩|⟨sz,price⟩ <;> omega
    · have ct : 6 ≤ O.card := sixOutside r.labeled four z
      rcases four.2.2.2.2.2 with price|matchBound
      · omega
      have lim : cost ≤ D.card := by
        unfold cost
        rw [crossSwap]
        have le : ∀ v ∈ D, misses (U \ D) g v ≤ 1 := by
          intro v hv
          apply le_trans _ (matchBound v (du hv))
          exact card_le_card (filter_subset_filter _ sdiff_subset)
        simpa using sum_le_sum le
      omega
  have costO : (∑ w ∈ O, misses D g w) ≤ cost := sum_le_sum_of_subset out
  have witness : ∃ w ∈ O, misses D g w = 0 := by
    by_contra none
    have t : ∀ w ∈ O, 1 ≤ misses D g w :=
      fun w hw => Nat.pos_of_ne_zero (fun h => none ⟨w,hw,h⟩)
    have b : O.card ≤ ∑ w ∈ O, misses D g w := by simpa using sum_le_sum t
    omega
  obtain ⟨w,hw,zero⟩ := witness
  refine ⟨w,hw,?_⟩
  intro v hv
  have wp : w ∈ P := (mem_sdiff.mp hw).1
  have diff : g v ≠ g w := by
    intro eq
    exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨wp,eq.symm.trans (mem_filter.mp (sub hv)).2⟩)
  have upper := r.labeled.sparse _ (du hv) _ (all wp) (fun e => diff (congrArg g e))
  have hit : score g w v ≠ 0 :=
    fun h => (card_ne_zero.mpr ⟨v,mem_filter.mpr ⟨hv,h⟩⟩) zero
  rw [symmetricScore,score,ite_eq_right diff] at hit
  rw [score,ite_eq_right diff] at upper
  omega

theorem obstruction (r : Root U g z) (sub : E.toFinset ⊆ group U g z)
    (size : E.toFinset.card ≤ 5) (zero : transversalMask E = 0) : False := by
  obtain ⟨w,hw,hit⟩ := rootHasTransversal r sub size
  have t := transversalHit (E := E) (w := w) (mem_filter.mp (mem_sdiff.mp hw).1).2
    (fun v hv => hit v (List.mem_toFinset.mpr hv))
  rw [zero] at t
  simp at t

theorem noRoot16 (r : Root U g z)
    (sub : stage5_3_16.toFinset ⊆ group U g z) : False := by
  exact obstruction r sub ((List.toFinset_card_le stage5_3_16).trans (by decide)) noTransversal16

end RootCut
end Packing43.Sparse
#print axioms Packing43.Sparse.RootCut.rootHasTransversal
#print axioms Packing43.Sparse.RootCut.noRoot16

