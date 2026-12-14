import By23
import For13

/- Jasonodomjr2 with ChatGPT. Application of the 24-row bound to any equality case. -/
namespace Packing43
namespace Upgrade
namespace ThirtyFour
open Finset

variable (B : Idx → Finset Pt)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (cap : ∀ x, (pen B x).card ≤ 6)

private theorem commonPointPositive {i j : Idx} {y : Pt} (hi : y ∈ B i) (hj : y ∈ B j) :
    0 < (B i ∩ B j).card :=
  card_pos.mpr ⟨y, mem_inter.mpr ⟨hi, hj⟩⟩

private def crossPairs (S T : Finset Idx) :=
  ∑ i ∈ S, (T.filter fun k => (B i ∩ B k).card = 0).card

private theorem crossSymm (S T : Finset Idx) : crossPairs B S T = crossPairs B T S := by
  unfold crossPairs
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k _
  refine sum_congr rfl ?_
  intro i _
  rw [inter_comm]

private theorem crossSplit (S T : Finset Idx) :
    crossPairs B (univ \ T) S + crossPairs B T S = crossPairs B univ S :=
  sum_sdiff (subset_univ T)

private theorem crossPencil (x : Pt) : crossPairs B (pen B x) (pen B x) = 0 := by
  unfold crossPairs
  refine sum_eq_zero ?_
  intro i hi
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro k hk
  obtain ⟨hk, h⟩ := mem_filter.mp hk
  exact (commonPointPositive B (mem_filter.mp hi).2 (mem_filter.mp hk).2).ne' h

include size in
theorem trim13 (S : Finset Idx) (large : 24 ≤ S.card)
    (bd : leave B S + 22 ≤ 2 * S.card) :
    ∃ U ⊆ S, U.card = 24 ∧ leave B U ≤ 26 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S.card = 24
    · exact ⟨S,Subset.rfl,e,by omega⟩
    let d (i : Idx) := (S.filter fun k => (B i ∩ B k).card = 0).card
    obtain ⟨i,hi,b⟩ := exists_max_image S d (card_pos.mp (by omega))
    have m : leave B S ≤ S.card * d i := by
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using! sum_le_sum b
    have h : leave B (S.erase i) + 2 * d i = leave B S := leave_erase B size hi
    have c := card_erase_of_mem hi
    have t : leave B (S.erase i) + 22 ≤ 2 * (S.erase i).card := by
      by_cases z : d i = 0
      · rw [z,mul_zero] at m; omega
      omega
    obtain ⟨U,u,n,f⟩ := ih _ (erase_ssubset hi) (by omega) t
    exact ⟨U,u.trans (erase_subset _ _),n,f⟩


include size linear cap in
theorem poolSmall (test : No13) (x : Pt) (hx : x ∈ good B) :
    (pool B x).card ≤ 23 ∧ 5 ≤ q B x := by
  have n : (pen B x).card = 6 := (mem_filter.mp hx).2
  let T := univ \ pen B x
  have nc : T.card = 28 := by rw [card_sdiff_of_subset (subset_univ _),card_fin,n]
  have e : crossPairs B T (pen B x) = q B x := by
    have t := crossSplit B (pen B x) (pen B x)
    rw [crossPencil,add_zero,crossSymm B univ] at t
    exact t
  have keptN : 28 ≤ q B x + (pool B x).card := by
    have s : ∑ _i ∈ T, 1 ≤ ∑ i ∈ T, (lost B x i + if lost B x i = 0 then 1 else 0) := by
      refine sum_le_sum ?_
      intro i _
      split <;> omega
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,nc,sum_add_distrib,← card_filter] at s
    rw [← e]
    exact s
  have a := crossSplit B univ (pen B x)
  have b := crossSplit B T (pen B x)
  rw [crossSymm B (pen B x), e, crossSymm B univ] at b
  change crossPairs B T univ + q B x = ∑ i, g B i at a
  change leave B T + q B x = crossPairs B T univ at b
  have c := leave_mono B (show pool B x ⊆ T from filter_subset _ _)
  have d := gSmall B size linear cap

  suffices h : (pool B x).card ≤ 23 by omega
  by_contra bad
  obtain ⟨U,sub,n,e⟩ := trim13 B size (pool B x) (by omega) (by omega)
  have dx : (pen B x).card = 6 := (mem_filter.mp hx).2
  have lim : (U ∪ pen B x).card ≤ 33 := by have := card_union_le U (pen B x); omega
  obtain ⟨I,ins,_,cnt⟩ := exists_subsuperset_card_eq (subset_univ _) lim (by rw [card_fin];decide)
  let r := (equivFinOfCardEq cnt).symm
  let f : Ix → Idx := fun i => (r i).val
  let A : Blocks := fun i => B (f i)
  have inj : Function.Injective f := fun _ _ h => r.injective (Subtype.ext h)
  have sza : ∀ i, (A i).card = 7 := fun _ => size _
  have lina : ∀ i k, i ≠ k → (A i ∩ A k).card ≤ 1 :=
    fun _ _ h => linear _ _ (fun t => h (inj t))
  have onto (i : Idx) (hi : i ∈ U ∪ pen B x) : ∃ k, f k = i := by
    obtain ⟨k,hk⟩ := r.surjective ⟨i, ins hi⟩
    exact ⟨k,congrArg Subtype.val hk⟩
  have penEq : (pencil A x).image f = pen B x := by
    ext i
    constructor
    · intro m
      obtain ⟨k,hk,rfl⟩ := mem_image.mp m
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩
    intro m
    obtain ⟨k,hk⟩ := onto i (mem_union_right _ m)
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,by
      unfold A; rw [hk]; exact (mem_filter.mp m).2⟩,hk⟩
  have xa : x ∈ reg A := by
    rw [← penEq,card_image_of_injective _ inj] at dx
    exact mem_filter.mpr ⟨mem_univ _,dx⟩
  let S := univ.filter fun i => f i ∈ U
  have u : S.image f = U := by
    ext i
    constructor
    · intro m
      obtain ⟨k,hk,rfl⟩ := mem_image.mp m
      exact (mem_filter.mp hk).2
    intro m
    obtain ⟨k,hk⟩ := onto i (mem_union_left _ m)
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk.symm ▸ m⟩,hk⟩
  have ns : S.card = 24 := by rw [← u,card_image_of_injective _ inj] at n; exact n
  have keep : S ⊆ kept A x := by
    intro i hi
    obtain ⟨of',z⟩ := mem_filter.mp (sub (mem_filter.mp hi).2)
    have ofa : i ∈ off A x := mem_sdiff.mpr ⟨mem_univ _,fun m =>
      (mem_sdiff.mp of').2 (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩)⟩
    refine mem_filter.mpr ⟨ofa,?_⟩
    rw [jCount A sza lina x xa i ofa]
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro k hk
    obtain ⟨a,b⟩ := mem_filter.mp hk
    have m : f k ∈ pen B x := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2⟩
    have p : 0 < lost B x (f i) := card_pos.mpr ⟨f k,mem_filter.mpr ⟨m,b⟩⟩
    omega
  have bound : edges2 A S ≤ leave B U := by
    unfold leave
    rw [← u,sum_image inj.injOn]
    refine sum_le_sum ?_
    intro i _
    refine card_le_card_of_injOn f ?_ inj.injOn
    intro k hk
    exact mem_filter.mpr ⟨mem_image_of_mem f (mem_filter.mp hk).1,(mem_filter.mp hk).2⟩
  exact test A S x sza lina ns
    (arrayAtSubset A S x (arrayAtKept A sza lina x xa) keep) (bound.trans e)

end ThirtyFour
end Upgrade

end Packing43
#print axioms Packing43.Upgrade.ThirtyFour.poolSmall
