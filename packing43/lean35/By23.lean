import Upgrade
import For24
import Extend
import Normalize

/- Jasonodomjr2 with ChatGPT. A family of 34 would contain a projection
   on 23 rows with at most eleven disjoint pairs. -/
namespace Packing43
namespace Upgrade
namespace ThirtyFour
open Finset

abbrev Idx := Fin 34
variable (B : Idx → Finset Pt)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (cap : ∀ x, (pen B x).card ≤ 6)

def g (i : Idx) := (univ.filter fun k => (B i ∩ B k).card = 0).card
def leave (S : Finset Idx) := ∑ i ∈ S, (S.filter fun k => (B i ∩ B k).card = 0).card
def q (x : Pt) := ∑ i ∈ pen B x, g B i

private theorem commonPointPositive {i j : Idx} {y : Pt} (hi : y ∈ B i) (hj : y ∈ B j) :
    0 < (B i ∩ B j).card :=
  card_pos.mpr ⟨y, mem_inter.mpr ⟨hi, hj⟩⟩

/- A block meets itself in seven points, and contributes one for every
other meeting block. The 40 terms count all 34 blocks and six repeats. -/
include size linear in
theorem blockDegreeTotal (i : Fin 34) :
    (∑ x ∈ B i, (pen B x).card) + g B i = 40 := by
  have h := weightedIncidences (B i) univ B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h
  have e : (∑ j : Fin 34, ((B i ∩ B j).card +
      if (B i ∩ B j).card = 0 then 1 else 0)) = ∑ j : Fin 34, (1 + if j = i then 6 else 0) := by
    refine sum_congr rfl ?_
    intro j _
    by_cases hij : i = j
    · subst j
      simp [size]
    · have := linear i j hij
      rw [ite_eq_right (Ne.symm hij)]
      split <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter] at e
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_fin, sum_ite_eq',
    mem_univ, ite_true] at e
  unfold pen g
  rw [h]
  exact e

include size linear in
theorem degreeSquareTotal :
    (∑ x, (pen B x).card * (pen B x).card) +
    (∑ i, g B i) = 1360 := by
  have w := weightedIncidences (univ : Finset (Fin 34)) univ (pen B)
      (fun x => (pen B x).card)
  have dual (i : Fin 34) : (univ.filter fun x => i ∈ pen B x) = B i := by
    ext x
    simp [pen]
  simp only [univ_inter, dual] at w
  rw [← w, ← sum_add_distrib]
  simp only [blockDegreeTotal B size linear, sum_const, nsmul_eq_mul, Nat.cast_id, card_fin]
  decide

/- Count ordered disjoint pairs with the first index in S and the second in T. -/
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

theorem leave_mono {S T : Finset Idx} (h : S ⊆ T) : leave B S ≤ leave B T := by
  unfold leave
  refine le_trans (sum_le_sum (s := S) (g := fun i =>
    (T.filter fun k => (B i ∩ B k).card = 0).card) ?_) ?_
  · exact fun _ _ => card_le_card (filter_subset_filter _ h)
  · exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

include size in
theorem leave_erase {S : Finset Idx} {i : Idx} (hi : i ∈ S) :
    leave B (S.erase i) + 2 * (S.filter fun k => (B i ∩ B k).card = 0).card =
      leave B S := by
  let W (u v : Idx) : ℕ := if (B u ∩ B v).card = 0 then 1 else 0
  have row (u : Idx) : (∑ v ∈ S.erase i, W u v) + W i u = ∑ v ∈ S, W u v := by
    have symm : W i u = W u i := by simp [W, inter_comm (B i)]
    rw [symm, sum_erase_add _ _ hi]
  have col : (∑ u ∈ S.erase i, W i u) = ∑ u ∈ S, W i u := by
    have hz : W i i = 0 := by unfold W; rw [inter_self, size]; decide
    simpa only [hz, Nat.add_zero] using sum_erase_add S (W i) hi
  have h := sum_congr (s₁ := S.erase i) rfl (fun u _ => row u)
  rw [sum_add_distrib, col] at h
  simp only [leave, card_filter, two_mul]
  rw [← Nat.add_assoc, h, sum_erase_add _ _ hi]




def z (x : Pt) := 5 - (pen B x).card
def charge (i : Idx) := ∑ x ∈ B i, z B x

include size linear cap in
theorem gSmall : (∑ i, g B i) + 2 * (∑ x, z B x) ≤ 32 := by
  have lo : ∑ x, (11 * (pen B x).card + 2 * z B x) ≤
      ∑ x, ((pen B x).card * (pen B x).card + 30) := by
    have all : ∀ d : Fin 7, 11 * d.val + 2 * (5 - d.val) ≤ d.val * d.val + 30 := by decide
    exact sum_le_sum fun x _ => all ⟨_,Nat.lt_succ_of_le (cap x)⟩
  rw [sum_add_distrib,← mul_sum,← mul_sum,icount B size,sum_add_distrib,sum_const,
    card_fin,nsmul_eq_mul,Nat.cast_id] at lo
  have := degreeSquareTotal B size linear
  omega

include size cap in
theorem goodMany : 23 ≤ (good B).card := by
  have bd : ∀ x ∈ (univ : Finset Pt), (pen B x).card ≤
      5 + if (pen B x).card = 6 then 1 else 0 := by
    intro x _
    have := cap x
    split <;> omega
  have h := sum_le_sum bd
  rw [icount B size,sum_add_distrib,sum_const,card_fin,nsmul_eq_mul,Nat.cast_id,← card_filter] at h
  unfold good; omega

theorem chargeSum : (∑ i, charge B i) ≤ 4 * ∑ x, z B x := by
  have eq := weightedIncidences (univ : Finset Idx) univ (pen B) (z B)
  have dual (i : Idx) : (univ.filter fun x => i ∈ pen B x) = B i := by ext x; simp [pen]
  simp only [univ_inter,dual] at eq
  unfold charge
  rw [eq,mul_sum]
  refine sum_le_sum ?_
  intro x _
  by_cases h : 5 ≤ (pen B x).card
  · simp [z,Nat.sub_eq_zero_of_le h]
  exact Nat.mul_le_mul_right _ (by omega)

include size linear cap in
theorem localPrice (i : Idx) :
    (good B ∩ B i).card * g B i ≤ 4 * g B i + 2 * charge B i := by
  have eq : (∑ x ∈ B i, ((pen B x).card + z B x)) =
      ∑ x ∈ B i, (5 + if (pen B x).card = 6 then 1 else 0) := by
    refine sum_congr rfl ?_
    intro x _
    have := cap x
    unfold z
    split <;> omega
  have goodEq : (B i).filter (fun x => (pen B x).card = 6) = good B ∩ B i := by
    ext x; simp [good,and_comm]
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,size,← card_filter,goodEq] at eq
  have t := blockDegreeTotal B size linear i
  have sum : ∑ _x ∈ good B ∩ B i, 6 ≤ ∑ x ∈ B i, (pen B x).card := by
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (inter_subset_right (s₁ := good B)))
    intro x hx
    exact le_of_eq (mem_filter.mp (mem_inter.mp hx).1).2.symm
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at sum
  unfold charge
  by_cases l : (good B ∩ B i).card ≤ 4
  · exact le_trans (Nat.mul_le_mul_right _ l) (Nat.le_add_right _ _)
  have bound := Nat.mul_le_mul_right (g B i) (by omega : (good B ∩ B i).card ≤ 6)
  omega

include size linear cap in
theorem cheap : ∃ x ∈ good B, q B x ≤ 5 := by
  by_contra bad
  have lo : ∑ _x ∈ good B, 6 ≤ ∑ x ∈ good B, q B x := by
    refine sum_le_sum ?_
    intro x hx
    by_contra hi
    exact bad ⟨x,hx,by omega⟩
  have eq : (∑ x ∈ good B, q B x) = ∑ i, (good B ∩ B i).card * g B i :=
    weightedIncidences (good B) univ B (g B)
  have hi := sum_le_sum (s := univ) fun i _ => localPrice B size linear cap i
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,eq] at lo
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hi
  have many := goodMany B size cap
  have few := gSmall B size linear cap
  have zc := chargeSum B
  omega

include size in
theorem trim (S : Finset Idx) (large : 23 ≤ S.card)
    (bd : leave B S + 24 ≤ 2 * S.card) :
    ∃ U ⊆ S, U.card = 23 ∧ leave B U ≤ 22 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S.card = 23
    · exact ⟨S,Subset.rfl,e,by omega⟩
    let d (i : Idx) := (S.filter fun k => (B i ∩ B k).card = 0).card
    obtain ⟨i,hi,b⟩ := exists_max_image S d (card_pos.mp (by omega))
    have m : leave B S ≤ S.card * d i := by
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using! sum_le_sum b
    have h : leave B (S.erase i) + 2 * d i = leave B S := leave_erase B size hi
    have c := card_erase_of_mem hi
    have t : leave B (S.erase i) + 24 ≤ 2 * (S.erase i).card := by
      by_cases z : d i = 0
      · rw [z,mul_zero] at m; omega
      omega
    obtain ⟨U,u,n,f⟩ := ih _ (erase_ssubset hi) (by omega) t
    exact ⟨U,u.trans (erase_subset _ _),n,f⟩

def lost (x : Pt) (i : Idx) := ((pen B x).filter fun k => (B i ∩ B k).card = 0).card
def pool (x : Pt) := (univ \ pen B x).filter fun i => lost B x i = 0

include size linear cap in
theorem select (x : Pt) (hx : x ∈ good B) (small : q B x ≤ 5) :
    ∃ U ⊆ pool B x, U.card = 23 ∧ leave B U ≤ 22 := by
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
  exact trim B size _ (by omega) (by omega)

include size linear cap in
theorem obstruction (test : lemmaA) : False := by
  obtain ⟨x,hx,sm⟩ := cheap B size linear cap
  obtain ⟨U,sub,n,e⟩ := select B size linear cap x hx sm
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
  have ns : S.card = 23 := by rw [← u,card_image_of_injective _ inj] at n; exact n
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
  have t := test A S x sza lina ns
    (arrayAtSubset A S x (arrayAtKept A sza lina x xa) keep)
  omega

include size linear cap in
theorem tightPrice (extra : (∑ x, z B x) ≤ 2) (i : Idx) :
    (good B ∩ B i).card * g B i ≤ 4 * g B i + charge B i := by
  have eq : (∑ x ∈ B i, ((pen B x).card + z B x)) =
      ∑ x ∈ B i, (5 + if (pen B x).card = 6 then 1 else 0) := by
    refine sum_congr rfl ?_
    intro x _
    have := cap x
    unfold z
    split <;> omega
  have goodEq : (B i).filter (fun x => (pen B x).card = 6) = good B ∩ B i := by
    ext x; simp [good,and_comm]
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,size,← card_filter,goodEq] at eq
  have t := blockDegreeTotal B size linear i
  have sum : ∑ _x ∈ good B ∩ B i, 6 ≤ ∑ x ∈ B i, (pen B x).card := by
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (inter_subset_right (s₁ := good B)))
    intro x hx
    exact le_of_eq (mem_filter.mp (mem_inter.mp hx).1).2.symm
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at sum
  unfold charge
  by_cases l : (good B ∩ B i).card ≤ 4
  · exact le_trans (Nat.mul_le_mul_right _ l) (Nat.le_add_right _ _)
  have u := (sum_le_sum_of_subset (f := z B) (subset_univ (B i))).trans extra
  by_cases e : (good B ∩ B i).card = 5
  · rw [e]; omega
  have h : (good B ∩ B i).card = 6 := by omega
  rw [h]; omega

include size cap in
theorem regCount :
    (good B).card = 23 + ∑ x, z B x := by
  have eq : (∑ x, ((pen B x).card + z B x)) =
      ∑ x, (5 + if (pen B x).card = 6 then 1 else 0) := by
    refine sum_congr rfl ?_
    intro x _
    have := cap x
    unfold z
    split <;> omega
  rw [sum_add_distrib,icount B size,sum_add_distrib,sum_const,nsmul_eq_mul,
    Nat.cast_id,card_fin,← card_filter] at eq
  unfold good; omega

include size linear cap in
theorem cheap4 (excess : 2 ≤ ∑ x, z B x) : ∃ x ∈ good B, q B x ≤ 4 := by
  by_contra bad
  have lo : ∑ _x ∈ good B, 5 ≤ ∑ x ∈ good B, q B x := by
    refine sum_le_sum ?_
    intro x hx
    by_contra hi
    exact bad ⟨x,hx,by omega⟩
  have eq : (∑ x ∈ good B, q B x) = ∑ i, (good B ∩ B i).card * g B i :=
    weightedIncidences (good B) univ B (g B)
  have hi := sum_le_sum (s := univ) fun i _ => localPrice B size linear cap i
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,eq] at lo
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hi
  have many := regCount B size cap
  have few := gSmall B size linear cap
  have zc := chargeSum B
  by_cases sm : (∑ x, z B x) ≤ 2
  · have sharp := sum_le_sum (s := univ) fun i _ => tightPrice B size linear cap sm i
    rw [sum_add_distrib,← mul_sum] at sharp
    omega
  omega

include size in
theorem trim24 (S : Finset Idx) (large : 24 ≤ S.card)
    (bd : leave B S + 28 ≤ 2 * S.card) :
    ∃ U ⊆ S, U.card = 24 ∧ leave B U ≤ 20 := by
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
    have t : leave B (S.erase i) + 28 ≤ 2 * (S.erase i).card := by
      by_cases z : d i = 0
      · rw [z,mul_zero] at m; omega
      omega
    obtain ⟨U,u,n,f⟩ := ih _ (erase_ssubset hi) (by omega) t
    exact ⟨U,u.trans (erase_subset _ _),n,f⟩

include size linear cap in
theorem select24 (excess : 2 ≤ ∑ x, z B x) (x : Pt) (hx : x ∈ good B) (small : q B x ≤ 4) :
    ∃ U ⊆ pool B x, U.card = 24 ∧ leave B U ≤ 20 := by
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
  exact trim24 B size _ (by omega) (by omega)

include size linear cap in
theorem excessLimit (test : NoTwentyFour) : (∑ x, z B x) ≤ 1 := by
  by_contra bad
  have big : 2 ≤ ∑ x, z B x := by omega
  obtain ⟨x,hx,sm⟩ := cheap4 B size linear cap big
  obtain ⟨U,sub,n,e⟩ := select24 B size linear cap big x hx sm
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

theorem upper33_of_lemmaA (cap : Cap33) (test : lemmaA) : ¬ HasBlocks 34 := by
  rintro ⟨B,sz,lin⟩
  exact Upgrade.ThirtyFour.obstruction B sz lin (Upgrade.capTransfer B sz lin cap (by decide)) test

theorem upper33_of_search (run : Normal.SearchA) : ¬ HasBlocks 34 := by
  have ha := Normal.fromSearchA Normal.canEncode run
  exact upper33_of_lemmaA (fun B sz lin => pointDegreeSix B sz lin ha) ha

end Packing43
#print axioms Packing43.upper33_of_lemmaA
