import BundleColumns
import BundleSeparate
import SixClique34
import For13

/- Jasonodomjr2 with ChatGPT.
   If the disjoint block pairs form a matching, every regular point
   is on a six-point clique in the uncovered-pair graph. No two such
   cliques intersect. Six of them give six columns on the 30 ordinary
   rows. The other six points give the last column. -/
namespace Packing43.Upgrade.ThirtyFour.Matching
open Finset
variable (B : Idx → Finset Pt)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (cap : ∀ x, (pen B x).card ≤ 6)
    (matchg : ∀ i, g B i ≤ 1)
    (excess : (∑ x, z B x) ≤ 1)

include size linear cap matchg excess in
theorem sixBundles : ∃ D : Finset (Finset Pt), D.card = 6 ∧ ∀ P ∈ D, Bundle B P := by
  classical
  let C := univ.filter (Bundle B)
  have many : (good B).card ≤ ∑ P ∈ C, (good B ∩ P).card := by
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := C) (t := fun P => good B ∩ P))
    intro x hx
    obtain ⟨P,xp,hp⟩ := sixClique B size linear cap matchg excess x hx
    exact mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨mem_univ _,hp⟩,mem_inter.mpr ⟨hx,xp⟩⟩
  have few : (∑ P ∈ C, (good B ∩ P).card) ≤ ∑ _P ∈ C, 4 :=
    sum_le_sum fun P hp => bundleSmall B size linear cap matchg excess P (mem_filter.mp hp).2
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at few
  rw [(equalityCase B size linear cap matchg excess).2.1] at many
  obtain ⟨D,dc,ds⟩ := exists_subset_card_eq (show 6 ≤ C.card by omega)
  exact ⟨D,ds,fun _ hp => (mem_filter.mp (dc hp)).2⟩

include size linear cap matchg excess in
theorem noMatching (test : No13) : False := by
  obtain ⟨D,hD,bundles⟩ := sixBundles B size linear cap matchg excess
  obtain ⟨e,he⟩ := hasFour B size linear cap matchg excess
  obtain ⟨col,width,hits⟩ := projectSix B size linear cap matchg excess D hD bundles
    (fun P hp Q hq => bundleDisjoint B size linear cap matchg excess P (bundles P hp) Q (bundles Q hq))
    e he (fun P hp => bundleNotFour B size linear cap matchg excess P (bundles P hp) e he)
    (fun i gi P hp => bundleMeets B size linear cap matchg excess P (bundles P hp) i gi)
  obtain ⟨U,sub,n⟩ := exists_subset_card_eq
    (show 24 ≤ (ordinary B).card by rw [ordinaryCard B size linear cap matchg excess]; decide)
  obtain ⟨I,ins,_,cnt⟩ := exists_subsuperset_card_eq (subset_univ U) (show U.card ≤ 33 by omega)
    (by rw [card_fin]; decide)
  let r := (equivFinOfCardEq cnt).symm
  let f : Ix → Idx := fun i => (r i).val
  let A : Blocks := fun i => B (f i)
  have inj : Function.Injective f := fun _ _ h => r.injective (Subtype.ext h)
  have sza : ∀ i, (A i).card = 7 := fun _ => size _
  have lina : ∀ i k, i ≠ k → (A i ∩ A k).card ≤ 1 :=
    fun _ _ h => linear _ _ (fun t => h (inj t))
  let S := univ.filter fun i => f i ∈ U
  have u : S.image f = U := by
    ext i
    constructor
    · intro m
      obtain ⟨k,hk,rfl⟩ := mem_image.mp m
      exact (mem_filter.mp hk).2
    intro m
    obtain ⟨k,hk⟩ := r.surjective ⟨i,ins m⟩
    have eq : f k = i := congrArg Subtype.val hk
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ m⟩,eq⟩
  have ns : S.card = 24 := by rw [←u,card_image_of_injective _ inj] at n; exact n
  have ord (i : Ix) (hi : i ∈ S) : f i ∈ ordinary B := sub (mem_filter.mp hi).2
  refine test A S e sza lina ns ⟨?_,col,width,?_⟩ ?_
  · intro i hi ei
    have p : f i ∈ pen B e := mem_filter.mpr ⟨mem_univ _,ei⟩
    rw [←specialRows B size linear cap matchg excess e he] at p
    exact (mem_sdiff.mp p).2 (ord i hi)
  · intro i hi
    exact hits (f i) (mem_filter.mp (ord i hi)).2
  · have lim : edges2 A S ≤ ∑ _i ∈ S, 1 := by
      refine sum_le_sum fun i hi => ?_
      apply le_trans _ (matchg (f i))
      refine card_le_card_of_injOn f ?_ inj.injOn
      exact fun k hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,ns] at lim
    omega

#print axioms noMatching
end Packing43.Upgrade.ThirtyFour.Matching
