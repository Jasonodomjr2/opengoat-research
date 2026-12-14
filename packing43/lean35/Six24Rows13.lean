import SeedSix24Big

/- Jasonodomjr2 with ChatGPT.
   On 24 rows with six constant marks, the other 18 tails are permutations.
   Four of them lie in one first-symbol class. -/
namespace Packing43.Seeds
open Finset Normal

variable {a : Table} {S : Finset Ix} (norm : Normalized a S)

include norm in
private theorem labelBudget13 (U : Finset Ix) (sub : U ⊆ S) (budget : leave a S ≤ 26) :
    ∃ g : Tail → Fin 6,
      (∀ w ∈ tails a U, ∀ v ∈ tails a U, w ≠ v → g w = g v → overlap w v = 0) ∧
      misses24 (tails a U) ≤ 26 +
        ∑ w ∈ tails a U, (((tails a U).filter fun v => g w = g v).card - 1) := by
  have inj := (tailInjective norm).mono (show (U : Set Ix) ⊆ S from sub)
  let f : ↥U → Tail := fun i => tail (a i.val)
  have fi : Function.Injective f := fun i j ne => Subtype.ext (inj i.property j.property ne)
  let g := Function.extend f (fun i => a i.val 0) (fun _ => 0)
  have eq (i : Ix) (hi : i ∈ U) : g (tail (a i)) = a i 0 :=
    fi.extend_apply (fun i => a i.val 0) _ ⟨i, hi⟩
  refine ⟨g, ?_, ?_⟩
  · intro w hw v hv ne same
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    rw [eq i hi, eq k hk] at same
    have t := norm.sparse i (sub hi) k (sub hk) (fun e => ne (e ▸ rfl))
    rw [agreementSplit, ite_eq_left same] at t
    omega
  · have single (i : Ix) (hi : i ∈ U) :
        ((tails a U).filter fun v => overlap (tail (a i)) v = 0).card ≤
          rowMiss a S i + (((tails a U).filter fun v => g (tail (a i)) = g v).card - 1) := by
      let F := U.filter fun k => g (tail (a i)) = g (tail (a k))
      let Z := S.filter fun k => agreements (a i) (a k) = 0
      have fi : i ∈ F := mem_filter.mpr ⟨hi, rfl⟩
      have below : (U.filter fun k => overlap (tail (a i)) (tail (a k)) = 0) ⊆
          Z ∪ F.erase i := by
        intro k hk
        obtain ⟨kt,m⟩ := mem_filter.mp hk
        by_cases ik : a i 0 = a k 0
        · have ne : k ≠ i := by rintro rfl; simp [overlap] at m
          exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_filter.mpr
            ⟨kt,by rw [eq i hi, eq k kt, ik]⟩⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨sub kt,by rw [agreementSplit,m,ite_eq_right ik]⟩)
      rw [tails, filter_image, filter_image,
        card_image_of_injOn (inj.mono (show _ from filter_subset _ _)),
        card_image_of_injOn (inj.mono (show _ from filter_subset _ _))]
      have r := (card_le_card below).trans (card_union_le Z (F.erase i))
      rw [card_erase_of_mem fi] at r
      exact r
    have total : (∑ i ∈ U, rowMiss a S i) ≤ 26 :=
      le_trans (sum_le_sum_of_subset sub) budget
    have r := sum_le_sum single
    rw [sum_add_distrib] at r
    unfold misses24 tails
    rw [sum_image inj, sum_image inj]
    exact r.trans (Nat.add_le_add_right total _)

include norm in
theorem sixRows24Big (rows : S.card = 24) (count : (markSet a S).card = 6)
    (budget : leave a S ≤ 26) : ∃ D T, SeedSix24Big D T := by
  let U := S \ markSet a S
  have um : U ⊆ S := sdiff_subset
  have u18 : U.card = 18 := by
    unfold U
    rw [card_sdiff_of_subset (show markSet a S ⊆ S from filter_subset _ _), rows, count]
  let P := univ.erase (0 : Fin 6)
  have p : P.card = 5 := by unfold P; rw [card_erase_of_mem (mem_univ _), card_fin]
  have groups : U.card = ∑ z ∈ P, (U.filter fun i => a i 0 = z).card := by
    apply card_eq_sum_card_fiberwise (f := fun i => a i 0)
    intro i hi
    obtain ⟨m, n⟩ := mem_sdiff.mp hi
    exact mem_erase.mpr ⟨fun e => n (mem_filter.mpr ⟨m, e⟩), mem_univ _⟩
  have large : ∃ z, 4 ≤ (U.filter fun i => a i 0 = z).card := by
    by_contra bad
    have bound : (∑ z ∈ P, (U.filter fun i => a i 0 = z).card) ≤ ∑ _z ∈ P, (3 : ℕ) := by
      apply sum_le_sum
      intro z _
      have : ¬ 4 ≤ (U.filter fun i => a i 0 = z).card := fun c => bad ⟨z, c⟩
      omega
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, p] at bound
    omega
  obtain ⟨z, hz⟩ := large
  obtain ⟨D, _, sub, n⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hz
  have du : D ⊆ U := sub.trans (filter_subset _ _)
  let T := U \ D
  have ds : D ⊆ S := du.trans um
  have ts : T ⊆ S := sdiff_subset.trans um
  have dinj := (tailInjective norm).mono (show (D : Set Ix) ⊆ S from ds)
  have tinj := (tailInjective norm).mono (show (T : Set Ix) ⊆ S from ts)
  have join : tails a D ∪ tails a T = tails a U := by
    unfold tails T
    rw [← image_union, union_comm, sdiff_union_of_subset du]
  refine ⟨tails a D, tails a T, (card_image_of_injOn dinj).trans n,
    (card_image_of_injOn tinj).trans ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold T
    rw [card_sdiff_of_subset du, n, u18]
  · apply disjoint_left.mpr
    intro w hw ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    obtain ⟨k, hk, e⟩ := mem_image.mp ht
    have eq : k = i := tailInjective norm (ts hk) (ds hi) e
    exact (mem_sdiff.mp hk).2 (eq ▸ hi)
  · rw [join]
    intro w hw c d eq
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    exact .inl ((norm.distinct i hi c d eq).resolve_right (fun t => by omega))
  · rw [join]
    intro w hw v hv ne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    have h := norm.sparse i (um hi) k (um hk) (fun e => ne (e ▸ rfl))
    rw [agreementSplit] at h
    omega
  · intro w hw v hv ne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    have eq := (mem_filter.mp (sub hi)).2.trans (mem_filter.mp (sub hk)).2.symm
    have h := norm.sparse i (ds hi) k (ds hk) (fun e => ne (e ▸ rfl))
    rw [agreementSplit, ite_eq_left eq] at h
    omega
  · rw [join]
    exact labelBudget13 norm U um budget

end Packing43.Seeds
