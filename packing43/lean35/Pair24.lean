import Defs24

/- Jasonodomjr2 with ChatGPT. On 24 rows, if all classes have at
   most five rows and the leave has at most ten edges, a column has
   two five-row classes. The remaining 14 rows obey the seed budget. -/
namespace Packing43
open Finset

namespace Moments

theorem pairOn24 (a : Membership 24) (seven : ∀ i, ∑ c, a c i = 7)
    (col : Fin 42 → Fin 7)
    (width : ∀ j, (column col j).card = 6)
    (cover : ∀ j i, ∑ c ∈ column col j, a c i = 1)
    (budget : total a ≤ 20) (cap : ∀ c, size a c ≤ 5) :
    ∃ c d, c ≠ d ∧ col c = col d ∧ size a c = 5 ∧ size a d = 5 := by
  by_contra bad
  have bound (j : Fin 7) : (∑ c ∈ column col j, deficit a c ^ 2) ≤ 2 := by
    let C := column col j
    have one : (C.filter fun c => size a c = 5).card ≤ 1 := by
      apply card_le_one.mpr
      intro c hc d hd
      obtain ⟨cc,cs⟩ := mem_filter.mp hc
      obtain ⟨dc,ds⟩ := mem_filter.mp hd
      by_contra ne
      exact bad ⟨c,d,ne,(mem_filter.mp cc).2.trans (mem_filter.mp dc).2.symm,cs,ds⟩
    have sd : (∑ c ∈ C, deficit a c) = 0 := by
      unfold deficit size C
      rw [sum_sub_distrib,sum_comm (s:=column col j) (t:=univ)]
      norm_num [cover,width]
    have f : (∑ c ∈ C, five a c) = ((C.filter fun c => size a c = 5).card : ℤ) := by
      unfold five
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      simp
    let v := fun c => deficit a c + five a c
    have sqB := nonnegativeSquares C v (by
      intro c _
      have := cap c
      unfold v deficit five
      split <;> omega)
    have eq (c : Fin 42) : deficit a c ^ 2 = v c ^ 2 + five a c := by
      unfold v deficit five
      by_cases h : size a c = 5
      · norm_num [h]
      · simp [h]
    have vs : (∑ c ∈ C, v c) = ∑ c ∈ C, five a c := by
      unfold v
      rw [sum_add_distrib,sd,zero_add]
    rw [vs] at sqB
    change (∑ c ∈ C, deficit a c ^ 2) ≤ 2
    simp_rw [eq]
    rw [sum_add_distrib]
    have cases : (∑ c ∈ C, five a c) = 0 ∨ (∑ c ∈ C, five a c) = 1 := by omega
    rcases cases with e | e <;> rw [e] at sqB ⊢ <;> norm_num at sqB ⊢ <;> omega
  have t : (∑ j, ∑ c ∈ column col j, deficit a c ^ 2) ≤ ∑ _j : Fin 7, (2 : ℤ) :=
    sum_le_sum fun j _ => bound j
  rw [sumColumns,deficitSquares24 a seven,sum_const,card_fin] at t
  norm_num at t
  omega

end Moments

open Moments in
theorem pair24 (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (S : Finset Ix) (x : Pt) (col : Pt → Fin 7)
    (avoid : ∀ i ∈ S, x ∉ B i)
    (width : ∀ c, (univ.filter fun z => z ≠ x ∧ col z = c).card = 6)
    (cover : ∀ i ∈ S, ∀ c, ((B i).filter fun z => col z = c).card = 1)
    (rows : S.card = 24) (budget : edges2 B S ≤ 20)
    (noSix : ∀ y, (cls B S y).card ≤ 5) :
    ∃ y z, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ col y = col z ∧
      (cls B S y).card = 5 ∧ (cls B S z).card = 5 := by
  have count : (univ.erase x).card = 42 := by rw [card_erase_of_mem (mem_univ _),card_fin]
  let e := (equivFinOfCardEq count).symm
  let r := (equivFinOfCardEq rows).symm
  have few : total (tableOf B e r) ≤ 20 := by
    rw [tableTotal B e r avoid size linear]
    omega
  have cap (c : Fin 42) : Moments.size (tableOf B e r) c ≤ 5 := by
    rw [classSize]
    have := noSix (e c).val
    omega
  obtain ⟨c,d,ne,same,hc,hd⟩ := pairOn24 (tableOf B e r)
    (rowOnes B e r avoid size) (fun j => col (e j).val)
    (columnWidth e col width) (columnCover B e r avoid col cover) few cap
  refine ⟨(e c).val,(e d).val,(mem_erase.mp (e c).property).1,
    (mem_erase.mp (e d).property).1,fun h => ne (e.injective (Subtype.ext h)),same,?_⟩
  rw [classSize] at hc hd
  omega


namespace Seeds
open Normal

variable {a : Table} {S : Finset Ix} (norm : Normalized a S)

theorem rowMissUnion (a : Table) (D E : Finset Ix) (sep : Disjoint D E) (i : Ix) :
    rowMiss a (D ∪ E) i = rowMiss a D i + rowMiss a E i := by
  unfold rowMiss
  rw [filter_union,card_union_of_disjoint
    (Disjoint.mono (filter_subset _ _) (filter_subset _ _) sep)]

theorem rowBudget24 (a : Table) (S U T : Finset Ix) (sep : Disjoint U T) (eq : U ∪ T = S)
    (budget : leave a S ≤ 20) :
    2 * (∑ i ∈ T, rowMiss a U i) + (∑ i ∈ T, rowMiss a T i) ≤ 20 := by
  change (∑ i ∈ S, rowMiss a S i) ≤ 20 at budget
  have e (i : Ix) : rowMiss a S i = rowMiss a U i + rowMiss a T i := by
    rw [← eq,rowMissUnion a U T sep]
  simp_rw [e] at budget
  rw [← eq,sum_union sep,sum_add_distrib,sum_add_distrib,rowTranspose a U T] at budget
  omega

include norm in
theorem missesInside24 (T : Finset Ix) (sub : T ⊆ S) (n : T.card = 14)
    (cap : ∀ i ∈ S, (S.filter fun k => a i 0 = a k 0).card ≤ 5) :
    tailMisses (tails a T) ≤ (∑ i ∈ T, rowMiss a T i) + 56 := by
  have inj : Set.InjOn (fun i => tail (a i)) ↑T :=
    (tailInjective norm).mono (show (T : Set Ix) ⊆ S from sub)
  have single (i : Ix) (hi : i ∈ T) :
      ((tails a T).filter fun v => overlap (tail (a i)) v = 0).card ≤ rowMiss a T i + 4 := by
    let F := S.filter fun k => a i 0 = a k 0
    have fi : i ∈ F := mem_filter.mpr ⟨sub hi,rfl⟩
    have f4 : (F.erase i).card ≤ 4 := by
      rw [card_erase_of_mem fi]
      have : F.card ≤ 5 := cap i (sub hi)
      omega
    let Z := T.filter fun k => agreements (a i) (a k) = 0
    have below : (T.filter fun k => overlap (tail (a i)) (tail (a k)) = 0) ⊆
        Z ∪ F.erase i := by
      intro k hk
      obtain ⟨kt,m⟩ := mem_filter.mp hk
      by_cases ik : a i 0 = a k 0
      · have ne : k ≠ i := by
          rintro rfl
          simp [overlap] at m
        exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨sub kt,ik⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨kt,by rw [agreementSplit,m,ite_eq_right ik]⟩)
    rw [tails,filter_image,card_image_of_injOn (inj.mono (show _ from filter_subset _ _))]
    exact (card_le_card below).trans ((card_union_le Z (F.erase i)).trans (Nat.add_le_add_left f4 _))
  have h := sum_le_sum single
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,n] at h
  rw [tailMisses,tails,sum_image inj]
  exact h


include norm in
theorem seedBudget24 (D : Finset Ix) (five : (markSet a S).card = 5)
    (sub : D ⊆ S \ markSet a S)
    (outside : ∀ i ∈ (S \ markSet a S) \ D, ∀ k ∈ D, a i 0 ≠ a k 0)
    (budget : leave a S ≤ 20)
    (cap : ∀ i ∈ S, (S.filter fun k => a i 0 = a k 0).card ≤ 5)
    (n : ((S \ markSet a S) \ D).card = 14) :
    let T := tails a ((S \ markSet a S) \ D)
    (∑ w ∈ T, cost (tails a D) w) ≤ 10 ∧
    2 * (∑ w ∈ T, cost (tails a D) w) + tailMisses T ≤ 76 := by
  let M := markSet a S
  let U := S \ M
  let T := U \ D
  have um : U ⊆ S := sdiff_subset
  have mu : M ⊆ S := filter_subset _ _
  have tu : T ⊆ U := sdiff_subset
  have ds : D ⊆ S := sub.trans um
  have di : Set.InjOn (fun i => tail (a i)) ↑D :=
    (tailInjective norm).mono (show (D : Set Ix) ⊆ S from ds)
  have ti : Set.InjOn (fun i => tail (a i)) ↑T :=
    (tailInjective norm).mono (show (T : Set Ix) ⊆ S from tu.trans um)
  have md : Disjoint M D :=
    Disjoint.mono (Subset.refl _) sub disjoint_sdiff
  have sep : Disjoint (M ∪ D) T :=
    disjoint_union_left.mpr ⟨Disjoint.mono (Subset.refl _) tu disjoint_sdiff,disjoint_sdiff⟩
  have eq : (M ∪ D) ∪ T = S := by
    rw [union_assoc,union_sdiff_of_subset sub,union_sdiff_of_subset mu]
  have charge (i : Ix) (hi : i ∈ T) :
      cost (tails a D) (tail (a i)) ≤ rowMiss a (M ∪ D) i := by
    rw [rowMissUnion a M D md]
    have same : ((tails a D).filter fun v => overlap (tail (a i)) v = 0).card = rowMiss a D i := by
      unfold tails rowMiss
      rw [filter_image,card_image_of_injOn (di.mono (show _ from filter_subset _ _))]
      congr 1
      ext k
      rw [mem_filter,mem_filter]
      refine and_congr_right fun hk => ?_
      rw [agreementSplit,ite_eq_right (outside i hi k hk),add_zero]
    rw [cost,same]
    exact Nat.add_le_add_right (excessBound norm five i (tu hi)) _
  have lim := rowBudget24 a S (M ∪ D) T sep eq budget
  have le : (∑ w ∈ tails a T, cost (tails a D) w) ≤ ∑ i ∈ T, rowMiss a (M ∪ D) i := by
    rw [tails,sum_image ti]
    exact sum_le_sum charge
  have inner := missesInside24 norm T (tu.trans um) n cap
  change (∑ w ∈ tails a T, cost (tails a D) w) ≤ 10 ∧
    2 * (∑ w ∈ tails a T, cost (tails a D) w) + tailMisses (tails a T) ≤ 76
  omega


include norm in
theorem seedOfRows24 (rows : S.card = 24) (count : (markSet a S).card = 5)
    (D : Finset Ix) (dsize : D.card = 5)
    (sub : D ⊆ S \ markSet a S)
    (same : ∀ i ∈ D, ∀ k ∈ D, a i 0 = a k 0)
    (outside : ∀ i ∈ (S \ markSet a S) \ D, ∀ k ∈ D, a i 0 ≠ a k 0)
    (budget : leave a S ≤ 20)
    (cap : ∀ i ∈ S, (S.filter fun k => a i 0 = a k 0).card ≤ 5) :
    Seed24 (tails a D) (tails a ((S \ markSet a S) \ D)) := by
  let U := S \ markSet a S
  let T := U \ D
  have um : U ⊆ S := sdiff_subset
  have tu : T ⊆ U := sdiff_subset
  have ds : D ⊆ S := sub.trans um
  have ts : T ⊆ S := tu.trans um
  have di : Set.InjOn (fun i => tail (a i)) ↑D :=
    (tailInjective norm).mono (show (D : Set Ix) ⊆ S from ds)
  have ti : Set.InjOn (fun i => tail (a i)) ↑T :=
    (tailInjective norm).mono (show (T : Set Ix) ⊆ S from ts)
  have dsz : (tails a D).card = 5 :=
    (card_image_of_injOn di).trans dsize
  have src (w : Tail) (hw : w ∈ tails a D ∪ tails a T) : ∃ i ∈ U, tail (a i) = w := by
    rcases mem_union.mp hw with hd|ht
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      exact ⟨i,sub hi,rfl⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact ⟨i,tu hi,rfl⟩
  have good : ∀ w ∈ tails a D ∪ tails a T, valid true w := by
    intro w hw c d
    obtain ⟨i,hi,rfl⟩ := src w hw
    intro eq
    rcases norm.distinct i hi c d eq with e|⟨ez,e5⟩
    · exact .inl e
    · exact .inr ⟨ez,rfl⟩
  have deranged : ∀ w ∈ tails a D, ∀ v ∈ tails a D, w ≠ v → overlap w v = 0 := by
    intro w hw v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    intro ne
    have h := norm.sparse i (ds hi) k (ds hk) (fun e => ne (e ▸ rfl))
    rw [agreementSplit,ite_eq_left (same i hi k hk)] at h
    omega
  have h : T.card = 14 := by
    unfold T U
    rw [card_sdiff_of_subset sub,card_sdiff_of_subset (show markSet a S ⊆ S from filter_subset _ _),rows,count,dsize]
  have both := seedBudget24 norm D count sub outside budget cap h
  refine ⟨dsz,(card_image_of_injOn ti).trans h,?_,good,?_,deranged,
    seedFour (spare := true) dsz (fun w hw => good w (mem_union_left _ hw)) deranged,both.1,both.2⟩
  · refine disjoint_left.mpr ?_
    intro w hw ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨k,hk,e⟩ := mem_image.mp ht
    have eq : k = i := tailInjective norm (ts hk) (ds hi) e
    exact (mem_sdiff.mp hk).2 (eq ▸ hi)
  · intro w hw v hv
    obtain ⟨i,hi,rfl⟩ := src w hw
    obtain ⟨k,hk,rfl⟩ := src v hv
    intro ne
    have h := norm.sparse i (um hi) k (um hk) (fun e => ne (e ▸ rfl))
    rw [agreementSplit] at h
    omega

end Seeds

open Normal in
theorem no24ofSeed24 (exclude : ∀ D T, ¬ Seeds.Seed24 D T)
    (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (S : Finset Ix) (x : Pt) (col : Pt → Fin 7)
    (avoid : ∀ i ∈ S, x ∉ B i)
    (width : ∀ c, (univ.filter fun z => z ≠ x ∧ col z = c).card = 6)
    (cover : ∀ i ∈ S, ∀ c, ((B i).filter fun z => col z = c).card = 1)
    (rows : S.card = 24) (budget : edges2 B S ≤ 20)
    (noSix : ∀ y, (cls B S y).card ≤ 5) : False := by
  obtain ⟨y,z,yx,zx,yz,same,five,dsize⟩ :=
    pair24 B size linear S x col avoid width cover rows budget noSix
  obtain ⟨a,lab,enc⟩ := canEncode B linear S x y col avoid width cover (.inr five)
  have cap (i : Ix) (hi : i ∈ S) : (S.filter fun k => a i 0 = a k 0).card ≤ 5 := by
    have first : (0,a i 0) ∈ (B i).image lab := by rw [enc.rows i hi,mem_graph_iff]
    obtain ⟨p,pi,p0⟩ := mem_image.mp first
    have px : p ∈ univ.erase x := mem_erase.mpr ⟨fun e => avoid i hi (e ▸ pi),mem_univ _⟩
    apply le_trans _ (noSix p)
    apply card_le_card
    intro k hk
    obtain ⟨ks,same⟩ := mem_filter.mp hk
    have pk : (0,a i 0) ∈ (B k).image lab := by rw [enc.rows k ks,mem_graph_iff]; exact same.symm
    obtain ⟨q,qk,q0⟩ := mem_image.mp pk
    have qx : q ∈ univ.erase x := mem_erase.mpr ⟨fun e => avoid k ks (e ▸ qk),mem_univ _⟩
    have qp := enc.inj qx px (q0.trans p0.symm)
    exact mem_filter.mpr ⟨ks,qp ▸ qk⟩

  obtain ⟨e,eq⟩ := enc.colEq
  have z0 : (lab z).1 = 0 := by rw [eq z zx,←same,←eq y yx,enc.marked]
  let v := (lab z).2
  have zv : lab z = (0,v) := Prod.ext z0 rfl
  have nz : v ≠ 0 := by
    intro zero
    apply yz
    refine enc.inj (mem_erase.mpr ⟨yx,mem_univ _⟩) (mem_erase.mpr ⟨zx,mem_univ _⟩) ?_
    rw [enc.marked,zv,zero]
  let D := cls B S z
  have membership (i : Ix) (hi : i ∈ S) : i ∈ D ↔ a i 0 = v := by
    rw [←mem_graph_iff,←enc.rows i hi,←zv]
    constructor
    · intro h
      exact mem_image_of_mem _ (mem_filter.mp h).2
    · intro h
      obtain ⟨w,hw,h⟩ := mem_image.mp h
      have we : w ∈ univ.erase x :=
        mem_erase.mpr ⟨fun eq => avoid i hi (eq ▸ hw),mem_univ _⟩
      have wz := enc.inj we (mem_erase.mpr ⟨zx,mem_univ _⟩) h
      exact mem_filter.mpr ⟨hi,wz ▸ hw⟩
  have ds : D ⊆ S := filter_subset _ _
  have sub : D ⊆ S \ markSet a S := by
    intro i hi
    refine mem_sdiff.mpr ⟨ds hi,fun m => nz ?_⟩
    exact ((membership i (ds hi)).mp hi).symm.trans (mem_filter.mp m).2
  have groups (i : Ix) (hi : i ∈ D) (k : Ix) (hk : k ∈ D) : a i 0 = a k 0 :=
    ((membership i (ds hi)).mp hi).trans ((membership k (ds hk)).mp hk).symm
  refine exclude _ _ (Seeds.seedOfRows24 enc.norm rows (enc.marks ▸ five)
    D dsize sub groups ?_ (enc.cost.trans_le budget) cap)
  intro i hi k hk eq'
  obtain ⟨im,id⟩ := mem_sdiff.mp hi
  exact id ((membership i (mem_sdiff.mp im).1).mpr (eq'.trans ((membership k (ds hk)).mp hk)))

theorem no24Array (exclude : ∀ D T, ¬ Seeds.Seed24 D T)
    (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (S : Finset Ix) (x : Pt)
    (arr : arrayAt B S x) (rows : S.card = 24) (budget : edges2 B S ≤ 20)
    (noSix : ∀ y, (cls B S y).card ≤ 5) : False := by
  obtain ⟨avoid,col,width,cover⟩ := arr
  exact no24ofSeed24 exclude B size linear S x col avoid width cover rows budget noSix

end Packing43
#print axioms Packing43.no24ofSeed24

