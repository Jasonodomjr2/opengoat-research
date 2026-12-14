import Bound13

/- Jasonodomjr2 with ChatGPT. The proof uses the sizes of the selected rows
   only. All the other blocks can be empty. -/
namespace Packing43.Array13
open Finset Moments Seeds

variable {n : ℕ} {S : Finset Ix} {x : Pt} (B : Blocks)
  (e : Fin 42 ≃ ↥(univ.erase x)) (r : Fin n ≃ ↥S)
  (avoid : ∀ i ∈ S, x ∉ B i)
  (sz : ∀ i ∈ S, (B i).card = 7)
  (lin : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)

include avoid sz in
theorem rowOnes (i : Fin n) : ∑ c, tableOf B e r c i = 7 := by
  unfold tableOf
  rw [reindexSum _ e (fun y => if y ∈ B (r i).val then 1 else 0),
      sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (rowSubset B r avoid i),sz _ (r i).property]
  norm_num

include avoid sz lin in
theorem tableLeave (i j : Fin n) :
    leave (tableOf B e r) i j =
      if (B (r i).val ∩ B (r j).val).card = 0 then 1 else 0 := by
  unfold leave
  rw [rowPair B e r avoid i j]
  by_cases eq : j = i
  · subst j
    simp [sz _ (r i).property]
  · have := lin _ _ (rowDistinct r i j (Ne.symm eq))
    rw [ite_eq_right eq]
    split <;> omega

include avoid sz lin in
theorem tableDeg (i : Fin n) :
    deg (tableOf B e r) i = ((S.filter fun k => (B (r i).val ∩ B k).card = 0).card : ℤ) := by
  unfold deg
  simp_rw [tableLeave B e r avoid sz lin]
  rw [reindexSum _ r (fun k => if (B (r i).val ∩ B k).card = 0 then 1 else 0),sum_boole]

include avoid sz lin in
theorem tableTotal : total (tableOf B e r) = ↑(edges2 B S) := by
  unfold total edges2
  simp_rw [tableDeg B e r avoid sz lin]
  rw [reindexSum _ r (fun i => ↑(S.filter fun k => (B i ∩ B k).card = 0).card),Nat.cast_sum]

open Moments in
theorem pair13 (B : Blocks)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (S : Finset Ix) (x : Pt) (col : Pt → Fin 7)
    (size : ∀ i ∈ S, (B i).card = 7)
    (avoid : ∀ i ∈ S, x ∉ B i)
    (width : ∀ c, (univ.filter fun z => z ≠ x ∧ col z = c).card = 6)
    (cover : ∀ i ∈ S, ∀ c, ((B i).filter fun z => col z = c).card = 1)
    (rows : S.card = 24) (budget : edges2 B S ≤ 26)
    (noSix : ∀ y, (cls B S y).card ≤ 5) :
    ∃ y z, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ col y = col z ∧
      (cls B S y).card = 5 ∧ (cls B S z).card = 5 := by
  have count : (univ.erase x).card = 42 := by rw [card_erase_of_mem (mem_univ _),card_fin]
  let e := (equivFinOfCardEq count).symm
  let r := (equivFinOfCardEq rows).symm
  have few : total (tableOf B e r) ≤ 26 := by
    rw [tableTotal B e r avoid size linear]
    omega
  have cap (c : Fin 42) : Moments.size (tableOf B e r) c ≤ 5 := by
    rw [classSize]
    have := noSix (e c).val
    omega
  obtain ⟨c,d,ne,same,hc,hd⟩ := pairOn13 (tableOf B e r)
    (rowOnes B e r avoid size) (fun j => col (e j).val)
    (columnWidth e col width) (columnCover B e r avoid col cover) few cap
  refine ⟨(e c).val,(e d).val,(mem_erase.mp (e c).property).1,
    (mem_erase.mp (e d).property).1,fun h => ne (e.injective (Subtype.ext h)),same,?_⟩
  rw [classSize] at hc hd
  omega


open Normal in
theorem no13ofSeed13 (exclude : ∀ D T, ¬ Seeds.Seed13 D T)
    (B : Blocks)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (S : Finset Ix) (x : Pt) (col : Pt → Fin 7)
    (size : ∀ i ∈ S, (B i).card = 7)
    (avoid : ∀ i ∈ S, x ∉ B i)
    (width : ∀ c, (univ.filter fun z => z ≠ x ∧ col z = c).card = 6)
    (cover : ∀ i ∈ S, ∀ c, ((B i).filter fun z => col z = c).card = 1)
    (rows : S.card = 24) (budget : edges2 B S ≤ 26)
    (noSix : ∀ y, (cls B S y).card ≤ 5) : False := by
  obtain ⟨y,z,yx,zx,yz,same,five,dsize⟩ :=
    pair13 B linear S x col size avoid width cover rows budget noSix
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
  refine exclude _ _ (Seeds.seedOfRows13 enc.norm rows (enc.marks ▸ five)
    D dsize sub groups ?_ (enc.cost.trans_le budget) cap)
  intro i hi k hk eq'
  obtain ⟨im,id⟩ := mem_sdiff.mp hi
  exact id ((membership i (mem_sdiff.mp im).1).mpr (eq'.trans ((membership k (ds hk)).mp hk)))


theorem noProjection (B : Blocks) (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (S : Finset Ix) (x : Pt) (size : ∀ i ∈ S, (B i).card = 7)
    (arr : arrayAt B S x) (rows : S.card = 24) (budget : edges2 B S ≤ 26) : False := by
  have ns := no24ofSix13 noSix24Big B linear S x arr rows budget
  have ex : ∀ D T, ¬ Seed13 D T := by
    intro D T seed
    obtain ⟨E,hE,U,p⟩ := reduce13 seed
    exact no13 E hE p
  obtain ⟨avoid,col,width,cover⟩ := arr
  exact no13ofSeed13 ex B linear S x col size avoid width cover rows budget ns

end Packing43.Array13
#print axioms Packing43.Array13.noProjection
