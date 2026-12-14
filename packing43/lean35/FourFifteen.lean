import FourGeometry

/- Jasonodomjr2 with ChatGPT.
   Orient the pair so that the larger weight is used, except if
   the other side already gives at most five ordinary misses.
   Removing a maximum-degree row at every step then gives one
   15-row problem; in the borderline case all misses are disjoint. -/
namespace Packing43
open Finset Normal FourGeometry

def FifteenSearch : Prop :=
  ∀ (a : Table) (S : Finset Ix), Normalized a S → (markSet a S).card = 5 →
    S.card = 20 → S.card ≤ (permutations a S).card + 9 →
    ∀ (α v : Fin 6), v ≠ 0 →
    (∀ i ∈ S \ markSet a S, (if a i 0 = v then 1 else 0) +
      ((univ.erase α).filter fun j => tail (a i) j = 0).card ≤ 1) →
    let R := S \ markSet a S
    leave a R ≤ 12 →
    (leave a R ≤ 10 ∨
      ∀ i ∈ R, (R.filter fun k => agreements (a i) (a k) = 0).card ≤ 1) → False

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ y, (pencil B y).card ≤ 6)
  (test : FifteenSearch)
  (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B)
  (m : missed B x y)
  (four : (neighborhood B x ∩ neighborhood B y).card = 4)

include size in
theorem evenEdges (O : Finset Ix) : ∃ q : ℕ, edges2 B O = 2*q := by
  induction O using Finset.induction_on with
  | empty => exact ⟨0, by simp [edges2]⟩
  | @insert i O h ih =>
    obtain ⟨q,e⟩ := ih
    have d := edges2_erase B size (mem_insert_self i O)
    rw [erase_insert h,e] at d
    exact ⟨_,by rw [←d,←mul_add]⟩

include size in
theorem trimFifteen (O : Finset Ix) (large : 15 ≤ O.card)
    (bound : edges2 B O + 50 ≤ 4 * O.card) :
    ∃ R ⊆ O, R.card = 15 ∧ edges2 B R ≤ 12 ∧
      (edges2 B R ≤ 10 ∨ ∀ i ∈ R, (R.filter fun k => (B i ∩ B k).card = 0).card ≤ 1) := by
  induction O using Finset.strongInductionOn with
  | _ O ih =>
    by_cases e : O.card = 15
    · exact ⟨O,Subset.rfl,e,by omega,.inl (by omega)⟩
    by_cases s : O.card = 16
    · let d (i : Ix) := (O.filter fun k => (B i ∩ B k).card = 0).card
      obtain ⟨i,hi,hm⟩ := exists_max_image O d (card_pos.mp (by omega))
      have h : edges2 B (O.erase i) + 2 * d i = edges2 B O := edges2_erase B size hi
      have hb : edges2 B O ≤ O.card * d i := by
        simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using! sum_le_sum hm
      refine ⟨O.erase i,erase_subset _ _,by rw [card_erase_of_mem hi,s],?_,?_⟩
      · rw [s] at hb
        omega
      by_cases hd : 2 ≤ d i
      · exact .inl (by omega)
      right
      intro k hk
      refine (card_le_card (filter_subset_filter _ (erase_subset i O))).trans ?_
      exact (hm k (mem_erase.mp hk).2).trans (by omega)
    obtain ⟨V,vo,sz,ev⟩ := edges2_step B size O (4*O.card - 53)
      (by omega) (by omega) (by omega)
    obtain ⟨q,eq⟩ := evenEdges B size V
    obtain ⟨R,rv,b⟩ := ih V (Finset.ssubset_iff_subset_ne.mpr ⟨vo,by
      intro eq; rw [eq] at sz; omega⟩) (by omega) (by omega)
    exact ⟨R,rv.trans vo,b⟩

include size linear cap test hx hy m four in
theorem orientedFifteen (n : 20 ≤ (kept B x).card)
    (weight : h B y ≤ h B x ∨ h B y ≤ 2) : False := by
  obtain ⟨b,bp,bk,eq,count⟩ := missingRow B size linear x hx y hy m four
  let K := kept B x
  let C := cls B K y
  let O := K \ C
  have five : C.card = 5 := by
    unfold C K
    rw [←eq,card_erase_of_mem bp,(mem_filter.mp hy).2]
  have sub : C ⊆ K := filter_subset _ _
  have kc : K.card = 18 + h B x + delta B x := keptCard B size linear cap x hx
  have oc : O.card + 5 = K.card := by
    rw [←five]; exact card_sdiff_add_card_eq_card sub
  have exterior : O ⊆ off B x \ pencil B y := by
    intro i hi
    obtain ⟨ik,ic⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(mem_filter.mp ik).1,fun ip =>
      ic (mem_filter.mpr ⟨ik,(mem_filter.mp ip).2⟩)⟩
  have e := exteriorCost B size linear cap x hx y hy m
  have upper := edges2Mono B exterior
  change 20 ≤ K.card at n
  obtain ⟨R,ro,rcard,price,mat⟩ := trimFifteen B size O (by omega) (by omega)
  have rs : R ⊆ K := ro.trans sdiff_subset
  have rc : Disjoint C R := disjoint_left.mpr fun _ ic ir => (mem_sdiff.mp (ro ir)).2 ic
  have cs : cls B (C ∪ R) y = C := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨h,iy⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨union_subset sub rs h,iy⟩
    · intro i hi
      exact mem_filter.mpr ⟨mem_union_left _ hi,(mem_filter.mp hi).2⟩
  have rem : (C ∪ R) \ C = R := by
    ext i
    rw [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,disjoint_left.mp rc.symm h⟩⟩
  let S := C ∪ R
  have sk : S ⊆ kept B x := union_subset sub rs
  have rows : S.card = 20 := by unfold S; rw [card_union_of_disjoint rc,five,rcard]
  have bs : b ∉ S := fun mem => bk (sk mem)
  have fs : (cls B S y).card = 5 := by unfold S; rw [cs,five]
  obtain ⟨avoid,col,width,cover,covered,_⟩ := columnsAtKept B size linear x hx
  obtain ⟨a,lab,enc⟩ := canEncode B linear S x y col (fun i hi => avoid i (sk hi))
    width (fun i hi => cover i (sk hi)) (.inr fs)
  have marks := congrArg Finset.card enc.marks |>.trans fs
  have so : S ⊆ off B x := sk.trans (filter_subset _ _)
  obtain ⟨α,v,nz,lim⟩ := restriction B size linear x hx y m S a col lab enc width
    covered so b (pencilOff B m bp) bs (mem_filter.mp bp).2 count
  obtain ⟨many,cost⟩ := fewExtras S a enc.norm marks α v nz lim
  refine test a S enc.norm marks rows many α v nz lim ?_ ?_
  · rw [leaveRows B x y S a col lab enc sdiff_subset,enc.marks]
    unfold S
    rw [cs,rem]
    exact price
  rw [leaveRows B x y S a col lab enc sdiff_subset,enc.marks]
  unfold S
  rw [cs,rem]
  refine mat.imp_right fun h i hi => ?_
  have he : (R.filter fun k => agreements (a i) (a k) = 0) =
      R.filter fun k => (B i ∩ B k).card = 0 := by
    refine filter_congr fun k hk => ?_
    rw [enc.overlap i (mem_union_right _ hi) k (mem_union_right _ hk)]
  rw [he]
  exact h i hi

include size linear cap test hx hy m four in
theorem M4Fifteen (n : 20 ≤ (kept B x).card) : False := by
  by_cases w : h B y ≤ h B x ∨ h B y ≤ 2
  · exact orientedFifteen B size linear cap test x hx y hy m four n w
  have ny := keptCard B size linear cap y hy
  exact orientedFifteen B size linear cap test y hy x hx (missSym B x y m)
    (by rw [inter_comm]; exact four) (by omega) (by omega)

#print axioms M4Fifteen

end Packing43
