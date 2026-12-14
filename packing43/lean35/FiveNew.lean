import Five

/- Jasonodomjr2 with ChatGPT.
   A five-clique reduction without a global bound on h. In the absence
   of exceptional points, four of its five exterior pairs are all low.
   A repeated exterior point shared by two of these pairs gives the
   configuration required by the local twenty-row obstruction. -/
namespace Packing43
open Finset
namespace FiveNew

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
  (C : Finset Pt) (cl : Clique B C) (five : C.card = 5)
  (none : exc B = ∅)

include degree none in
theorem floor (y : Pt) : 5 ≤ (pencil B y).card := by
  have n : (pencil B y).card ≠ 4 := by
    intro h
    have yx : y ∈ exc B := mem_filter.mpr ⟨mem_univ _, h⟩
    rw [none] at yx
    simp at yx
  have := degree y
  omega

include size linear degree cl five in
theorem two (x : Pt) (hx : x ∈ C) : (wSet B C x).card = 2 := by
  have := wSetCard B size linear degree C cl x hx
  omega

theorem transpose (T : Finset Pt) (outside : Disjoint T C) :
    (∑ x ∈ C, (T ∩ wSet B C x).card) = ∑ y ∈ T, insideMiss B C y := by
  have e (x : Pt) : T ∩ wSet B C x = T.filter (missed B x) := by
    ext y
    rw [mem_inter,mem_filter,memWSet]
    exact ⟨fun a => ⟨a.1,missSym B y x a.2.2⟩,
      fun a => ⟨a.1,disjoint_left.mp outside a.1,missSym B x y a.2⟩⟩
  simp only [e,insideMiss,← filterMiss,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  exact if_congr ⟨missSym B x y, missSym B y x⟩ rfl rfl


include size linear degree cl five none in
theorem outsideAtMostTwo (y : Pt) (hy : y ∉ C) : insideMiss B C y ≤ 2 := by
  have out := exteriorAtMostTwo B size linear degree C cl five y hy
  have eq := outsideDegreeEq B linear C cl y hy
  have d := floor B degree none y
  omega

include size linear degree cl five none in
theorem repeatedBudget :
    (∑ x ∈ C, (repeated B C ∩ wSet B C x).card) ≤ 6 := by
  have out : Disjoint (repeated B C) C := by
    apply disjoint_left.mpr
    intro y hy yc
    have h : 2 ≤ (exterior B C ∩ pencil B y).card := (mem_filter.mp hy).2
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (exterior B C ∩ pencil B y).card by omega)
    exact exteriorAvoid B C i (mem_inter.mp hi).1 y yc (mem_filter.mp (mem_inter.mp hi).2).2
  rw [transpose B C _ out]
  have bound := sum_le_card_nsmul (repeated B C) (fun y => insideMiss B C y) 2
    (fun y hy => outsideAtMostTwo B size linear degree C cl five none y (disjoint_left.mp out hy))
  rw [nsmul_eq_mul,Nat.cast_id] at bound
  have := repeatedCard B linear C cl five
  omega


/- A common point of two different exterior pairs misses at least two
clique members. With no degree-four points, this forces it onto two
exterior blocks. Two repeated points in each of two pairs would cost
seven incidences, exceeding the budget of six. -/
include size linear degree cl five none in
theorem different (x y : Pt) (hx : x ∈ C) (hy : y ∈ C) (xy : x ≠ y) :
    (wSet B C x ∩ wSet B C y).card ≤ 1 := by
  by_contra bad
  let R := repeated B C
  let W := wSet B C
  have shared : W x ∩ W y ⊆ R := by
    intro t ht
    obtain ⟨tx,ty⟩ := mem_inter.mp ht
    have mx := (memWSet B C x t).mp tx
    have my := (memWSet B C y t).mp ty
    have two : 1 < insideMiss B C t := one_lt_card_iff.mpr ⟨x,y,
      mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,mx.2⟩⟩,
      mem_inter.mpr ⟨hy,mem_filter.mpr ⟨mem_univ _,my.2⟩⟩,xy⟩
    have eq := outsideDegreeEq B linear C cl t mx.1
    have := floor B degree none t
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have high : 2 ≤ (W x ∩ W y).card := Nat.lt_of_not_ge bad
  have left : 2 ≤ (R ∩ W x).card := high.trans
    (card_le_card (subset_inter shared inter_subset_left))
  have right : 2 ≤ (R ∩ W y).card := high.trans
    (card_le_card (subset_inter shared inter_subset_right))
  have count : (∑ a ∈ C, (1 + (if a = x then 1 else 0) + if a = y then 1 else 0)) ≤
      ∑ a ∈ C, (R ∩ W a).card := by
    refine sum_le_sum fun a ha => ?_
    obtain ⟨t,ht,tr⟩ := repeatedInPair B size linear degree C cl five a ha
    have lo : 1 ≤ (R ∩ W a).card := one_le_card.mpr ⟨t,mem_inter.mpr ⟨tr,ht⟩⟩
    by_cases ax : a = x
    · subst a; simpa [xy] using left
    by_cases ay : a = y
    · subst a; simpa [xy.symm] using right
    simpa [ax,ay] using lo
  have upper : (∑ a ∈ C, (R ∩ W a).card) ≤ 6 :=
    repeatedBudget B size linear degree C cl five none
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_ite_eq',sum_ite_eq'] at count
  simp only [five,hx,hy,ite_true,nsmul_eq_mul,Nat.cast_id] at count
  omega


include degree cl five in
theorem commonEq (x y : Pt) (hx : x ∈ C) (hy : y ∈ C) (xy : x ≠ y) :
    (neighborhood B x ∩ neighborhood B y).card =
      (wSet B C x ∩ wSet B C y).card + 3 := by
  let N := neighborhood B x ∩ neighborhood B y
  have eq : wSet B C x ∩ wSet B C y = N \ C := by
    ext t
    simp only [wSet,N,mem_inter,mem_sdiff]
    exact ⟨fun a => ⟨⟨a.1.1,a.2.1⟩,a.1.2⟩,fun a => ⟨⟨a.1.1,a.2⟩,a.1.2,a.2⟩⟩
  have core : N ∩ C = (C.erase x).erase y := by
    ext t
    simp only [N,neighborhood,mem_inter,mem_filter,mem_univ,true_and,mem_erase]
    constructor
    · rintro ⟨⟨xt,yt⟩,ht⟩
      exact ⟨fun e => missIrr B degree y (e ▸ yt),fun e => missIrr B degree x (e ▸ xt),ht⟩
    · rintro ⟨ty,tx,ht⟩
      exact ⟨⟨cl.miss x hx t ht tx.symm,cl.miss y hy t ht ty.symm⟩,ht⟩
  have sum := card_sdiff_add_card_inter N C
  rw [core,card_erase_of_mem (mem_erase.mpr ⟨xy.symm,hy⟩),card_erase_of_mem hx,five] at sum
  rw [eq]
  exact sum.symm

/- Eleven regular points outside the clique need at least one external
incidence each. Three blocks have capacity twelve in total. At most
one regular point can occur in the five pairs, with multiplicity one. -/
include size linear degree cl five none in
theorem regularBudget :
    (∑ x ∈ C, ((reg B \ C) ∩ wSet B C x).card) ≤ 1 := by
  rw [transpose B C _ sdiff_disjoint]
  let T := reg B \ C
  let E := exterior B C
  let g := ∑ i ∈ E, disjointCount B i
  let n := insideMiss B C
  have ce : E.card = 3 := threeExterior B C cl five
  have ct : T.card = 11 := elevenRegular B size degree C cl five none
  have ep (y : Pt) (hy : y ∈ T) : outsideDegree B C y = 1 + n y := by
    obtain ⟨hr, hy⟩ := mem_sdiff.mp hy
    have d : (pencil B y).card = 6 := (mem_filter.mp hr).2
    have e := outsideDegreeEq B linear C cl y hy
    unfold n
    omega
  have inc : (∑ y ∈ T, outsideDegree B C y) = ∑ i ∈ E, (T ∩ B i).card := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
      using! (exteriorTranspose B C T (fun _ => 1)).symm
  have total : (∑ y ∈ T, (1 + n y)) + g = ∑ _i ∈ E, (4 : ℕ) := by
    rw [← sum_congr rfl ep,inc]
    unfold g
    rw [← sum_add_distrib]
    exact sum_congr rfl (exteriorBalance B size linear degree C none)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,ct,ce] at total
  change (∑ y ∈ T, n y) ≤ 1
  omega


def lows (B : Blocks) (C : Finset Pt) :=
  C.filter fun x => ((reg B \ C) ∩ wSet B C x).card = 0

theorem noRegular (x : Pt) (hx : x ∈ lows B C) (t : Pt) (ht : t ∈ wSet B C x) :
    t ∉ reg B := fun hr => card_ne_zero.mpr ⟨t,mem_inter.mpr
      ⟨mem_sdiff.mpr ⟨hr,(mem_sdiff.mp ht).2⟩,ht⟩⟩ (mem_filter.mp hx).2

include size linear degree cl five none in
theorem lowWeight (x : Pt) (hx : x ∈ lows B C) : h B x = 2 := by
  have single : ∀ t ∈ wSet B C x, deficit B t = 1 := by
    intro t ht
    have ne : (pencil B t).card ≠ 6 := fun e =>
      noRegular B C x hx t ht (mem_filter.mpr ⟨mem_univ _,e⟩)
    have lo := floor B degree none t
    have hi := degree t
    unfold deficit
    omega
  rw [← wSetWeight B C cl,sum_eq_card_nsmul single,
    two B size linear degree C cl five x (mem_filter.mp hx).1]
  simp

include size linear degree cl five none in
theorem lowCount : 4 ≤ (lows B C).card := by
  let c := fun x => ((reg B \ C) ∩ wSet B C x).card
  have count : (∑ x ∈ C, (if c x = 0 then 0 else 1)) ≤ ∑ x ∈ C, c x := by
    refine sum_le_sum fun x _ => ?_
    split <;> omega
  have eq : (∑ x ∈ C, (if c x = 0 then 0 else 1)) + (lows B C).card = C.card := by
    unfold lows
    rw [card_filter,← sum_add_distrib]
    have t (x : Pt) (_hx : x ∈ C) :
        (if c x = 0 then 0 else 1) + (if c x = 0 then 1 else 0) = 1 := by
      split <;> omega
    simpa only [nsmul_eq_mul,Nat.cast_id,mul_one] using! sum_eq_card_nsmul t
  have high : (∑ x ∈ C, c x) ≤ 1 := regularBudget B size linear degree C cl five none
  omega

include size linear degree cl five none in
theorem commonFour :
    ∃ x ∈ lows B C, ∃ y ∈ lows B C, x ≠ y ∧
      (neighborhood B x ∩ neighborhood B y).card = 4 := by
  let L := lows B C
  have point (x : L) : ∃ t : repeated B C, (t : Pt) ∈ wSet B C x := by
    obtain ⟨t,ht,tr⟩ := repeatedInPair B size linear degree C cl five x (mem_filter.mp x.property).1
    exact ⟨⟨t,tr⟩,ht⟩
  let f := fun x : L => Classical.choose (point x)
  have bad : ¬ Function.Injective f := by
    intro h
    have le := card_le_card_of_injective h
    have lo : 4 ≤ L.card := lowCount B size linear degree C cl five none
    have hi := repeatedCard B linear C cl five
    omega
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,eq,ne⟩ := bad
  have xc := (mem_filter.mp x.property).1
  have yc := (mem_filter.mp y.property).1
  have xy : (x : Pt) ≠ y := fun t => ne (Subtype.ext t)
  refine ⟨x,x.property,y,y.property,xy,?_⟩
  have tx : (f x : Pt) ∈ wSet B C x := Classical.choose_spec (point x)
  have ty : (f y : Pt) ∈ wSet B C y := Classical.choose_spec (point y)
  rw [← eq] at ty
  have lo : 1 ≤ (wSet B C x ∩ wSet B C y).card :=
    one_le_card.mpr ⟨f x,mem_inter.mpr ⟨tx,ty⟩⟩
  have hi := different B size linear degree C cl five none x y xc yc xy
  rw [commonEq B degree C cl five x y xc yc xy]
  omega


include size linear degree cl five none in
theorem allUpper (x : Pt) (hx : x ∈ lows B C) (w : Pt) (hw : w ∈ reg B)
    (m : missed B x w) : (neighborhood B x ∩ neighborhood B w).card ≤ 4 := by
  have wc : w ∈ C := by
    by_contra outside
    exact noRegular B C x hx w
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,m⟩,outside⟩) hw
  have xc := (mem_filter.mp hx).1
  have xw : x ≠ w := fun e => missIrr B degree w (e ▸ m)
  rw [commonEq B degree C cl five x w xc wc xw]
  have := different B size linear degree C cl five none x w xc wc xw
  omega

end FiveNew

theorem excludeFiveNew (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
    (highCommon : ∀ x ∈ reg B, ∀ y ∈ reg B, missed B x y →
      3 ≤ h B x → 3 ≤ h B y → (neighborhood B x ∩ neighborhood B y).card ≤ 3)
    (M20 : ∀ x ∈ reg B, ∀ y ∈ reg B, missed B x y →
      h B x = 2 → h B y = 2 → (neighborhood B x ∩ neighborhood B y).card = 4 →
      (∀ w ∈ reg B, missed B x w → (neighborhood B x ∩ neighborhood B w).card ≤ 4) → False)
    (C : Finset Pt) (cl : Clique B C) (five : C.card = 5) : False := by
  by_cases none : exc B = ∅
  · obtain ⟨x,hx,y,hy,xy,e⟩ := FiveNew.commonFour B size linear degree C cl five none
    have xc := (mem_filter.mp hx).1
    have yc := (mem_filter.mp hy).1
    exact M20 x (cl.reg xc) y (cl.reg yc) (cl.miss x xc y yc xy)
      (FiveNew.lowWeight B size linear degree C cl five none x hx)
      (FiveNew.lowWeight B size linear degree C cl five none y hy) e
      (FiveNew.allUpper B size linear degree C cl five none x hx)
  obtain ⟨y,ey⟩ := nonempty_iff_ne_empty.mpr none
  exact noFiveExceptional B size linear degree highCommon C cl five y ey

end Packing43
#print axioms Packing43.excludeFiveNew

