import WeakLow

/- Jasonodomjr2 with ChatGPT.
   Excluding large deficit without any 23-row array bound. -/
namespace Packing43
open Finset Low

namespace Wider
variable (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (cap : ∀ x, (pencil B x).card ≤ 6)
    (eitherKind : ∀ x ∈ reg B, h B x ≤ 2 ∨ nearHi B x)
    (limit : ∀ x ∈ reg B, h B x + delta B x ≤ 6)
    (bounds : 3 * (reg B).card + 12 ≤ ∑ x ∈ reg B, h B x)

def ordinary := (univ : Finset Pt).filter (fun y => deficit B y = 1)
def tops := (reg B).filter fun x => 5 ≤ h B x
def side (x : Pt) := neighborhood B x \ reg B

include eitherKind in
theorem top {x : Pt} (hx : x ∈ tops B) : x ∈ reg B ∧ nearHi B x := by
  obtain ⟨r,f⟩ := mem_filter.mp hx
  exact ⟨r,(eitherKind x r).resolve_left (by omega)⟩

include size linear cap eitherKind limit in
theorem facts (x : Pt) (hx : x ∈ tops B) :
    (side B x).card = h B x ∧ side B x ⊆ ordinary B := by
  obtain ⟨r,hi⟩ := top B eitherKind hx
  have lo (y : Pt) (hy : y ∈ side B x) : 1 ≤ deficit B y := by
    have m : (pencil B y).card ≠ 6 := fun h =>
      (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have := cap y
    unfold deficit
    omega
  have v : ∑ y ∈ side B x, deficit B y ≤ h B x := sum_le_sum_of_subset sdiff_subset
  have t := sum_le_sum lo
  rw [sum_const, nsmul_eq_mul,Nat.cast_id,mul_one] at t
  have t1 := t.trans v
  have cnt : (side B x).card + (reg B ∩ neighborhood B x).card = 6 := by
    rw [side,inter_comm,card_sdiff_add_card_inter,sizeSix B size linear x r]
  have one := hi.2.1
  have bound := limit x r
  have c : (side B x).card = h B x := by
    by_contra bad
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (reg B ∩ neighborhood B x).card)
    have k := hi.2.2.1 z hz
    obtain ⟨zr,zn⟩ := mem_inter.mp hz
    have p := pencilCount B linear z zr (neighborhood B x)
    rw [filterMiss,k,ite_eq_left zn,sizeSix B size linear x r] at p
    have d := sumJ B size linear cap x r
    have d' : (∑ i ∈ off B x, j B x i) = ∑ i, j B x i :=
      sum_subset (subset_univ _) (fun i _ => outsideZero B x i)
    have cut : (∑ i ∈ pencil B z, j B x i) ≤ ∑ i, j B x i :=
      sum_le_sum_of_subset (subset_univ _)
    rw [← d'] at cut
    have t : (∑ i ∈ pencil B z, (neighborhood B x ∩ B i).card) ≤
        ∑ i ∈ pencil B z, (j B x i + 1) := by
      refine sum_le_sum fun i _ => ?_
      unfold j
      omega
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one,
      show (pencil B z).card = 6 from (mem_filter.mp zr).2] at t
    have q : 4 ≤ ∑ i ∈ pencil B z, j B x i := by omega
    have q1 := q.trans cut
    omega
  refine ⟨c,?_⟩
  intro y hy
  have t' := sum_le_sum (s := (side B x).erase y) (fun w hw => lo w (mem_erase.mp hw).2)
  rw [sum_const, nsmul_eq_mul,Nat.cast_id,mul_one,card_erase_of_mem hy] at t'
  rw [← add_sum_erase _ _ hy] at v
  have := lo y hy
  have := hi.1
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

include size cap eitherKind limit bounds in
theorem topCount : 7 ≤ (tops B).card := by
  have cost : ∑ x ∈ reg B, h B x ≤
      ∑ x ∈ reg B, (2 + if 5 ≤ h B x then 4 else 0) := by
    refine sum_le_sum ?_
    intro x hx
    have d : h B x ≤ 2 ∨ 5 ≤ h B x := (eitherKind x hx).imp_right And.left
    have := limit x hx
    split <;> omega
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const] at cost
  simp only [nsmul_eq_mul,Nat.cast_id] at cost
  change _ ≤ (reg B).card * 2 + (tops B).card * 4 at cost
  have r := Large.regLower B size cap
  omega

include size linear cap eitherKind limit bounds in
theorem minDegree (y : Pt) : 4 ≤ (pencil B y).card := by
  by_contra bad
  have df : 3 ≤ deficit B y := by unfold deficit; omega
  have cov (x : Pt) (hx : x ∈ reg B) : ¬ missed B x y := by
    intro m
    have yn : y ∈ neighborhood B x := mem_filter.mpr ⟨mem_univ _,m⟩
    rcases eitherKind x hx with low | high
    · have v : deficit B y ≤ h B x := single_le_sum (f := deficit B) (fun _ _ => Nat.zero_le _) yn
      omega
    have no : y ∉ reg B := fun e => bad (by have := (mem_filter.mp e).2; omega)
    have v := (facts B size linear cap eitherKind limit x (mem_filter.mpr ⟨hx,high.1⟩)).2
      (mem_sdiff.mpr ⟨yn,no⟩)
    have g : deficit B y = 1 := (mem_filter.mp v).2
    omega
  have rg : 18 ≤ (reg B).card := by
    have t : (∑ z : Pt, (1 + if y = z then 2 else 0)) ≤
        ∑ z : Pt, (deficit B z + if (pencil B z).card = 6 then 1 else 0) := by
      refine sum_le_sum ?_
      intro z _
      have := cap z
      unfold deficit at *
      split_ifs <;> subst_vars <;> omega
    rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ y),
      ← card_filter,sum_const,nsmul_eq_mul,Nat.cast_id,card_fin,deficitTotal B size cap] at t
    change 43 * 1 + 2 ≤ 27 + (reg B).card at t
    omega
  have py : 0 < (pencil B y).card := by
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (reg B).card)
    exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (cov x hx)) (card_le_card inter_subset_right)
  have n := pencilCoverage B size linear y py
  have disj : Disjoint (reg B) (neighborhood B y) := by
    refine disjoint_left.mpr ?_
    intro x hx h
    exact cov x hx (missSym B _ _ (mem_filter.mp h).2)
  have yn : y ∉ neighborhood B y := by simp [neighborhood,missed,py.ne']
  have yr : y ∉ reg B := fun e => bad (by have := (mem_filter.mp e).2; omega)
  have no : y ∉ reg B ∪ neighborhood B y := by simp [yn,yr]
  have full : insert y (reg B ∪ neighborhood B y) = univ := by
    apply eq_univ_of_card
    rw [card_insert_of_notMem no,card_union_of_disjoint disj,Fintype.card_fin]
    have t := card_le_univ (insert y (reg B ∪ neighborhood B y))
    rw [card_insert_of_notMem no,card_union_of_disjoint disj,Fintype.card_fin] at t
    omega
  have card := congrArg Finset.card full
  rw [card_insert_of_notMem no,card_union_of_disjoint disj,card_fin] at card
  obtain ⟨x,xt⟩ := card_pos.mp (show 0 < (tops B).card by
    have := topCount B size cap eitherKind limit bounds
    omega)
  obtain ⟨xr,hi⟩ := top B eitherKind xt
  have low (i : Ix) (hiy : i ∈ pencil B y) :
      1 ≤ ((reg B ∩ neighborhood B x) ∩ B i).card + (if x ∈ B i then 1 else 0) := by
    split
    · omega
    rename_i ho
    obtain ⟨z,hz⟩ := card_pos.mp (offPencil B size linear x xr i ho)
    obtain ⟨zn,zi⟩ := mem_inter.mp hz
    have hzy : z ≠ y := by
      rintro rfl
      exact cov x xr (mem_filter.mp zn).2
    have zny : z ∉ neighborhood B y := fun h => meeting B i (mem_filter.mp hiy).2 zi
      (mem_filter.mp h).2
    have zr : z ∈ reg B := by
      have m : z ∈ insert y (reg B ∪ neighborhood B y) := full.symm ▸ mem_univ z
      simpa only [mem_insert,mem_union,hzy,zny,false_or,or_false] using m
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨zr,zn⟩,zi⟩⟩
  have t := sum_le_sum low
  have same (z : Pt) : (pencil B y).filter (fun i => z ∈ B i) = pencil B y ∩ pencil B z := by
    ext i
    simp [pencil]
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,sum_add_distrib,← card_filter,same] at t
  have inc := weightedIncidences (reg B ∩ neighborhood B x) (pencil B y) B (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,same] at inc
  rw [← inc] at t
  have u : (∑ z ∈ reg B ∩ neighborhood B x, (pencil B y ∩ pencil B z).card) ≤
      ∑ _z ∈ reg B ∩ neighborhood B x, 1 := sum_le_sum fun z hz =>
    dualLinear B linear y z (by rintro rfl; exact yr (mem_inter.mp hz).1)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at u
  have xy := dualLinear B linear y x (by rintro rfl; exact yr xr)
  have := hi.2.1
  omega

variable (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)

include size linear eitherKind in
theorem shared {x z : Pt} (hx : x ∈ tops B) (hz : z ∈ tops B) (ne : x ≠ z)
    {y w : Pt} (yx : y ∈ side B x) (yz : y ∈ side B z)
    (wx : w ∈ side B x) (wz : w ∈ side B z) : w = y := by
  by_contra bad
  obtain ⟨xr,hi⟩ := top B eitherKind hx
  have zr := (top B eitherKind hz).1
  have m := commonMiss B size linear x xr z zr ne w y bad
    (missSym B _ _ (mem_filter.mp (mem_sdiff.mp wx).1).2)
    (missSym B _ _ (mem_filter.mp (mem_sdiff.mp wz).1).2)
    (missSym B _ _ (mem_filter.mp (mem_sdiff.mp yx).1).2)
    (missSym B _ _ (mem_filter.mp (mem_sdiff.mp yz).1).2)
  have eq := hi.2.2.1 z (mem_inter.mpr ⟨zr,mem_filter.mpr ⟨mem_univ _,m⟩⟩)
  exact bad (card_le_one.mp eq.le w
    (mem_inter.mpr ⟨(mem_sdiff.mp wx).1,(mem_sdiff.mp wz).1⟩)
    y (mem_inter.mpr ⟨(mem_sdiff.mp yx).1,(mem_sdiff.mp yz).1⟩))

include size linear cap eitherKind limit degree in
theorem charge (y : Pt) :
    (∑ x ∈ tops B, if y ∈ side B x then (side B x ∩ neighborhood B y).card else 0) ≤
      (ordinary B ∩ neighborhood B y).card := by
  let I := (tops B).filter fun x => y ∈ side B x
  let A := fun x => side B x ∩ neighborhood B y
  have disj : (I : Set Pt).PairwiseDisjoint A := by
    intro x hx z hz xz
    obtain ⟨xt,yx⟩ := mem_filter.mp hx
    obtain ⟨zt,yz⟩ := mem_filter.mp hz
    apply disjoint_left.mpr
    intro w wx wz
    have h := shared B size linear eitherKind xt zt xz yx yz (mem_inter.mp wx).1 (mem_inter.mp wz).1
    have m : missed B y w := (mem_filter.mp (mem_inter.mp wx).2).2
    rw [h] at m
    exact missIrr B degree y m
  have sub : I.biUnion A ⊆ ordinary B ∩ neighborhood B y := by
    intro z hz
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hz
    exact mem_inter.mpr ⟨(facts B size linear cap eitherKind limit x
      (mem_filter.mp hx).1).2 (mem_inter.mp h).1,(mem_inter.mp h).2⟩
  rw [← sum_filter]
  change (∑ x ∈ I, (A x).card) ≤ _
  rw [← card_biUnion disj]
  exact card_le_card sub

include size linear cap eitherKind limit degree bounds in
theorem ordinaryLower : 6 * ((reg B).card + 12) ≤ cut B (ordinary B) (ordinary B) := by
  have weight : (reg B).card + 12 ≤ ∑ x ∈ tops B, (h B x - 2) := by
    have t : (∑ x ∈ reg B, h B x) ≤
        ∑ x ∈ reg B, (2 + if 5 ≤ h B x then h B x - 2 else 0) := by
      refine sum_le_sum ?_
      intro x hx
      have d : h B x ≤ 2 ∨ 5 ≤ h B x := (eitherKind x hx).imp_right And.left
      split <;> omega
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] at t
    change _ ≤ (reg B).card * 2 + (tops B).sum (fun x => h B x - 2) at t
    omega
  have lo : (∑ x ∈ tops B, 6 * (h B x - 2)) ≤ ∑ x ∈ tops B, ∑ y ∈ ordinary B,
      if y ∈ side B x then (side B x ∩ neighborhood B y).card else 0 := by
    refine sum_le_sum ?_
    intro x hx
    obtain ⟨r,hi⟩ := top B eitherKind hx
    obtain ⟨c,s⟩ := facts B size linear cap eitherKind limit x hx
    rw [sum_ite_mem,inter_eq_right.mpr s]
    have b := limit x r
    by_cases hh : h B x ≤ 5
    · have t : 18 ≤ ∑ y ∈ side B x, (side B x ∩ neighborhood B y).card := hi.2.2.2
      exact le_trans (by omega) t
    have h6 : h B x = 6 := by omega
    have eq := eq_of_subset_of_card_le (show side B x ⊆ neighborhood B x from sdiff_subset)
      (show (neighborhood B x).card ≤ (side B x).card by rw [sizeSix B size linear x r,c,h6])
    rw [eq,h6]
    have t := weakPairIdentity B size linear cap (fun y => le_trans (by decide) (degree y).1) x r
    have z := chooseDelta B x (by omega)
    rw [ite_eq_right (show delta B x ≠ 2 by omega)] at z
    have z' : (∑ i, (j B x i).choose 2) = 0 := by omega
    rw [z',h6,mul_zero,add_zero] at t
    exact t.le
  rw [sum_comm (s := tops B) (t := ordinary B),← mul_sum] at lo
  exact (Nat.mul_le_mul_left 6 weight).trans (lo.trans
    (sum_le_sum fun y _ => charge B size linear cap eitherKind limit degree y))


include degree in
theorem incidence (S : Finset Pt) : S.card =
    (reg B ∩ S).card + (ordinary B ∩ S).card + (exc B ∩ S).card ∧
    (∑ y ∈ S, deficit B y) = (ordinary B ∩ S).card + 2 * (exc B ∩ S).card := by
  have h (y : Pt) : 1 = (if y ∈ reg B then 1 else 0) + (if y ∈ ordinary B then 1 else 0) +
      (if y ∈ exc B then 1 else 0) ∧ deficit B y =
      (if y ∈ ordinary B then 1 else 0) + 2 * (if y ∈ exc B then 1 else 0) := by
    have := degree y
    have hy : y ∈ ordinary B ↔ deficit B y = 1 := ⟨fun p => (mem_filter.mp p).2,
      fun p => mem_filter.mpr ⟨mem_univ _,p⟩⟩
    simp only [reg,hy,exc,mem_filter,mem_univ,true_and,deficit]
    split_ifs <;> omega
  have p := sum_congr (s₁ := S) rfl fun y _ => (h y).1
  have q := sum_congr (s₁ := S) rfl fun y _ => (h y).2
  simp only [sum_add_distrib, ← mul_sum, sum_ite_mem S (reg B) (fun _ => 1),
    sum_ite_mem S (ordinary B) (fun _ => 1), sum_ite_mem S (exc B) (fun _ => 1),
    inter_comm S, sum_const, nsmul_eq_mul,Nat.cast_id,mul_one] at p q
  exact ⟨p,q⟩

include degree in
theorem cutTotal (S : Finset Pt) :
    (∑ x ∈ S, (neighborhood B x).card) =
      cut B S (reg B) + cut B S (ordinary B) + cut B S (exc B) := by
  have t := sum_congr (s₁ := S) rfl fun x _ => (incidence B degree (neighborhood B x)).1
  rw [sum_add_distrib,sum_add_distrib] at t
  exact t

include size linear cap eitherKind limit degree in
theorem rare : cut B (reg B) (exc B) + (tops B).card ≤ (reg B).card := by
  have t : (∑ x ∈ reg B, ((exc B ∩ neighborhood B x).card +
      if 5 ≤ h B x then 1 else 0)) ≤ ∑ _x ∈ reg B, 1 := by
    refine sum_le_sum ?_
    intro x hx
    have hb : h B x = (ordinary B ∩ neighborhood B x).card + 2 *
        (exc B ∩ neighborhood B x).card := (incidence B degree (neighborhood B x)).2
    split
    · rename_i high
      obtain ⟨c,s⟩ := facts B size linear cap eitherKind limit x (mem_filter.mpr ⟨hx,high⟩)
      have m : (side B x).card ≤ (ordinary B ∩ neighborhood B x).card :=
        card_le_card (subset_inter s sdiff_subset)
      omega
    · rename_i high
      have low := (eitherKind x hx).resolve_right (fun h => high h.1)
      omega
  rw [sum_add_distrib,← card_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at t
  exact t

include degree in
theorem numExc : defect B = (exc B).card := by
  unfold defect exc
  rw [card_filter]
  refine sum_congr rfl ?_
  intro y _
  have d := degree y
  have vals : ∀ x : Fin 7, 4 ≤ x.val → (6 - x.val).choose 2 =
      (if x.val = 4 then 1 else 0) := by decide
  exact vals ⟨_,Nat.lt_succ_of_le d.2⟩ d.1

include size linear cap eitherKind limit degree bounds in
theorem contradiction (large : 3 ≤ defect B) : False := by
  have co := cutTotal B degree (ordinary B)
  have ce := cutTotal B degree (exc B)
  have o (x : Pt) (hx : x ∈ ordinary B) : (neighborhood B x).card = 12 := by
    have d : deficit B x = 1 := (mem_filter.mp hx).2
    unfold deficit at d
    have := pencilCoverage B size linear x (by omega)
    omega
  have e (x : Pt) (hx : x ∈ exc B) : (neighborhood B x).card = 18 := by
    have d : (pencil B x).card = 4 := (mem_filter.mp hx).2
    have := pencilCoverage B size linear x (by omega)
    omega
  rw [sum_congr rfl o,sum_const,nsmul_eq_mul,Nat.cast_id,swapCut B (ordinary B) (reg B)] at co
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,Nat.cast_id,swapCut B (exc B) (reg B),
    swapCut B (exc B) (ordinary B)] at ce
  have cw : ∑ x ∈ reg B, h B x = cut B (reg B) (ordinary B) + 2 * cut B (reg B) (exc B) := by
    have v := sum_congr (s₁ := reg B) rfl fun x _ => (incidence B degree (neighborhood B x)).2
    rw [sum_add_distrib,← mul_sum] at v
    exact v
  have n := (incidence B degree univ).2
  rw [inter_univ,inter_univ,deficitTotal B size cap] at n
  have r := regularCount B size degree
  have a := rare B size linear cap eitherKind limit degree
  have b := topCount B size cap eitherKind limit bounds
  have c := ordinaryLower B size linear cap eitherKind limit bounds degree
  have z := numExc B degree
  have ee := cutSimple B degree (exc B)
  by_cases t : (exc B).card = 3
  · rw [t] at ee
    omega
  · omega

end Wider

open Wider in
theorem manyImpossible' (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (cap : ∀ x, (pencil B x).card ≤ 6)
    (large : 3 ≤ defect B)
    (eitherKind : ∀ x ∈ reg B, h B x ≤ 2 ∨ nearHi B x)
    (limit : ∀ x ∈ reg B, h B x + delta B x ≤ 6)
    (bounds : 3 * (reg B).card + 12 ≤ ∑ x ∈ reg B, h B x) : False :=
  contradiction B size linear cap eitherKind limit bounds
    (fun x => ⟨minDegree B size linear cap eitherKind limit bounds x,cap x⟩) large
end Packing43
#print axioms Packing43.manyImpossible'
