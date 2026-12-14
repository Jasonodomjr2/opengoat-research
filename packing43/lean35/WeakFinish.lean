import WeakDefs

/- Jasonodomjr2 with ChatGPT. Local alternatives imply a global contradiction.
   Count low-weight points by pairs on blocks. Count high-weight points by
   missed pairs of nonregular points. -/
namespace Packing43
open Finset
namespace Weak
variable (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
    (few : (exc B).card ≤ 2)
    (quad : noQuad B)
    (eitherKind : ∀ x ∈ reg B, nearHi B x ∨ nearLo B x)

def low : Finset Pt := (reg B).filter fun x => h B x ≤ 2

def owners (i : Ix) := (low B).filter fun x =>
    j B x i = 3 ∧ 2 ≤ ((reg B ∩ neighborhood B x) ∩ B i).card

include size linear in
theorem ownerPairs (i : Ix) : (owners B i).card ≤ (reg B ∩ B i).card.choose 2 := by
  have pair : ∀ x : ↥(owners B i), ∃ P : Finset Pt,
      P ⊆ (reg B ∩ neighborhood B x.val) ∩ B i ∧ P.card = 2 := by
    intro x
    have t := (mem_filter.mp x.property).2.2
    obtain ⟨P,_,sub,c⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) t
    exact ⟨P,sub,c⟩
  choose p hp using pair
  let pick : ↥(owners B i) → ↥((reg B ∩ B i).powersetCard 2) := fun x =>
    ⟨p x, mem_powersetCard.mpr ⟨fun y hy => by
      obtain ⟨m,n⟩ := mem_inter.mp ((hp x).1 hy)
      exact mem_inter.mpr ⟨(mem_inter.mp m).1,n⟩, (hp x).2⟩⟩
  rw [← card_powersetCard]
  apply card_le_card_of_injective (f := pick)
  intro x z he
  have e : p x = p z := congrArg Subtype.val he
  obtain ⟨y,hy,w,hw,ne⟩ := one_lt_card.mp (show 1 < (p x).card by rw [(hp x).2];decide)
  obtain ⟨yr,yi⟩ := mem_inter.mp ((hp x).1 hy)
  obtain ⟨wr,wi⟩ := mem_inter.mp ((hp x).1 hw)
  apply Subtype.ext
  by_contra xz
  have m := commonMiss B size linear y (mem_inter.mp yr).1 w (mem_inter.mp wr).1 ne
    x.val z.val xz (mem_filter.mp (mem_inter.mp yr).2).2 (mem_filter.mp (mem_inter.mp wr).2).2
    (mem_filter.mp (mem_inter.mp (mem_inter.mp ((hp z).1 (e ▸ hy))).1).2).2
    (mem_filter.mp (mem_inter.mp (mem_inter.mp ((hp z).1 (e ▸ hw))).1).2).2
  have pos : 0 < (pencil B y ∩ pencil B w).card := card_pos.mpr
    ⟨i,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,yi⟩,mem_filter.mpr ⟨mem_univ _,wi⟩⟩⟩
  exact pos.ne' m

include size linear degree few in
theorem ownerBound (i : Ix) : 2 * (owners B i).card ≤ 3 * (exc B ∩ B i).card := by
  rcases (owners B i).eq_empty_or_nonempty with e | ⟨x,hx⟩
  · simp [e]
  have hx' := (mem_filter.mp (mem_filter.mp hx).1).1
  have j3 := (mem_filter.mp hx).2.1
  have xi : x ∉ B i := by
    intro m
    rw [j, onPencil B x i m] at j3
    contradiction
  have offx : i ∈ off B x := mem_sdiff.mpr ⟨mem_univ _,fun t => xi (mem_filter.mp t).2⟩
  rw [jCount B size linear x hx' i offx] at j3
  have g : 3 ≤ disjointCount B i := by
    rw [← j3]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have up := (card_le_card (inter_subset_left (s₁ := exc B) (s₂ := B i))).trans few
  have bal := blockBalance B size linear degree i
  have t := ownerPairs B size linear i
  have tab : ∀ r : Fin 4, ∀ z : Fin 3, r.val ≤ 1 + z.val →
      2 * r.val.choose 2 ≤ 3 * z.val := by decide
  have h := tab ⟨(reg B ∩ B i).card, by omega⟩ ⟨(exc B ∩ B i).card, by omega⟩ (by dsimp;omega)
  exact (Nat.mul_le_mul_left _ t).trans h

include eitherKind in
theorem lowKind (x : Pt) (hx : x ∈ low B) : nearLo B x := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  exact (eitherKind x h1).resolve_left (fun t => by have := t.1; omega)

include size linear degree few eitherKind in
theorem lowCard : (low B).card ≤ 12 := by
  have sub : low B ⊆ univ.biUnion (owners B) := by
    intro x hx
    obtain ⟨i,hi⟩ := (lowKind B eitherKind x hx).2.2.2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,hi⟩⟩
  have hi := (card_le_card sub).trans card_biUnion_le
  have bound := sum_le_sum (s := univ) fun i _ => ownerBound B size linear degree few i
  rw [← mul_sum,← mul_sum,constantDegreeIncidences (exc B) B 4 (fun x hx => (mem_filter.mp hx).2)] at bound
  omega

include degree eitherKind in
theorem lowClosed {x y : Pt} (hx : x ∈ low B) (hy : y ∈ reg B)
    (m : missed B x y) : y ∈ low B := by
  refine mem_filter.mpr ⟨hy,?_⟩
  rcases eitherKind y hy with high | lo
  · have xr := (mem_filter.mp hx).1
    have xny : x ∈ reg B ∩ neighborhood B y :=
      mem_inter.mpr ⟨xr,mem_filter.mpr ⟨mem_univ _,missSym B x y m⟩⟩
    have n := high.2.2.1 x xny
    rw [inter_comm] at n
    obtain ⟨z,hz⟩ := card_pos.mp ((lowKind B eitherKind x hx).2.2.1 y
      (mem_inter.mpr ⟨hy,mem_filter.mpr ⟨mem_univ _,m⟩⟩) n)
    obtain ⟨z1,z2⟩ := mem_inter.mp hz
    have xz := card_le_one.mp high.2.1 x xny z (mem_inter.mpr ⟨(mem_inter.mp z1).1,z2⟩)
    have mm := (mem_filter.mp (mem_inter.mp z1).2).2
    rw [← xz] at mm
    exact False.elim (missIrr B degree x mm)
  · exact lo.1

include size linear quad in
theorem uniqueRegularCommon (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B)
    (ne : x ≠ y) :
    ((reg B ∩ neighborhood B x) ∩ neighborhood B y).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro z hz w hw
  obtain ⟨zt,zw⟩ := mem_inter.mp hz
  obtain ⟨wt,ww⟩ := mem_inter.mp hw
  obtain ⟨zr,zx⟩ := mem_inter.mp zt
  obtain ⟨wr,wx⟩ := mem_inter.mp wt
  have xz := (mem_filter.mp zx).2
  have xw := (mem_filter.mp wx).2
  have yz := (mem_filter.mp zw).2
  have yw := (mem_filter.mp ww).2
  by_contra dist
  have mzw := commonMiss B size linear z zr w wr dist x y ne xz xw yz yw
  have mxy := commonMiss B size linear x hx y hy ne z w dist (missSym B _ _ xz)
    (missSym B _ _ yz) (missSym B _ _ xw) (missSym B _ _ yw)
  exact quad x hx y hy z zr w wr mxy xz xw yz yw mzw

include size linear degree few eitherKind quad in
theorem everyHigh (x : Pt) (hx : x ∈ reg B) : nearHi B x := by
  refine (eitherKind x hx).resolve_right ?_
  intro hx'
  have xl : x ∈ low B := mem_filter.mpr ⟨hx,hx'.1⟩
  let P := reg B ∩ neighborhood B x
  let T := (low B).erase x
  have cv : (∑ y ∈ P, (T ∩ neighborhood B y).card) =
      ∑ z ∈ T, (P ∩ neighborhood B z).card := by
    simp only [← filterMiss,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun y _ =>
      if_congr ⟨missSym B y z, missSym B z y⟩ rfl rfl
  have lo : ∑ _y ∈ P, 3 ≤ ∑ y ∈ P, (T ∩ neighborhood B y).card := by
    refine sum_le_sum ?_
    intro y hy
    have yr := (mem_inter.mp hy).1
    have yl := lowClosed B degree eitherKind xl yr (mem_filter.mp (mem_inter.mp hy).2).2
    have four := (lowKind B eitherKind y yl).2.1
    have sub : (reg B ∩ neighborhood B y).erase x ⊆ T ∩ neighborhood B y := by
      intro z hz
      obtain ⟨ne,h⟩ := mem_erase.mp hz
      obtain ⟨r,m⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨mem_erase.mpr ⟨ne, lowClosed B degree eitherKind yl r (mem_filter.mp m).2⟩,m⟩
    have b := card_le_card sub
    rw [card_erase_of_mem (show x ∈ reg B ∩ neighborhood B y from mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,
      missSym B x y (mem_filter.mp (mem_inter.mp hy).2).2⟩⟩)] at b
    omega
  have hi : ∑ z ∈ T, (P ∩ neighborhood B z).card ≤ ∑ _z ∈ T, 1 := by
    refine sum_le_sum ?_
    intro z hz
    have t := mem_erase.mp hz
    exact uniqueRegularCommon B size linear quad x hx z (mem_filter.mp t.2).1 t.1.symm
  have ub := lowCard B size linear degree few eitherKind
  have t : T.card = (low B).card - 1 := card_erase_of_mem xl
  have p : 4 ≤ P.card := hx'.2.1
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,cv] at lo
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at hi
  omega

def outside := (univ : Finset Pt) \ reg B
def side (x : Pt) := neighborhood B x \ reg B

theorem sideEq (x : Pt) : side B x = outside B ∩ neighborhood B x := by
  ext y
  simp [side,outside,and_comm]

include size linear in
theorem once (allhi : ∀ x ∈ reg B, nearHi B x) (x y : Pt)
    (hx : x ∈ reg B) (hy : y ∈ reg B) (ne : x ≠ y) :
    (neighborhood B x ∩ neighborhood B y).card ≤ 1 := by
  by_contra t
  obtain ⟨z,hz,w,hw,zw⟩ := one_lt_card.mp (by omega : 1 < (neighborhood B x ∩ neighborhood B y).card)
  have m := commonMiss B size linear x hx y hy ne z w zw
    (missSym B _ _ (mem_filter.mp (mem_inter.mp hz).1).2)
    (missSym B _ _ (mem_filter.mp (mem_inter.mp hz).2).2)
    (missSym B _ _ (mem_filter.mp (mem_inter.mp hw).1).2)
    (missSym B _ _ (mem_filter.mp (mem_inter.mp hw).2).2)
  exact t (le_of_eq ((allhi x hx).2.2.1 y
    (mem_inter.mpr ⟨hy,mem_filter.mpr ⟨mem_univ _,m⟩⟩)))

include size linear degree in
theorem charge (allhi : ∀ x ∈ reg B, nearHi B x) (y : Pt) :
    (∑ x ∈ reg B, if y ∈ side B x then (side B x ∩ neighborhood B y).card else 0) ≤
      (side B y).card := by
  let I := (reg B).filter fun x => y ∈ side B x
  let A := fun x => side B x ∩ neighborhood B y
  have disj : (I : Set Pt).PairwiseDisjoint A := by
    intro x hx w hw xw
    obtain ⟨xr,xs⟩ := mem_filter.mp hx
    obtain ⟨wr,ws⟩ := mem_filter.mp hw
    apply disjoint_left.mpr
    intro z zx zw
    have zxy := mem_inter.mp zx
    have h := card_le_one.mp (once B size linear allhi x w xr wr xw)
      y (mem_inter.mpr ⟨(mem_sdiff.mp xs).1,(mem_sdiff.mp ws).1⟩)
      z (mem_inter.mpr ⟨(mem_sdiff.mp zxy.1).1,(mem_sdiff.mp (mem_inter.mp zw).1).1⟩)
    have m : missed B y z := (mem_filter.mp zxy.2).2
    rw [← h] at m
    exact missIrr B degree y m
  have sub : I.biUnion A ⊆ side B y := by
    intro z hz
    obtain ⟨x,_,h⟩ := mem_biUnion.mp hz
    exact mem_sdiff.mpr ⟨(mem_inter.mp h).2,(mem_sdiff.mp (mem_inter.mp h).1).2⟩
  rw [← sum_filter]
  change (∑ x ∈ I, (A x).card) ≤ _
  rw [← card_biUnion disj]
  exact card_le_card sub

include size linear degree in
theorem impossibleHigh (allhi : ∀ x ∈ reg B, nearHi B x) : False := by
  have lo : ∑ _x ∈ reg B, 18 ≤ ∑ x ∈ reg B, ∑ y ∈ outside B,
      if y ∈ side B x then (side B x ∩ neighborhood B y).card else 0 := by
    refine sum_le_sum ?_
    intro x hx
    have sub : side B x ⊆ outside B :=
      fun y hy => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hy).2⟩
    rw [sum_ite_mem,inter_eq_right.mpr sub]
    exact (allhi x hx).2.2.2
  rw [sum_comm (s := reg B) (t := outside B),sum_const,nsmul_eq_mul,Nat.cast_id] at lo
  have claim := lo.trans (sum_le_sum fun y _ => charge B size linear degree allhi y)
  have cross : ∑ x ∈ reg B, (side B x).card =
      ∑ y ∈ outside B, (reg B ∩ neighborhood B y).card := by
    simp only [sideEq,← filterMiss,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
      if_congr ⟨missSym B x y, missSym B y x⟩ rfl rfl
  have cnt : ∀ x, (side B x).card + (reg B ∩ neighborhood B x).card = (neighborhood B x).card := by
    intro x
    rw [side,inter_comm]
    exact card_sdiff_add_card_inter _ _
  have mix : ∑ _x ∈ reg B, 5 ≤ ∑ x ∈ reg B, (side B x).card := by
    refine sum_le_sum ?_
    intro x hx
    have t := (allhi x hx).2.1
    have c := cnt x
    rw [sizeSix B size linear x hx] at c
    omega
  rw [cross,sum_const,nsmul_eq_mul,Nat.cast_id] at mix
  have inc := sum_congr (s₁ := outside B) rfl fun x _ => cnt x
  rw [sum_add_distrib] at inc
  have ext : (∑ y ∈ outside B, (neighborhood B y).card) ≤
      ∑ y ∈ outside B, (6 + 6 * deficit B y) := by
    refine sum_le_sum ?_
    intro y _
    have t := degree y
    have u := pencilCoverage B size linear y (by omega)
    unfold deficit; omega
  have tots := (sum_le_sum_of_subset (f := deficit B) (subset_univ (outside B))).trans
    (le_of_eq (deficitTotal B size (fun y => (degree y).2)))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at ext
  have n : (outside B).card + (reg B).card = 43 := by
    rw [outside,card_sdiff_add_card_eq_card (subset_univ _),card_fin]
  have m := regularCount B size degree
  omega

include size linear degree few quad eitherKind in
theorem finish : False :=
  impossibleHigh B size linear degree (everyHigh B size linear degree few quad eitherKind)

end Weak
end Packing43
#print axioms Packing43.Weak.finish
