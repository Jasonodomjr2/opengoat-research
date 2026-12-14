import Cliques
import FourDisjoint

/- Jasonodomjr2 with ChatGPT.
   The external blocks of a maximal regular four-clique meet four triples.
   We show that the triples are disjoint by counting blocks that avoid
   their intersections. -/
namespace Packing43
open Finset

namespace Four

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
  (C : Finset Pt) (cl : Clique B C) (four : C.card = 4)
  (highCommon : ∀ x ∈ reg B, ∀ y ∈ reg B, missed B x y →
    3 ≤ h B x → 3 ≤ h B y → (neighborhood B x ∩ neighborhood B y).card ≤ 3)

def Hits (X : Finset Ix) (P : Finset Pt) : Prop :=
  ∀ k ∈ X, ∃ y ∈ P, y ∈ B k

theorem cover {X : Finset Ix} {P : Finset Pt} (hp : Hits B X P) :
    X.card ≤ ∑ y ∈ P, (X ∩ pencil B y).card := by
  have sub : X ⊆ P.biUnion (fun y => X ∩ pencil B y) := by
    intro k hk
    obtain ⟨y,hy,yk⟩ := hp k hk
    exact mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨hk,mem_filter.mpr ⟨mem_univ _,yk⟩⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

include linear in
theorem pointBound {X : Finset Ix} {P : Finset Pt} (hp : Hits B X P)
    {z : Pt} (hz : z ∉ P) : (X ∩ pencil B z).card ≤ P.card := by
  have sub : Hits B (X ∩ pencil B z) P := fun k hk => hp k (mem_inter.mp hk).1
  have bound : ∀ y ∈ P, ((X ∩ pencil B z) ∩ pencil B y).card ≤ 1 := by
    intro y hy
    have yz : z ≠ y := fun eq => hz (eq.symm ▸ hy)
    exact (card_le_card (inter_subset_inter inter_subset_right (Subset.refl _))).trans
      (dualLinear B linear z y yz)
  have h := sum_le_card_nsmul P (fun y => ((X ∩ pencil B z) ∩ pencil B y).card) 1 bound
  simpa using (cover B sub).trans h

include linear in
theorem boxBound {X : Finset Ix} {P Q : Finset Pt} (hp : Hits B X P)
    (hq : Hits B X Q) (sep : Disjoint P Q) : X.card ≤ P.card * Q.card := by
  have bound : ∀ y ∈ P, (X ∩ pencil B y).card ≤ Q.card := by
    intro y hy
    exact pointBound B linear hq (disjoint_left.mp sep hy)
  have h := sum_le_card_nsmul P (fun y => (X ∩ pencil B y).card) Q.card bound
  simpa using (cover B hp).trans h

/- Split off the blocks meeting P ∩ Q. The rest must meet two disjoint sets. -/
include linear in
theorem overlapBound {X : Finset Ix} {P Q : Finset Pt} (hp : Hits B X P)
    (hq : Hits B X Q) :
    X.card ≤ (∑ y ∈ P ∩ Q, (X ∩ pencil B y).card) +
      (P.card - (P ∩ Q).card) * (Q.card - (P ∩ Q).card) := by
  let S := P ∩ Q
  let Y := S.biUnion (fun y => X ∩ pencil B y)
  have sub : Y ⊆ X := by
    intro k hk
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hk
    exact (mem_inter.mp hy).1
  have rest {T : Finset Pt} (ht : Hits B X T) : Hits B (X \ Y) (T \ S) := by
    intro k hk
    obtain ⟨kx,ky⟩ := mem_sdiff.mp hk
    obtain ⟨y,hy,yk⟩ := ht k kx
    have ys : y ∉ S := fun h => ky (mem_biUnion.mpr
      ⟨y,h,mem_inter.mpr ⟨kx,mem_filter.mpr ⟨mem_univ _,yk⟩⟩⟩)
    exact ⟨y,mem_sdiff.mpr ⟨hy,ys⟩,yk⟩
  have sep : Disjoint (P \ S) (Q \ S) := by
    apply disjoint_left.mpr
    intro y yp yq
    exact (mem_sdiff.mp yp).2 (mem_inter.mpr ⟨(mem_sdiff.mp yp).1,(mem_sdiff.mp yq).1⟩)
  have b := boxBound B linear (rest hp) (rest hq) sep
  rw [card_sdiff_of_subset (show S ⊆ P from inter_subset_left),
      card_sdiff_of_subset (show S ⊆ Q from inter_subset_right)] at b
  have a : Y.card ≤ ∑ y ∈ P ∩ Q, (X ∩ pencil B y).card := card_biUnion_le
  have eq := card_sdiff_add_card_eq_card sub
  exact (eq.symm.trans (Nat.add_comm _ _)).le.trans (Nat.add_le_add a b)

def avoid (X : Finset Ix) (y : Pt) := X \ (X ∩ pencil B y)

theorem avoidCard (X : Finset Ix) (y : Pt) :
    (avoid B X y).card + (X ∩ pencil B y).card = X.card :=
  card_sdiff_add_card_eq_card inter_subset_left

theorem avoidHits {X : Finset Ix} {P : Finset Pt} (hp : Hits B X P) (y : Pt) :
    Hits B (avoid B X y) (P.erase y) := by
  intro k hk
  obtain ⟨kx,ky⟩ := mem_sdiff.mp hk
  obtain ⟨z,hz,zk⟩ := hp k kx
  refine ⟨z,mem_erase.mpr ⟨?_,hz⟩,zk⟩
  rintro rfl
  exact ky (mem_inter.mpr ⟨kx,mem_filter.mpr ⟨mem_univ _,zk⟩⟩)


/- Four disjoint pairs cannot all meet four or more linear blocks.
Each point lies on at most two blocks, hence each pair is used twice
per point. Fixing one block then requires four different companions. -/
include linear four in
theorem binaryBound (X : Finset Ix) (P : Pt → Finset Pt)
    (two : ∀ i ∈ C, (P i).card = 2)
    (hit : ∀ i ∈ C, Hits B X (P i))
    (sep : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (P i) (P j)) :
    X.card < 4 := by
  by_contra bad
  obtain ⟨i,j,hi,hj,ij⟩ := one_lt_card_iff.mp (show 1 < C.card by omega)
  have bound := boxBound B linear (hit i hi) (hit j hj) (sep i hi j hj ij)
  rw [two i hi, two j hj] at bound
  have X4 : X.card = 4 := by omega
  have usedTwice : ∀ a ∈ C, ∀ z ∈ P a, 1 < (X ∩ pencil B z).card := by
    intro a ha z hz
    obtain ⟨b,hb,ba⟩ := exists_mem_ne (show 1 < C.card by omega) a
    have ub : ∀ y ∈ P a, (X ∩ pencil B y).card ≤ 2 := by
      intro y hy
      rw [← two b hb]
      exact pointBound B linear (hit b hb) (disjoint_left.mp (sep a ha b hb ba.symm) hy)
    have lo := cover B (hit a ha)
    rw [← add_sum_erase _ _ hz] at lo
    have up := sum_le_card_nsmul ((P a).erase z) (fun y => (X ∩ pencil B y).card) 2
      (fun y hy => ub y (mem_erase.mp hy).2)
    rw [card_erase_of_mem hz, two a ha] at up
    simp only [nsmul_eq_mul, Nat.cast_id] at up
    omega
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < X.card by omega)
  have companion (a : C) : ∃ e : X.erase d, ∃ z ∈ P a, z ∈ B d ∧ z ∈ B e := by
    obtain ⟨z,hz,zd⟩ := hit a a.property d hd
    obtain ⟨e,he,ed⟩ := exists_mem_ne (usedTwice a a.property z hz) d
    obtain ⟨ex,ep⟩ := mem_inter.mp he
    exact ⟨⟨e,mem_erase.mpr ⟨ed,ex⟩⟩,z,hz,zd,(mem_filter.mp ep).2⟩
  let f : C → X.erase d := fun a => Classical.choose (companion a)
  have inj : Function.Injective f := by
    intro a b eq
    by_contra ne
    have ab : (a : Pt) ≠ b := fun h => ne (Subtype.ext h)
    have ea : ∃ z ∈ P a, z ∈ B d ∧ z ∈ B (f a) := Classical.choose_spec (companion a)
    have eb : ∃ z ∈ P b, z ∈ B d ∧ z ∈ B (f b) := Classical.choose_spec (companion b)
    rw [← eq] at eb
    obtain ⟨z,hz,zd,ze⟩ := ea
    obtain ⟨w,hw,wd,we⟩ := eb
    have de := (mem_erase.mp (f a).property).1.symm
    have zw := card_le_one.mp (linear d (f a) de) z (mem_inter.mpr ⟨zd,ze⟩)
      w (mem_inter.mpr ⟨wd,we⟩)
    exact disjoint_left.mp (sep a a.property b b.property ab) hz (zw.symm ▸ hw)
  have contra := card_le_card_of_injective inj
  rw [card_erase_of_mem hd] at contra
  omega


include cl four in
theorem nine : (exterior B C).card = 9 := by
  have := exteriorCard B C cl
  omega

include size linear degree cl four in
theorem triple (i : Pt) (hi : i ∈ C) : (wSet B C i).card = 3 := by
  have := wSetCard B size linear degree C cl i hi
  omega

include size linear cl in
theorem hits (i : Pt) (hi : i ∈ C) : Hits B (exterior B C) (wSet B C i) := by
  intro k hk
  obtain ⟨z,hz⟩ := one_le_card.mp (exteriorMeets B size linear C cl i hi k hk)
  exact ⟨z,mem_inter.mp hz⟩

theorem inside (i y : Pt) (hi : i ∈ C) (hy : y ∈ wSet B C i) :
    i ∈ C ∩ neighborhood B y :=
  mem_inter.mpr ⟨hi,mem_filter.mpr
    ⟨mem_univ _,missSym B i y (mem_filter.mp (mem_sdiff.mp hy).1).2⟩⟩

include size linear cl in
theorem sharedLow (i j : Pt) (hi : i ∈ C) (hj : j ∈ C) (ij : i ≠ j)
    (y : Pt) (yi : y ∈ wSet B C i) (yj : y ∈ wSet B C j) :
    y ∉ reg B := by
  intro yr
  have le := insideMissRegular B size linear C cl y yr (mem_sdiff.mp yi).2
  exact ij (card_le_one.mp le i (inside B C i y hi yi) j (inside B C j y hj yj))

include size linear degree cl four in
theorem someRegular (i : Pt) (hi : i ∈ C) (small : h B i ≤ 2) :
    ∃ b ∈ wSet B C i, b ∈ reg B := by
  by_contra allLow
  have low : ∀ y ∈ wSet B C i, 1 ≤ deficit B y := by
    intro y hy
    have ne : (pencil B y).card ≠ 6 :=
      fun e => allLow ⟨y,hy,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    have := degree y
    unfold deficit
    omega
  have lo := card_nsmul_le_sum (wSet B C i) (fun y => deficit B y) 1 low
  have up : (∑ y ∈ wSet B C i, deficit B y) ≤ h B i :=
    sum_le_sum_of_subset sdiff_subset
  rw [triple B size linear degree C cl four i hi] at lo
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one] at lo
  omega


include size linear cl four in
theorem privateDegree (i : Pt) (hi : i ∈ C) (y : Pt)
    (yi : y ∈ wSet B C i) (yr : y ∈ reg B) :
    (exterior B C ∩ pencil B y).card = 3 := by
  have lo : 0 < insideMiss B C y := card_pos.mpr ⟨i,inside B C i y hi yi⟩
  have up := insideMissRegular B size linear C cl y yr (mem_sdiff.mp yi).2
  have eq := outsideDegreeEq B linear C cl y (mem_sdiff.mp yi).2
  have py : (pencil B y).card = 6 := (mem_filter.mp yr).2
  change outsideDegree B C y = 3
  omega

include linear cl in
theorem universalDegree (y : Pt) (all : ∀ i ∈ C, y ∈ wSet B C i) (pos : C.Nonempty) :
    (exterior B C ∩ pencil B y).card = (pencil B y).card := by
  obtain ⟨i,hi⟩ := pos
  have cnt : insideMiss B C y = C.card := by
    unfold insideMiss
    rw [eq_of_subset_of_card_le (show C ∩ neighborhood B y ⊆ C from inter_subset_left)
      (card_le_card (fun j hj => inside B C j y hj (all j hj)))]
  have eq := outsideDegreeEq B linear C cl y (mem_sdiff.mp (all i hi)).2
  change outsideDegree B C y = (pencil B y).card
  omega

include size linear degree cl four in
theorem universalUpper (y : Pt) (all : ∀ i ∈ C, y ∈ wSet B C i) :
    (exterior B C ∩ pencil B y).card ≤ 5 := by
  obtain ⟨i,j,hi,hj,ij⟩ := one_lt_card_iff.mp (show 1 < C.card by omega)
  have nr := sharedLow B size linear C cl i j hi hj ij y (all i hi) (all j hj)
  have ne : (pencil B y).card ≠ 6 := fun e => nr (mem_filter.mpr ⟨mem_univ _,e⟩)
  have := degree y
  rw [universalDegree B linear C cl y all ⟨i,hi⟩]
  omega


include cl four highCommon in
theorem oneSmall (i j : Pt) (hi : i ∈ C) (hj : j ∈ C) (ij : i ≠ j)
    (over : 2 ≤ (wSet B C i ∩ wSet B C j).card) :
    h B i ≤ 2 ∨ h B j ≤ 2 := by
  by_cases si : h B i ≤ 2
  · exact Or.inl si
  by_cases sj : h B j ≤ 2
  · exact Or.inr sj
  have := wSetCommon B C cl highCommon i hi j hj ij (by omega) (by omega)
  omega

include size linear degree cl four highCommon in
theorem different (i j : Pt) (hi : i ∈ C) (hj : j ∈ C) (ij : i ≠ j) :
    (wSet B C i ∩ wSet B C j).card ≤ 2 := by
  by_contra bad
  rcases oneSmall B C cl four highCommon i j hi hj ij (by omega) with si | sj
  · obtain ⟨b,hb,br⟩ := someRegular B size linear degree C cl four i hi si
    have ti := triple B size linear degree C cl four i hi
    have eq : wSet B C i ∩ wSet B C j = wSet B C i :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    have bj := (mem_inter.mp (show b ∈ wSet B C i ∩ wSet B C j by rw [eq]; exact hb)).2
    exact sharedLow B size linear C cl i j hi hj ij b hb bj br
  · obtain ⟨b,hb,br⟩ := someRegular B size linear degree C cl four j hj sj
    have tj := triple B size linear degree C cl four j hj
    have eq : wSet B C i ∩ wSet B C j = wSet B C j :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    have bi := (mem_inter.mp (show b ∈ wSet B C i ∩ wSet B C j by rw [eq]; exact hb)).1
    exact sharedLow B size linear C cl i j hi hj ij b bi hb br

/- If two triples overlap, some point occurs on at least four external
blocks. It must then occur in every triple. -/
include size linear degree cl four highCommon in
theorem existsUniversal (i j : Pt) (hi : i ∈ C) (hj : j ∈ C) (ij : i ≠ j)
    (over : 1 ≤ (wSet B C i ∩ wSet B C j).card) :
    ∃ y, ∀ k ∈ C, y ∈ wSet B C k := by
  by_contra none
  let X := exterior B C
  let S := wSet B C i ∩ wSet B C j
  have le : ∀ y ∈ S, (X ∩ pencil B y).card ≤ 3 := by
    intro y _
    by_contra large
    apply none
    refine ⟨y,?_⟩
    intro k hk
    by_contra absent
    have bound := pointBound B linear (hits B size linear C cl k hk) absent
    rw [triple B size linear degree C cl four k hk] at bound
    exact large bound
  have h := sum_le_card_nsmul S (fun y => (X ∩ pencil B y).card) 3 le
  have t := overlapBound B linear (hits B size linear C cl i hi) (hits B size linear C cl j hj)
  rw [nine B C cl four, triple B size linear degree C cl four i hi,
      triple B size linear degree C cl four j hj] at t
  simp only [nsmul_eq_mul,Nat.cast_id] at h
  have lo : 9 ≤ S.card * 3 + (3 - S.card) * (3 - S.card) :=
    t.trans (Nat.add_le_add_right h _)
  have up : S.card ≤ 2 := different B size linear degree C cl four highCommon i j hi hj ij
  change 1 ≤ S.card at over
  have cases : S.card = 1 ∨ S.card = 2 := by omega
  rcases cases with eq | eq <;> rw [eq] at lo <;> omega


/- After removing a universal point y and its incident blocks, at least
four external blocks remain. Each meets every remaining pair. If two
pairs meet in z, at most one block avoids z, so z too is universal. -/
include size linear degree cl four highCommon in
theorem anotherUniversal (y : Pt) (all : ∀ i ∈ C, y ∈ wSet B C i)
    (i j : Pt) (hi : i ∈ C) (hj : j ∈ C) (ij : i ≠ j) (z : Pt)
    (zi : z ∈ (wSet B C i).erase y) (zj : z ∈ (wSet B C j).erase y) :
    ∀ k ∈ C, z ∈ wSet B C k := by
  let X := exterior B C
  let Y := avoid B X y
  let P := fun k => (wSet B C k).erase y
  have two (k : Pt) (hk : k ∈ C) : (P k).card = 2 := by
    unfold P
    rw [card_erase_of_mem (all k hk), triple B size linear degree C cl four k hk]
  have hit (k : Pt) (hk : k ∈ C) : Hits B Y (P k) := avoidHits B (hits B size linear C cl k hk) y
  have lo : 4 ≤ Y.card := by
    have eq : Y.card + (X ∩ pencil B y).card = X.card := avoidCard B X y
    have up : (X ∩ pencil B y).card ≤ 5 := universalUpper B size linear degree C cl four y all
    have nineX : X.card = 9 := nine B C cl four
    omega
  change z ∈ P i at zi
  change z ∈ P j at zj
  have meet : P i ∩ P j = {z} := by
    have sub : P i ∩ P j ⊆ (wSet B C i ∩ wSet B C j).erase y := by
      intro w hw
      obtain ⟨wi,wj⟩ := mem_inter.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp wi).1,mem_inter.mpr
        ⟨(mem_erase.mp wi).2,(mem_erase.mp wj).2⟩⟩
    have ud := card_le_card sub
    rw [card_erase_of_mem (mem_inter.mpr ⟨all i hi,all j hj⟩)] at ud
    have up := different B size linear degree C cl four highCommon i j hi hj ij
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨zi,zj⟩))
      (by rw [card_singleton]; omega)).symm
  have count := overlapBound B linear (hit i hi) (hit j hj)
  rw [meet, sum_singleton, two i hi, two j hj, card_singleton] at count
  intro k hk
  by_contra absent
  have notP : z ∉ P k := fun hz => absent (mem_erase.mp hz).2
  have b := pointBound B linear (hit k hk) notP
  rw [two k hk] at b
  omega


/- Two universal points force a triple of deficit at most two. Its
remaining regular point would need three external blocks. Yet the
two universal points cover the nine external blocks and allow at most
two of them to contain that regular point. -/
include size linear degree cl four highCommon in
theorem uniqueUniversal (y z : Pt) (allY : ∀ i ∈ C, y ∈ wSet B C i)
    (allZ : ∀ i ∈ C, z ∈ wSet B C i) : y = z := by
  by_contra yz
  obtain ⟨i,j,hi,hj,ij⟩ := one_lt_card_iff.mp (show 1 < C.card by omega)
  have over : 1 < (wSet B C i ∩ wSet B C j).card :=
    one_lt_card_iff.mpr ⟨y,z,mem_inter.mpr ⟨allY i hi,allY j hj⟩,
      mem_inter.mpr ⟨allZ i hi,allZ j hj⟩,yz⟩
  have some : ∃ k ∈ C, h B k ≤ 2 := by
    rcases oneSmall B C cl four highCommon i j hi hj ij over with low | low
    · exact ⟨i,hi,low⟩
    · exact ⟨j,hj,low⟩
  obtain ⟨k,hk,small⟩ := some
  obtain ⟨b,bk,br⟩ := someRegular B size linear degree C cl four k hk small
  have lowY := sharedLow B size linear C cl i j hi hj ij y (allY i hi) (allY j hj)
  have lowZ := sharedLow B size linear C cl i j hi hj ij z (allZ i hi) (allZ j hj)
  have sub : ({y,z} : Finset Pt) ⊆ neighborhood B k := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_sdiff.mp (allY k hk)).1
    · exact (mem_sdiff.mp (allZ k hk)).1
  have pair : (∑ x ∈ ({y,z} : Finset Pt), deficit B x) ≤ h B k := sum_le_sum_of_subset sub
  rw [sum_insert (by simp [yz]),sum_singleton] at pair
  have py : (pencil B y).card ≠ 6 := fun e => lowY (mem_filter.mpr ⟨mem_univ _,e⟩)
  have pz : (pencil B z).card ≠ 6 := fun e => lowZ (mem_filter.mpr ⟨mem_univ _,e⟩)
  have dy := degree y
  have dz := degree z
  unfold deficit at pair
  let X := exterior B C
  let Y := X ∩ pencil B y
  let Z := X ∩ pencil B z
  have sy : Y.card = 5 := (universalDegree B linear C cl y allY ⟨i,hi⟩).trans (by omega)
  have sz : Z.card = 5 := (universalDegree B linear C cl z allZ ⟨i,hi⟩).trans (by omega)
  have nx : X.card = 9 := nine B C cl four
  have union : Y ∪ Z = X := by
    have common : (Y ∩ Z).card ≤ 1 := (card_le_card
      (inter_subset_inter inter_subset_right inter_subset_right)).trans (dualLinear B linear y z yz)
    have := card_union_add_card_inter Y Z
    exact eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) (by omega)
  have pairHit : Hits B X {y,z} := by
    intro t ht
    rw [← union] at ht
    rcases mem_union.mp ht with ty | tz
    · exact ⟨y,by simp,(mem_filter.mp (mem_inter.mp ty).2).2⟩
    · exact ⟨z,by simp,(mem_filter.mp (mem_inter.mp tz).2).2⟩
  have notPair : b ∉ ({y,z} : Finset Pt) := by
    intro hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact lowY br
    · exact lowZ br
  have bnd := pointBound B linear pairHit notPair
  have nb : (X ∩ pencil B b).card = 3 := privateDegree B size linear C cl four k hk b bk br
  rw [nb, card_pair yz] at bnd
  omega


include size linear degree cl four highCommon in
theorem disjoint (i : Pt) (hi : i ∈ C) (j : Pt) (hj : j ∈ C) (ij : i ≠ j) :
    Disjoint (wSet B C i) (wSet B C j) := by
  apply disjoint_left.mpr
  intro w wi wj
  have over := one_le_card.mpr (show (wSet B C i ∩ wSet B C j).Nonempty from
    ⟨w,mem_inter.mpr ⟨wi,wj⟩⟩)
  obtain ⟨y,all⟩ := existsUniversal B size linear degree C cl four highCommon i j hi hj ij over
  let X := exterior B C
  let Y := avoid B X y
  let P := fun k => (wSet B C k).erase y
  have two (k : Pt) (hk : k ∈ C) : (P k).card = 2 := by
    unfold P
    rw [card_erase_of_mem (all k hk), triple B size linear degree C cl four k hk]
  have hit (k : Pt) (hk : k ∈ C) : Hits B Y (P k) := avoidHits B (hits B size linear C cl k hk) y
  have sep : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint (P a) (P b) := by
    intro a ha b hb ab
    apply disjoint_left.mpr
    intro z za zb
    have allZ := anotherUniversal B size linear degree C cl four highCommon y all a b ha hb ab z za zb
    exact (mem_erase.mp za).1 (uniqueUniversal B size linear degree C cl four highCommon z y allZ all)
  have up := binaryBound B linear C four Y P two hit sep
  have eq : Y.card + (X ∩ pencil B y).card = X.card := avoidCard B X y
  have le : (X ∩ pencil B y).card ≤ 5 := universalUpper B size linear degree C cl four y all
  have nineX : X.card = 9 := nine B C cl four
  omega

end Four

theorem noQuadOfNoFive (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
    (few : (exc B).card ≤ 2)
    (highCommon : ∀ x ∈ reg B, ∀ y ∈ reg B, missed B x y →
      3 ≤ h B x → 3 ≤ h B y → (neighborhood B x ∩ neighborhood B y).card ≤ 3)
    (noFive : ∀ C, Clique B C → C.card = 5 → False) : noQuad B := by
  by_contra bad
  obtain ⟨C,cl,lo,up⟩ := cliqueOfQuad B degree bad
  by_cases five : C.card = 5
  · exact noFive C cl five
  have four : C.card = 4 := by omega
  exact fourDisjoint B size linear degree few C cl four
    (Four.disjoint B size linear degree C cl four highCommon)

end Packing43
#print axioms Packing43.noQuadOfNoFive

