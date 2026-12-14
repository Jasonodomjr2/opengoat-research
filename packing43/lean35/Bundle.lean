import Matching34
namespace Packing43.Upgrade.ThirtyFour.Matching
open Finset

def Bundle (B : Idx → Finset Pt) (Q : Finset Pt) : Prop :=
  Q.card = 6 ∧ (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → b ∈ near B a) ∧
    3 ≤ (good B ∩ Q).card


variable (B : Idx → Finset Pt)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (cap : ∀ x, (pen B x).card ≤ 6)
    (matchg : ∀ i, g B i ≤ 1)
    (excess : (∑ x, z B x) ≤ 1)
    (P : Finset Pt) (hp : Bundle B P)

include hp in
theorem bundleOne (i : Idx) : (B i ∩ P).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ai,ap⟩ := mem_inter.mp ha
  obtain ⟨bi,bp⟩ := mem_inter.mp hb
  by_contra ne
  have miss := (mem_filter.mp (hp.2.1 a ap b bp ne)).2
  exact (card_ne_zero.mpr ⟨i,mem_inter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,ai⟩,mem_filter.mpr ⟨mem_univ _,bi⟩⟩⟩) miss

def ordinary := univ.filter fun i => g B i = 1

include size linear cap matchg excess in
theorem ordinaryCard : (ordinary B).card = 30 := by
  have eq : (ordinary B).card = ∑ i, g B i := by
    rw [ordinary, card_filter]
    apply sum_congr rfl
    intro i _
    have := matchg i
    split <;> omega
  rw [eq,(equalityCase B size linear cap matchg excess).2.2.1]

include size linear cap matchg excess in
theorem hasFour : ∃ e, (pen B e).card = 4 := by
  have tot := (equalityCase B size linear cap matchg excess).1
  by_contra bad
  have zero : ∑ x, z B x = 0 := by
    refine sum_eq_zero fun x _ => ?_
    have := loDeg B excess x
    unfold z
    by_contra h
    exact bad ⟨x,by omega⟩
  omega

include size linear cap matchg excess in
theorem specialRows (e : Pt) (he : (pen B e).card = 4) :
    univ \ ordinary B = pen B e := by
  symm
  apply eq_of_subset_of_card_le
  · intro i hi
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    have zero := (equalityCase B size linear cap matchg excess).2.2.2.2 i (mem_filter.mp h).2
    have le : z B e ≤ charge B i :=
      single_le_sum (f:=z B) (fun _ _ => Nat.zero_le _) (mem_filter.mp hi).2
    rw [z,he] at le
    omega
  · rw [card_sdiff_of_subset (subset_univ _),card_fin,ordinaryCard B size linear cap matchg excess,he]

include size linear cap matchg excess in
theorem specialCover (e : Pt) (he : (pen B e).card = 4) (x : Pt) (ne : x ≠ e) :
    x ∈ good B ↔ ∃ i ∈ pen B e, x ∈ B i := by
  constructor
  · intro hx
    have count := (mem_filter.mp hx).2
    have eq := (equalityCase B size linear cap matchg excess).2.2.2.1 x hx
    by_contra bad
    have all : ∑ i ∈ pen B x, g B i = ∑ _i ∈ pen B x, 1 := by
      refine sum_congr rfl fun i hi => ?_
      by_contra h
      refine bad ⟨i,?_,(mem_filter.mp hi).2⟩
      rw [←specialRows B size linear cap matchg excess e he]
      exact mem_sdiff.mpr ⟨mem_univ _,fun ho => h (mem_filter.mp ho).2⟩
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,count] at all
    unfold q at eq
    omega
  · rintro ⟨i,hi,xi⟩
    have ei := (mem_filter.mp hi).2
    have ez : e ∉ good B := by simp [good,he]
    have le : z B e ≤ charge B i :=
      single_le_sum (f:=z B) (fun _ _ => Nat.zero_le _) ei
    rw [z,he] at le
    have gi : g B i = 0 := by
      have := matchg i
      rw [←specialRows B size linear cap matchg excess e he] at hi
      have no : g B i ≠ 1 := fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
      omega
    have sub : good B ∩ B i ⊆ (B i).erase e :=
      fun _ ha => mem_erase.mpr ⟨fun lt => ez (lt ▸ (mem_inter.mp ha).1),(mem_inter.mp ha).2⟩
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_erase_of_mem ei,size]
      have := rowReg B size linear cap i
      omega)
    exact (mem_inter.mp (show x ∈ good B ∩ B i from eq.symm ▸ mem_erase.mpr ⟨ne,xi⟩)).1

include size linear cap matchg excess hp in
theorem bundleNotFour (e : Pt) (he : (pen B e).card = 4) : e ∉ P := by
  intro ep
  obtain ⟨x,hx⟩ := card_pos.mp ((show 0 < 3 by decide).trans_le hp.2.2)
  obtain ⟨xg,xp⟩ := mem_inter.mp hx
  have ne : x ≠ e := by
    intro eq
    have h := (mem_filter.mp xg).2
    rw [eq,he] at h
    omega
  obtain ⟨i,ie,xi⟩ := (specialCover B size linear cap matchg excess e he x ne).mp xg
  exact ne (card_le_one.mp (bundleOne B P hp i) x (mem_inter.mpr ⟨xi,xp⟩)
    e (mem_inter.mpr ⟨(mem_filter.mp ie).2,ep⟩))

include size linear cap matchg excess hp in
theorem bundleSmall : (good B ∩ P).card ≤ 4 := by
  obtain ⟨e,he⟩ := hasFour B size linear cap matchg excess
  have ne := bundleNotFour B size linear cap matchg excess P hp e he
  have sr : ∀ x : ↥(good B ∩ P), ∃ i : ↥(pen B e), x.val ∈ B i.val := by
    intro x
    obtain ⟨xg,xp⟩ := mem_inter.mp x.property
    obtain ⟨i,ie,xi⟩ := (specialCover B size linear cap matchg excess e he x.val
      (fun h => ne (h ▸ xp))).mp xg
    exact ⟨⟨i,ie⟩,xi⟩
  choose pick hit using sr
  rw [←he]
  refine card_le_card_of_injective (f:=pick) fun x y h => Subtype.ext ?_
  refine card_le_one.mp (bundleOne B P hp (pick x).val) x.val
    (mem_inter.mpr ⟨hit x,(mem_inter.mp x.property).2⟩) y.val ?_
  rw [h]
  exact mem_inter.mpr ⟨hit y,(mem_inter.mp y.property).2⟩

include size linear cap matchg excess hp in
theorem bundleMeets (i : Idx) (gi : g B i = 1) : (B i ∩ P).card = 1 := by
  obtain ⟨e,he⟩ := hasFour B size linear cap matchg excess
  have ne := bundleNotFour B size linear cap matchg excess P hp e he
  have q5 (x : Pt) (xp : x ∈ P) : 5 ≤ q B x := by
    by_cases xg : x ∈ good B
    · exact ((equalityCase B size linear cap matchg excess).2.2.2.1 x xg).ge
    have xe : x ≠ e := fun z => ne (z ▸ xp)
    have all : ∑ i ∈ pen B x, g B i = ∑ _i ∈ pen B x, 1 := by
      refine sum_congr rfl fun i hi => ?_
      by_contra h
      refine xg ((specialCover B size linear cap matchg excess e he x xe).mpr
        ⟨i,?_,(mem_filter.mp hi).2⟩)
      rw [←specialRows B size linear cap matchg excess e he]
      exact mem_sdiff.mpr ⟨mem_univ _,fun ho => h (mem_filter.mp ho).2⟩
    have zsum := add_sum_erase univ (z B) (mem_univ e)
    have lb := single_le_sum (f:=z B) (fun _ _ => Nat.zero_le _)
      (show x ∈ univ.erase e from mem_erase.mpr ⟨xe,mem_univ _⟩)
    rw [show z B e = 1 by rw [z,he]] at zsum
    have zx : z B x = 0 := by omega
    unfold z at zx
    unfold q
    rw [all,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    omega
  have lo := sum_le_sum q5
  have w : (∑ x ∈ P, q B x) = ∑ i, (P ∩ B i).card * g B i :=
    weightedIncidences P univ B (g B)
  have upper (k : Idx) (_ : k ∈ (univ : Finset Idx)) :
      (P ∩ B k).card * g B k ≤ g B k :=
    (Nat.mul_le_mul_right _ (show (P ∩ B k).card ≤ 1 by rw [inter_comm]; exact bundleOne B P hp k)).trans (one_mul _).le
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,hp.1,w] at lo
  have eq := (sum_eq_sum_iff_of_le upper).mp (le_antisymm (sum_le_sum upper)
    (by rw [(equalityCase B size linear cap matchg excess).2.2.1]; exact lo)) i (mem_univ i)
  rwa [gi,mul_one,inter_comm] at eq

end Packing43.Upgrade.ThirtyFour.Matching
#print axioms Packing43.Upgrade.ThirtyFour.Matching.bundleMeets
