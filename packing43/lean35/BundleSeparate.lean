import Bundle

/- Jasonodomjr2 with ChatGPT. Distinct bundles cannot share a point. -/
namespace Packing43.Upgrade.ThirtyFour.Matching
open Finset
variable (B : Idx → Finset Pt)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (cap : ∀ x, (pen B x).card ≤ 6)
  (matchg : ∀ i, g B i ≤ 1)
  (excess : (∑ x, z B x) ≤ 1)
  (hits : ∀ P, Bundle B P → ∀ i, g B i = 1 → (B i ∩ P).card = 1)

theorem onePerRow (P : Finset Pt) (hp : Bundle B P) (i : Idx) : (P ∩ B i).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ap,ai⟩ := mem_inter.mp ha
  obtain ⟨bp,bi⟩ := mem_inter.mp hb
  by_contra ne
  have e : (pen B a ∩ pen B b).card = 0 := (mem_filter.mp (hp.2.1 a ap b bp ne)).2
  exact (card_pos.mpr ⟨i,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ai⟩,
    mem_filter.mpr ⟨mem_univ _,bi⟩⟩⟩).ne' e

include size linear cap matchg excess hits in
theorem bundleQ (P : Finset Pt) (hp : Bundle B P) : ∀ x ∈ P, q B x = 5 := by
  obtain ⟨_,_,total,regq,_⟩ := equalityCase B size linear cap matchg excess
  have up : ∀ x ∈ P, q B x ≤ 5 := by
    intro x _
    by_cases e : (pen B x).card = 6
    · exact le_of_eq (regq _ (mem_filter.mpr ⟨mem_univ _,e⟩))
    have b : q B x ≤ ∑ _i ∈ pen B x, 1 := sum_le_sum fun i _ => matchg i
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at b
    have := cap x
    omega
  have eq : (∑ x ∈ P, q B x) = ∑ i, (P ∩ B i).card * g B i :=
    weightedIncidences P univ B (g B)
  apply (sum_eq_sum_iff_of_le up).mp
  rw [eq,sum_const,nsmul_eq_mul,Nat.cast_id,hp.1,show 6 * 5 = 30 from rfl,← total]
  apply sum_congr rfl
  intro i _
  by_cases h : g B i = 1
  · rw [inter_comm,hits P hp i h,one_mul]
  have n : g B i = 0 := by have := matchg i; omega
  simp [n]

include size linear cap matchg excess hits in
theorem sharedBound (P : Finset Pt) (hp : Bundle B P) (Q : Finset Pt) (hq : Bundle B Q)
    (x : Pt) (xp : x ∈ P) (xq : x ∉ Q) :
    5 ≤ (Q \ P).card ∧ ((Q \ P).card = 5 →
      ∀ i ∈ pen B x, g B i = 0 → (Q ∩ B i).card = 0) := by
  have row (i : Idx) (hi : i ∈ pen B x) :
      (Q ∩ B i).card = ((Q \ P) ∩ B i).card := by
    congr 1
    ext y
    simp only [mem_inter,mem_sdiff]
    refine ⟨fun h => ⟨⟨h.1,?_⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    intro yp
    have e := card_le_one.mp (onePerRow B P hp i) x
      (mem_inter.mpr ⟨xp,(mem_filter.mp hi).2⟩) y (mem_inter.mpr ⟨yp,h.2⟩)
    exact xq (e ▸ h.1)
  have ub : (∑ i ∈ pen B x, (Q ∩ B i).card) ≤ (Q \ P).card := by
    rw [sum_congr rfl row]
    have eq := weightedIncidences (Q \ P) (pen B x) B (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at eq
    rw [← eq]
    calc
      _ ≤ ∑ _y ∈ Q \ P, 1 := by
        refine sum_le_sum ?_
        intro y hy
        have z : (pen B x).filter (fun i => y ∈ B i) = pen B x ∩ pen B y := by
          ext i; simp [pen]
        rw [z]
        exact dualLinear B linear x y (fun e => (mem_sdiff.mp hy).2 (e ▸ xp))
      _ = _ := by simp
  have lo : ∀ i ∈ pen B x, g B i ≤ (Q ∩ B i).card := by
    intro i _
    by_cases h : g B i = 1
    · rw [inter_comm,hits Q hq i h,h]
    have := matchg i
    omega
  have t := sum_le_sum lo
  have eq : ∑ i ∈ pen B x, g B i = 5 := bundleQ B size linear cap matchg excess hits P hp x xp
  refine ⟨by omega,?_⟩
  intro e i hi g0
  exact ((sum_eq_sum_iff_of_le lo).mp (by omega) i hi).symm.trans g0

include size linear cap matchg excess hits in
theorem bundleApart (P : Finset Pt) (hp : Bundle B P) (Q : Finset Pt) (hq : Bundle B Q)
    (ne : P ≠ Q) : Disjoint P Q := by
  obtain ⟨x,xp,xq⟩ := Set.not_subset.mp (show ¬ (P : Set Pt) ⊆ Q from
    fun h => ne (eq_of_subset_of_card_le (show P ⊆ Q from h) (by rw [hp.1,hq.1])))
  obtain ⟨bound,_⟩ := sharedBound B size linear cap matchg excess hits P hp Q hq x xp xq
  by_contra nd
  obtain ⟨a,ap,aq⟩ := not_disjoint_iff.mp nd
  have one : 0 < (Q ∩ P).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨aq,ap⟩⟩
  have card := card_sdiff_add_card_inter Q P
  have cq := hq.1
  have ce : (Q \ P).card = 5 := by omega
  have un : (P ∪ Q).card = 11 := by
    have := card_union_add_card_inter P Q
    rw [inter_comm] at this
    have := hp.1
    omega
  have small (w : Pt) (wr : w ∈ good B) (wp : w ∈ P) (wq : w ∈ Q) : False := by
    have sub (R : Finset Pt) (hr : Bundle B R) (m : w ∈ R) : R ⊆ insert w (near B w) := by
      intro y hy
      by_cases eq : w = y
      · exact mem_insert.mpr (Or.inl eq.symm)
      exact mem_insert.mpr (Or.inr (hr.2.1 w m y hy eq))
    have n := card_le_card (union_subset (sub P hp wp) (sub Q hq wq))
    have := card_insert_le w (near B w)
    have := cover B size linear w wr
    omega
  let U := (good B ∩ P) ∪ (good B ∩ Q)
  have six : 6 ≤ U.card := by
    have dj : Disjoint (good B ∩ P) (good B ∩ Q) :=
      disjoint_left.mpr fun w h k => small w (mem_inter.mp h).1 (mem_inter.mp h).2 (mem_inter.mp k).2
    unfold U
    rw [card_union_of_disjoint dj]
    have := hp.2.2
    have := hq.2.2
    omega
  have ureg : U ⊆ good B := union_subset inter_subset_left inter_subset_left
  have high (i : Idx) (hi : g B i = 0) : (U ∩ B i).card ≤ 1 := by
    by_cases none : (good B ∩ P) ∩ B i = ∅
    · have sub : U ∩ B i ⊆ Q ∩ B i := by
        intro y hy
        obtain ⟨m,l⟩ := mem_inter.mp hy
        rcases mem_union.mp m with p|q
        · exact False.elim (notMem_empty y (none ▸ mem_inter.mpr ⟨p,l⟩))
        exact mem_inter.mpr ⟨(mem_inter.mp q).2,l⟩
      exact (card_le_card sub).trans (onePerRow B Q hq i)
    obtain ⟨y,m⟩ := nonempty_iff_ne_empty.mpr none
    obtain ⟨p,yi⟩ := mem_inter.mp m
    obtain ⟨yr,yp⟩ := mem_inter.mp p
    have free := (sharedBound B size linear cap matchg excess hits P hp Q hq y yp
      (small y yr yp)).2 ce i (mem_filter.mpr ⟨mem_univ _,yi⟩) hi
    have sub : U ∩ B i ⊆ P ∩ B i := by
      intro z hz
      obtain ⟨m,l⟩ := mem_inter.mp hz
      rcases mem_union.mp m with h|h
      · exact mem_inter.mpr ⟨(mem_inter.mp h).2,l⟩
      exact False.elim ((card_pos.mpr ⟨z,mem_inter.mpr ⟨(mem_inter.mp h).2,l⟩⟩).ne' free)
    exact (card_le_card sub).trans (onePerRow B P hp i)
  obtain ⟨_,_,total,regq,_⟩ := equalityCase B size linear cap matchg excess
  have sum : (∑ i, (U ∩ B i).card) = U.card * 6 := by
    have t := weightedIncidences U univ B (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at t
    rw [← t]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using!
      (sum_congr rfl fun w hw => show (pen B w).card = 6 from (mem_filter.mp (ureg hw)).2)
  have paid : (∑ i, (U ∩ B i).card * g B i) = U.card * 5 := by
    rw [← weightedIncidences U univ B (g B)]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using!
      (sum_congr rfl fun w hw => regq w (ureg hw))
  have fin : ∑ i, ((U ∩ B i).card + g B i) ≤ ∑ i, ((U ∩ B i).card * g B i + 1) := by
    apply sum_le_sum
    intro i _
    have := matchg i
    rcases Nat.eq_zero_or_pos (g B i) with z|z
    · rw [z,mul_zero]; have := high i z; omega
    rw [show g B i = 1 by omega,mul_one]
  rw [sum_add_distrib,sum_add_distrib,sum,total,paid,sum_const,card_fin,nsmul_eq_mul,Nat.cast_id] at fin
  omega
end Packing43.Upgrade.ThirtyFour.Matching

namespace Packing43.Upgrade.ThirtyFour.Matching
open Finset
theorem bundleDisjoint (B : Idx → Finset Pt)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (cap : ∀ x, (pen B x).card ≤ 6)
  (matchg : ∀ i, g B i ≤ 1)
  (excess : (∑ x, z B x) ≤ 1)
  (P : Finset Pt) (hp : Bundle B P) (Q : Finset Pt) (hq : Bundle B Q)
  (ne : P ≠ Q) : Disjoint P Q :=
  bundleApart B size linear cap matchg excess (bundleMeets B size linear cap matchg excess)
    P hp Q hq ne
end Packing43.Upgrade.ThirtyFour.Matching
#print axioms Packing43.Upgrade.ThirtyFour.Matching.bundleDisjoint
