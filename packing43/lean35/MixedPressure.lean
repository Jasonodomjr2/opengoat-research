import MixedCost

/- Jasonodomjr2 with ChatGPT. Double counting class sizes and cuts. -/
namespace Packing43.Mixed
open Finset

variable (B : Blocks) (C : Finset Pt) (R : Finset Ix)

def part (z : Pt) := R ∩ pencil B z
def big := C.filter fun z => (part B R z).card = 5

theorem partMiss (z : Pt) : pairMiss B (part B R z) (part B R z) = 0 := by
  refine sum_eq_zero fun i hi => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro j hj
  obtain ⟨hj,h⟩ := mem_filter.mp hj
  exact (card_ne_zero.mpr ⟨z,mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hi).2).2,
    (mem_filter.mp (mem_inter.mp hj).2).2⟩⟩) h

theorem mass (rare : (R.filter fun i => (C ∩ B i).card = 0).card ≤ 1) :
    R.card ≤ (∑ z ∈ C, (part B R z).card) + 1 := by
  have q : ∀ z, part B R z = R.filter fun i => z ∈ B i := by
    intro z
    ext i
    simp [part,pencil]
  simp_rw [q]
  have h : R.card ≤ (∑ i ∈ R, ∑ z ∈ C, if z ∈ B i then 1 else 0) +
      (R.filter fun i => (C ∩ B i).card = 0).card := by
    rw [card_filter,← sum_add_distrib]
    have c : R.card = ∑ _i ∈ R, (1:ℕ) := by simp
    rw [c]
    refine sum_le_sum ?_
    intro i _
    have e : ∑ z ∈ C, (if z ∈ B i then 1 else 0) = (C ∩ B i).card := by
      rw [←card_filter]
      congr 1
    rw [e]
    split <;> omega
  simp_rw [card_filter]
  rw [sum_comm]
  exact le_trans h (Nat.add_le_add_left rare _)

theorem heavyLower (four : C.card = 4)
    (rare : (R.filter fun i => (C ∩ B i).card = 0).card ≤ 1)
    (lim : ∀ z ∈ C, (part B R z).card ≤ 5) :
    R.card ≤ 17 + (big B C R).card := by
  have p : (∑ z ∈ C, (part B R z).card) ≤
      ∑ z ∈ C, (4 + (if (part B R z).card = 5 then 1 else 0) : ℕ) := by
    refine sum_le_sum ?_
    intro z hz
    have := lim z hz
    split <;> omega
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← card_filter,four] at p
  have h := mass B C R rare
  unfold big
  omega

theorem sumParts (A : Finset Pt) (sub : A ⊆ C)
    (unique : ∀ i ∈ R, (C ∩ B i).card ≤ 1) (f : Ix → ℕ) :
    (∑ z ∈ A, ∑ i ∈ part B R z, f i) = ∑ i ∈ A.biUnion (part B R), f i := by
  symm
  apply sum_biUnion
  intro z hz w hw ne
  refine disjoint_left.mpr ?_
  intro i hi hj
  have ui := unique i (mem_inter.mp hi).1
  apply ne
  exact card_le_one.mp ui z (mem_inter.mpr ⟨sub hz,(mem_filter.mp (mem_inter.mp hi).2).2⟩)
    w (mem_inter.mpr ⟨sub hw,(mem_filter.mp (mem_inter.mp hj).2).2⟩)

theorem cutPressure (A : Finset Pt) (sub : A ⊆ C)
    (unique : ∀ i ∈ R, (C ∩ B i).card ≤ 1)
    (pair : ∀ z ∈ A, ∀ w ∈ A, z ≠ w → pairMiss B (part B R z) (part B R w) ≤ 2) :
    let s := ∑ z ∈ A, pairMiss B (part B R z) R
    s ≤ edges2 B R ∧ 2 * s ≤ edges2 B R + 2 * A.card * (A.card - 1) := by
  intro s
  let W := A.biUnion (part B R)
  have ss : s = pairMiss B W R := sumParts B C R A sub unique (fun i => (R.filter fun j => (B i ∩ B j).card = 0).card)
  have wr : W ⊆ R := by
    intro i hi
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hi
    exact (mem_inter.mp hz).1
  have inside : pairMiss B W W ≤ 2 * A.card * (A.card - 1) := by
    have one : ∀ z ∈ A, pairMiss B (part B R z) W ≤ 2 * (A.card - 1) := by
      intro z hz
      rw [pairMissSym]
      have t : pairMiss B W (part B R z) = ∑ w ∈ A,
          pairMiss B (part B R w) (part B R z) := by
        unfold pairMiss
        rw [sumParts B C R A sub unique]
      rw [t,←sum_erase_add _ _ hz,partMiss,add_zero]
      have b : (∑ w ∈ A.erase z, pairMiss B (part B R w) (part B R z)) ≤
          ∑ _w ∈ A.erase z, (2:ℕ) := sum_le_sum fun w hw =>
            pair w (mem_erase.mp hw).2 z hz (mem_erase.mp hw).1
      simpa [card_erase_of_mem hz,mul_comm] using b
    have e : pairMiss B W W = ∑ z ∈ A, pairMiss B (part B R z) W := by
      unfold pairMiss
      rw [sumParts B C R A sub unique]
    rw [e]
    have b := sum_le_sum one
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at b
    rw [← mul_assoc, mul_comm A.card] at b
    exact b
  have p := pairMissSplit B R W R wr
  have q := pairMissSplit B R W W wr
  have r := pairMissSplit B R W (R \ W) wr
  rw [pairMissSym B R W] at q
  rw [pairMissSym B R (R \ W), pairMissSym B W (R \ W)] at r
  change s ≤ pairMiss B R R ∧ 2 * s ≤ pairMiss B R R + 2 * A.card * (A.card-1)
  omega


theorem pickClass (four : C.card = 4)
    (rare : (R.filter fun i => (C ∩ B i).card = 0).card ≤ 1)
    (unique : ∀ i ∈ R, (C ∩ B i).card ≤ 1)
    (lim : ∀ z ∈ C, (part B R z).card ≤ 5)
    (many : 18 ≤ R.card)
    (budget : edges2 B R + 62 ≤ 4 * R.card)
    (bottom : R.card = 18 → 3 ≤ (big B C R).card)
    (pair : ∀ z ∈ big B C R, ∀ w ∈ big B C R, z ≠ w →
      pairMiss B (part B R z) (part B R w) ≤ 2) :
    ∃ z ∈ C, (part B R z).card = 5 ∧ pairMiss B (part B R z) R + 15 ≤ R.card := by
  have low := heavyLower B C R four rare lim
  have high : (big B C R).card ≤ 4 := (card_le_card (filter_subset _ C)).trans four.le
  obtain ⟨p,q⟩ := cutPressure B C R (big B C R) (filter_subset _ C) unique pair
  by_contra h
  have t : (∑ _z ∈ big B C R, (R.card - 14)) ≤
      ∑ z ∈ big B C R, pairMiss B (part B R z) R := by
    refine sum_le_sum ?_
    intro z hz
    obtain ⟨zC,sz⟩ := mem_filter.mp hz
    have ng : ¬pairMiss B (part B R z) R + 15 ≤ R.card := fun e => h ⟨z,zC,sz,e⟩
    omega
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at t
  have bot : R.card ≠ 18 ∨ 3 ≤ (big B C R).card :=
    or_iff_not_imp_left.mpr fun he => bottom (not_not.mp he)
  have c : (big B C R).card = 1 ∨ (big B C R).card = 2 ∨ (big B C R).card = 3 ∨
      (big B C R).card = 4 := by omega
  rcases c with c|c|c|c <;> rw [c] at t q <;> omega

end Packing43.Mixed
#print axioms Packing43.Mixed.pickClass
