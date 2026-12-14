import WeakDefs

namespace Packing43
open Finset
variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ x, (pencil B x).card ≤ 6)

include size linear cap in
theorem localCommon (x : Pt) (hx : x ∈ reg B)
    (y : Pt) (hy : y ∈ reg B ∩ neighborhood B x)
    (z : Pt) (hz : z ∈ neighborhood B x) (ne : y ≠ z) (covered : ¬ missed B y z) :
    ((neighborhood B x ∩ neighborhood B y) ∩ neighborhood B z).card ≤ deficit B z := by
  let S := neighborhood B y
  have zy : z ∉ S := fun bad => covered (mem_filter.mp bad).2
  have ys := (mem_inter.mp hy).1
  have six : S.card = 6 := sizeSix B size linear y ys
  have low : (∑ _i ∈ pencil B z, (1 : ℕ)) ≤
      ∑ i ∈ pencil B z, ((S ∩ B i).card + if y ∈ B i then 1 else 0) := by
    refine sum_le_sum ?_
    intro i _
    split
    · omega
    · rename_i ho
      exact offPencil B size linear y ys i ho
  have both (v : Pt) : (pencil B z).filter (fun i => v ∈ B i) = pencil B z ∩ pencil B v := by
    ext i
    simp [pencil]
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, sum_add_distrib, ← card_filter, both] at low
  have db := dualLinear B linear z y (Ne.symm ne)
  have count := weightedIncidences S (pencil B z) B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at count
  have upper : (∑ v ∈ S, (((pencil B z).filter fun i => v ∈ B i).card +
      if missed B z v then 1 else 0)) ≤ ∑ _v ∈ S, (1 : ℕ) := by
    refine sum_le_sum ?_
    intro v hv
    have neq : z ≠ v := fun e => zy (e ▸ hv)
    rw [both]
    have := dualLinear B linear z v neq
    unfold missed
    split <;> omega
  rw [sum_add_distrib, count, ← card_filter, filterMiss, sum_const, nsmul_eq_mul, Nat.cast_id,
    six] at upper
  have xmem : x ∈ S ∩ neighborhood B z := mem_inter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _, missSym B _ _ (mem_filter.mp (mem_inter.mp hy).2).2⟩,
     mem_filter.mpr ⟨mem_univ _, missSym B _ _ (mem_filter.mp hz).2⟩⟩
  have sub : (neighborhood B x ∩ neighborhood B y) ∩ neighborhood B z ⊆
      (S ∩ neighborhood B z).erase x := by
    intro v hv
    obtain ⟨u, vz⟩ := mem_inter.mp hv
    obtain ⟨vx, vy⟩ := mem_inter.mp u
    exact mem_erase.mpr ⟨fun e => Large.selfNotMissed B x hx (e ▸ vx), mem_inter.mpr ⟨vy, vz⟩⟩
  have final := card_le_card sub
  rw [card_erase_of_mem xmem] at final
  have := cap z
  unfold deficit
  omega
end Packing43

