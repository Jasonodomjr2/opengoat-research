import MixedCost

/- Jasonodomjr2 with ChatGPT. Trim rows outside a fixed class.
   Remove a row incident with a cut edge whenever possible, then
   remove a nonisolated row while any missed pair remains. -/
namespace Packing43.Mixed
open Finset

variable (B : Blocks) (size : ∀ i, (B i).card = 7)

private theorem positiveRow {R T : Finset Ix} (pos : 0 < pairMiss B R T) :
    ∃ i ∈ R, 0 < (T.filter fun k => (B i ∩ B k).card = 0).card := by
  by_contra bad
  push Not at bad
  exact pos.ne' (sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (bad i hi))

private theorem pick {R D : Finset Ix} (sub : D ⊆ R) (meet : pairMiss B D D = 0)
    (less : D.card < R.card) :
    ∃ i ∈ R, i ∉ D ∧
      (pairMiss B D R = 0 ∨ 0 < (D.filter fun k => (B i ∩ B k).card = 0).card) ∧
      (edges2 B R = 0 ∨ 0 < (R.filter fun k => (B i ∩ B k).card = 0).card) := by
  by_cases e : pairMiss B D R = 0
  · by_cases emp : edges2 B R = 0
    · obtain ⟨i,hi,o⟩ := exists_mem_notMem_of_card_lt_card less
      exact ⟨i,hi,o,.inl e,.inl emp⟩
    have q := pairMissSplit B R D R sub
    have pos : 0 < pairMiss B R R := Nat.pos_of_ne_zero emp
    obtain ⟨i,hi,t⟩ := positiveRow B (R:=R \ D) (T:=R) (by omega)
    exact ⟨i,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2,.inl e,.inr t⟩
  have q := pairMissSplit B R D D sub
  rw [pairMissSym B R D] at q
  obtain ⟨i,hi,t⟩ := positiveRow B (R:=R \ D) (T:=D) (by omega)
  exact ⟨i,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2,.inr t,
    .inr (t.trans_le (card_le_card (filter_subset_filter _ sub)))⟩

include size in
theorem trim {R D : Finset Ix} (sub : D ⊆ R) (meet : pairMiss B D D = 0)
    (cap : D.card ≤ 6) (n : 18 ≤ R.card)
    (cut : pairMiss B D R + 15 ≤ R.card)
    (bound : edges2 B R + 62 ≤ 4*R.card) (mx : R.card ≤ 21) :
    ∃ S ⊆ R, D ⊆ S ∧ S.card = 18 ∧ pairMiss B D S ≤ 3 ∧ edges2 B S ≤ 16 := by
  have c : edges2 B R + 20 ≤ 2*R.card := by omega
  clear bound
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases done : R.card = 18
    · exact ⟨R,Subset.rfl,sub,done,by omega,by omega⟩
    obtain ⟨i,hi,off,hit,edge⟩ := pick B sub meet (by omega)
    have cost := edges2_erase B size hi
    have cross : pairMiss B D (R.erase i) +
        (D.filter fun k => (B i ∩ B k).card = 0).card = pairMiss B D R := by
      rw [pairMissSym B D (R.erase i),pairMissSym B D R]
      exact sum_erase_add R (fun j => (D.filter fun k => (B j ∩ B k).card = 0).card) hi
    have drop := card_erase_of_mem hi
    obtain ⟨S,ss,h⟩ := ih (R.erase i) (erase_ssubset hi)
      (subset_erase.mpr ⟨sub,off⟩) (by omega) (by omega) (by omega) (by omega)
    exact ⟨S,ss.trans (erase_subset _ _),h⟩
theorem trimCut {R D : Finset Ix} (sub : D ⊆ R) (meet : pairMiss B D D = 0)
    (cap : D.card ≤ 6) (n : 18 ≤ R.card) (cut : pairMiss B D R + 15 ≤ R.card) :
    ∃ S ⊆ R, D ⊆ S ∧ S.card = 18 ∧ pairMiss B D S ≤ 3 := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases done : R.card = 18
    · exact ⟨R,Subset.rfl,sub,done,by omega⟩
    obtain ⟨i,hi,off,hit,_⟩ := pick B sub meet (by omega)
    have cross : pairMiss B D (R.erase i) +
        (D.filter fun k => (B i ∩ B k).card = 0).card = pairMiss B D R := by
      rw [pairMissSym B D (R.erase i),pairMissSym B D R]
      exact sum_erase_add R (fun j => (D.filter fun k => (B j ∩ B k).card = 0).card) hi
    have drop := card_erase_of_mem hi
    obtain ⟨S,ss,h⟩ := ih (R.erase i) (erase_ssubset hi)
      (subset_erase.mpr ⟨sub,off⟩) (by omega) (by omega)
    exact ⟨S,ss.trans (erase_subset _ _),h⟩

end Packing43.Mixed

#print axioms Packing43.Mixed.trim
#print axioms Packing43.Mixed.trimCut
