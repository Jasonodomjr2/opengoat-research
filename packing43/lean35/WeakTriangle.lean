import WeakUnmatched

/- Jasonodomjr2 with ChatGPT. A triangle in the neighborhood leads to a
four plus two partition with all cross pairs covered. Every triple
costs one pair within a part, exceeding the available count. -/
namespace Packing43
open Finset
namespace Low
variable (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
    (few : (exc B).card ≤ 2)
    (x : Pt) (hx : x ∈ reg B)
    (tri : ¬ regTriAt B x)

set_option quotPrecheck false
local notation "N" => neighborhood B x
local notation "A" => (reg B ∩ N)
local notation "L" => (N \ A)

theorem chooseBound (m r s : ℕ) (hm : m ≤ 2) (hs : m+1 ≤ r+s ∨ m = 0) :
    m.choose 2 ≤ r.choose 2 + s.choose 2 := by
  by_cases h : m < 2
  · rw [Nat.choose_eq_zero_of_lt h]
    exact Nat.zero_le _
  have m2 : m = 2 := by omega
  rw [m2]
  by_cases t : 2 ≤ r
  · exact (Nat.choose_le_choose _ t).trans (Nat.le_add_right _ _)
  · exact (Nat.choose_le_choose _ (show 2 ≤ s by omega)).trans (Nat.le_add_left _ _)

include size linear degree hx tri in
theorem triangleForcesFour (low : h B x ≤ 2) (nz : 1 ≤ (L).card)
    (small : ∀ i, j B x i ≤ 2) (a b c : Pt) (t : Triangle B x a b c) : False := by
  let Q : Finset Pt := {a,b,c}
  let R := N \ Q
  have qs : Q ⊆ N := qsub B x a b c t
  have cq : Q.card = 3 := qcard B degree x a b c t
  have cr : R.card = 3 := by
    unfold R
    rw [card_sdiff_of_subset qs, cq, sizeSix B size linear x hx]
  obtain ⟨w,wr,_,two,cross,emptyP⟩ := outsider B size linear degree x hx tri a b c t low nz
  let P := R.erase w
  let U := insert w Q
  have cp : P.card = 2 := by unfold P; rw [card_erase_of_mem wr, cr]
  have cu : U.card = 4 := by
    unfold U
    rw [card_insert_of_notMem (mem_sdiff.mp wr).2,cq]
  have cover : P ∪ U = N := by
    have cv : R ∪ Q = N := sdiff_union_of_subset qs
    rw [show P ∪ U = R ∪ Q from ?_, cv]
    ext z
    unfold P U
    simp only [mem_union, mem_insert, mem_erase]
    by_cases e : z = w
    · subst z; simp [show w ∈ R from wr]
    · simp [e]

  have sum : (∑ i, (j B x i).choose 2) ≤
      (∑ i, (P ∩ B i).card.choose 2) + (∑ i, (U ∩ B i).card.choose 2) := by
    rw [← sum_add_distrib]
    refine sum_le_sum ?_
    intro i _
    apply chooseBound _ _ _ (small i)
    have h := card_union_le (P ∩ B i) (U ∩ B i)
    rw [← union_inter_distrib_right, cover] at h
    unfold j
    omega
  have e : cut B N N = cut B P P + cut B U U := by
    have s := cutSplit B N R Q sdiff_disjoint (sdiff_union_of_subset qs)
    have r := cutErase B degree R w wr
    have u := cutErase B degree U w (mem_insert_self _ _)
    have v : U.erase w = Q := erase_insert (mem_sdiff.mp wr).2
    rw [v] at u
    have eq : U ∩ neighborhood B w = Q ∩ neighborhood B w := by
      ext z
      simp only [U, mem_inter, mem_insert]
      refine ⟨?_, fun h => ⟨Or.inr h.1,h.2⟩⟩
      rintro ⟨h,g⟩
      exact ⟨h.resolve_left (fun e => missIrr B degree w (e ▸ (mem_filter.mp g).2)),g⟩
    have eq' : R ∩ neighborhood B w = P ∩ neighborhood B w := by
      ext z
      simp only [P, mem_inter, mem_erase]
      exact ⟨fun h => ⟨⟨fun e => missIrr B degree w (e ▸ (mem_filter.mp h.2).2), h.1⟩,h.2⟩,
        fun h => ⟨h.1.2,h.2⟩⟩
    change (P ∩ neighborhood B w).card = 0 at emptyP
    change cut B R Q = (Q ∩ neighborhood B w).card at cross
    rw [eq] at u
    rw [eq', emptyP] at r
    change cut B R R = cut B P P + 2*0 at r
    omega
  have p := weakPairs B size linear (fun y => (show 1 ≤ 4 by decide).trans (degree y).1) P
  have u := weakPairs B size linear (fun y => (show 1 ≤ 4 by decide).trans (degree y).1) U
  rw [cp] at p
  rw [cu] at u
  have v := pairEq B size linear degree x hx
  rw [e] at v
  unfold cut at v
  omega


include size linear degree hx tri in
theorem needFour (low : h B x ≤ 2) (nz : 1 ≤ (L).card)
    (tight : h B x + delta B x ≤ 4) : ∃ i, 3 ≤ j B x i := by
  by_contra bad
  have small (i : Ix) : j B x i ≤ 2 := by
    by_contra m
    exact bad ⟨i,by omega⟩
  obtain ⟨c,hc,a,ha,b,hb,_,ab,ca,cb⟩ :=
    getTriangle B size linear degree x hx tri low nz tight small
  have t : Triangle B x a b c := ⟨ha,hb,hc,ab,ca,cb⟩
  exact triangleForcesFour B size linear degree x hx tri low nz small a b c t

theorem tightPrice (i : Ix) (ji : j B x i = 3) (bound : delta B x ≤ 3) :
    (∑ k, (j B x k).choose 2) = delta B x + 1 := by
  rw [deltaAll, ← sum_erase_add _ _ (mem_univ i), ji] at bound
  have t : (∑ k ∈ univ.erase i, (j B x k).choose 2) = ∑ k ∈ univ.erase i, (j B x k - 1) := by
    refine sum_congr rfl ?_
    intro k hk
    have lo := single_le_sum (f := fun k => j B x k - 1) (fun _ _ => Nat.zero_le _) hk
    have tab : ∀ n : Fin 3, n.val.choose 2 = n.val - 1 := by decide
    exact tab ⟨j B x k,by omega⟩
  rw [deltaAll, ← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ
    (fun k => j B x k - 1) (mem_univ i), t, ji, show (3:ℕ).choose 2 = 3 by decide]

end Low
open Low

theorem nearLoOfSmall (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
    (few : (exc B).card ≤ 2)
    (x : Pt) (hx : x ∈ reg B)
    (tri : ¬ regTriAt B x)
    (small : h B x ≤ 2) (tight : h B x + delta B x ≤ 4) : nearLo B x := by
  have nz := notAllRegular B size linear degree few x hx tri small
  have cnt := lowCount B size linear degree x hx
  obtain ⟨i, high⟩ := needFour B size linear degree x hx tri small nz tight
  have ub := rowCap B size linear degree few x hx small i
  have four : (neighborhood B x ∩ B i).card = 4 := by unfold j at high; omega
  have ji : j B x i = 3 := by rw [j, four]
  refine ⟨small, by omega, ?_, i, ji, ub.2 ji⟩
  intro y hy one
  by_contra bad
  have up := unmatchedBound B size linear degree x hx tri i four y hy one (by omega)
  have lo := pairEq B size linear degree x hx
  rw [tightPrice B x i ji (by omega)] at lo
  omega

end Packing43
