/-
A(41,12,7): private working formalisation for Jasonodomjr2  (file Final41.lean =
Packing41.lean + the search of Search41.lean + the exact statement of what remains).   Lean 4.36.0, mathlib fc4f59e5.
Run with  lake env lean -j1 -s24000 Packing41.lean  in the pinned project.

STATUS (16 December 2026).  Kernel-checked in this file:
  * the lower bound (Jordan Boisclair's 26 blocks) and the code/packing translation
    (from the project's starter file, adapted from the 42-point proof);
  * PROOF.md section 1: degree bound, the defect identity, e <= 5, 2 <= d(x) <= 6;
  * PROOF.md section 2, elementary part: no block contains two points of degree 6
    (`no_two_centers`); the pure case follows from the five-pencil statement
    (`noPure_of_fivePencil`);
  * PROOF.md section 3.1-3.3: an anchor block of type X exists when two blocks are disjoint
    (`exists_typeX`), two of its degree-5 classes have no disjoint pair between them
    (`exists_clean_pair`), and a minimal vertex cover gives the core and at most five deleted
    blocks (`exists_core`);
  * the exact value CONDITIONAL on two explicitly named computational statements
    (`A_41_12_7_of_computations`, `packing41_of_computations`):
      `FivePencil`  computation T5 (five-pencil lemma),
      `NoCore`      computation C1 (the finite problem of PROOF.md section 3.4).
NOT proved here: `FivePencil` and `NoCore`.  The upper bound 26 is therefore NOT yet an
unconditional Lean theorem.  There is no sorry, no custom axiom and no native_decide in this file;
the two open statements appear only as hypotheses of the theorems that use them.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Option
import Std



/-! ## 1. Counting -/

open Finset

namespace FortyOne

abbrev P := Fin 41
abbrev Fam (α : Type) := Finset (Finset α)

/-- A packing: blocks of size seven, two different blocks share at most one point. -/
def Valid (F : Fam P) : Prop :=
  (∀ b ∈ F, b.card = 7) ∧ (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)

/-- The blocks through a point. -/
def pencil (F : Fam P) (x : P) : Fam P := F.filter fun b => x ∈ b

/-- The degree of a point. -/
def deg (F : Fam P) (x : P) : ℕ := (pencil F x).card

/-- Ordered pairs of disjoint blocks; twice the number `e` of disjoint pairs. -/
def bad (F : Fam P) : Finset (Finset P × Finset P) :=
  (F ×ˢ F).filter fun ab => (ab.1 ∩ ab.2).card = 0

/-! ### Generic double counting -/

private theorem nat_mul_sum {α : Type*} (s : Finset α) (f : α → ℕ) (a : ℕ) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t h ih => rw [sum_insert h, sum_insert h, Nat.mul_add, ih]

private theorem nat_card_filter {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    #(s.filter p) = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← sum_filter]
  simp

private theorem incidence_count {α β : Type*} [Fintype α] [DecidableEq α]
    (s : Finset β) (f : β → Finset α) :
    ∑ x, #(s.filter fun b => x ∈ f b) = ∑ b ∈ s, #(f b) := by
  simp_rw [nat_card_filter]
  rw [sum_comm]
  simp

private theorem incidence_sq_count {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset (Finset α)) :
    ∑ x, #(s.filter fun b => x ∈ b) * #(s.filter fun b => x ∈ b) =
      ∑ p ∈ s ×ˢ s, #(p.1 ∩ p.2) := by
  rw [← incidence_count]
  apply sum_congr rfl
  intro x _
  rw [← card_product]
  congr 1
  ext ⟨a, b⟩
  simp
  tauto

private theorem diag_count {α : Type*} [DecidableEq α] (s : Finset α) :
    (∑ p ∈ s ×ˢ s, 6 * (if p.1 = p.2 then 1 else 0 : ℕ)) = 6 * #s := by
  rw [← nat_mul_sum, ← nat_card_filter, ← diag_eq_filter, diag_card]

/-- Exact form of the pair count: every ordered pair of blocks contributes its intersection size,
which is 7 on the diagonal, 1 for meeting pairs and 0 for disjoint pairs. -/
private theorem pair_identity {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α))
    (size : ∀ A ∈ F, #A = 7)
    (cap : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) ≤ 1) :
    (∑ x, #(F.filter fun A => x ∈ A) * #(F.filter fun A => x ∈ A)) +
    #((F ×ˢ F).filter fun p => #(p.1 ∩ p.2) = 0) = #F * #F + 6 * #F := by
  rw [incidence_sq_count, nat_card_filter, ← card_product, ← diag_count,
    ← sum_add_distrib, card_eq_sum_ones (F ×ˢ F), ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨A, B⟩ hp
  obtain ⟨hA, hB⟩ := mem_product.mp hp
  dsimp
  by_cases hd : #(A ∩ B) = 0
  · have hne : A ≠ B := by
      rintro rfl
      rw [inter_self, size A hA] at hd
      omega
    simp [hd, hne]
  · rw [ite_eq_right hd]
    by_cases he : A = B
    · subst B
      simp [size A hA]
    · have h1 := cap A hA B hB he
      have h2 : #(A ∩ B) = 1 := by omega
      simp [he, h2]

variable {F : Fam P}

/-! ### Section 1 of the proof -/

/-- The blocks through a point use disjoint sets of six further points. -/
theorem deg_le_six (hv : Valid F) (x : P) : deg F x ≤ 6 := by
  classical
  have hd : (↑(pencil F x) : Set (Finset P)).PairwiseDisjoint (fun A => A.erase x) := by
    intro A hA B hB hne
    have hA' := mem_filter.mp hA
    have hB' := mem_filter.mp hB
    refine disjoint_left.mpr fun y hyA hyB => ?_
    have h1 := hv.2 A hA'.1 B hB'.1 hne
    have hx : x ∈ A ∩ B := mem_inter.mpr ⟨hA'.2, hB'.2⟩
    have hy : y ∈ A ∩ B := mem_inter.mpr ⟨mem_of_mem_erase hyA, mem_of_mem_erase hyB⟩
    exact (ne_of_mem_erase hyA) (card_le_one_iff.mp h1 hy hx)
  have hsum : ∑ A ∈ pencil F x, #(A.erase x) = #((pencil F x).biUnion fun A => A.erase x) :=
    (card_biUnion hd).symm
  have h6 : ∀ A ∈ pencil F x, #(A.erase x) = 6 := by
    intro A hA
    have hA' := mem_filter.mp hA
    rw [card_erase_of_mem hA'.2, hv.1 A hA'.1]
  have hsub : ((pencil F x).biUnion fun A => A.erase x) ⊆ univ.erase x := by
    intro y hy
    obtain ⟨A, _, hyA⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨ne_of_mem_erase hyA, mem_univ _⟩
  have hle := card_le_card hsub
  rw [← hsum, sum_const_nat h6, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hle
  unfold deg
  omega

/-- (1.1) The degrees sum to seven times the number of blocks. -/
theorem total_degree (hv : Valid F) (hc : #F = 27) : ∑ x, deg F x = 189 := by
  unfold deg pencil
  rw [incidence_count F (fun b => b), sum_const_nat (m := 7) hv.1, hc]

/-- (1.1) Sum of squared degrees plus twice the number of disjoint pairs. -/
theorem square_degree (hv : Valid F) (hc : #F = 27) :
    (∑ x, deg F x * deg F x) + #(bad F) = 891 := by
  have h := pair_identity F hv.1 hv.2
  rw [hc] at h
  exact h

/-- (1.2) The defect identity, doubled:  Σ (d-4)(d-5) + 2e = 10, written without subtraction
below zero as Σ (d² + 20 - 9d) + #bad = 10. -/
theorem defect_identity (hv : Valid F) (hc : #F = 27) :
    (∑ x, (deg F x * deg F x + 20 - 9 * deg F x)) + #(bad F) = 10 := by
  have h1 := total_degree hv hc
  have h2 := square_degree hv hc
  have key : ∀ d : ℕ, d ≤ 6 → d * d + 20 - 9 * d + 9 * d = d * d + 20 := by
    intro d hd
    interval_cases d <;> rfl
  have hs : ∑ x, (deg F x * deg F x + 20 - 9 * deg F x + 9 * deg F x) =
      ∑ x, (deg F x * deg F x + 20) :=
    sum_congr rfl fun x _ => key _ (deg_le_six hv x)
  rw [sum_add_distrib, sum_add_distrib, ← nat_mul_sum, h1, sum_const, card_univ,
    Fintype.card_fin] at hs
  rw [show (41 • (20 : ℕ)) = 820 by rfl] at hs
  omega

/-- At most five disjoint pairs (ten ordered pairs). -/
theorem bad_le_ten (hv : Valid F) (hc : #F = 27) : #(bad F) ≤ 10 := by
  have := defect_identity hv hc
  omega

/-- The defect of a single point is bounded by the total. -/
theorem defect_le (hv : Valid F) (hc : #F = 27) (x : P) :
    deg F x * deg F x + 20 - 9 * deg F x ≤ 10 := by
  have h := defect_identity hv hc
  have hx : deg F x * deg F x + 20 - 9 * deg F x ≤
      ∑ y, (deg F y * deg F y + 20 - 9 * deg F y) :=
    single_le_sum (f := fun y => deg F y * deg F y + 20 - 9 * deg F y)
      (fun _ _ => Nat.zero_le _) (mem_univ x)
  omega

/-- Every point lies on at least two and at most six blocks. -/
theorem deg_bounds (hv : Valid F) (hc : #F = 27) (x : P) : 2 ≤ deg F x ∧ deg F x ≤ 6 := by
  have h6 := deg_le_six hv x
  have hd := defect_le hv hc x
  refine ⟨?_, h6⟩
  generalize deg F x = d at *
  interval_cases d <;> omega

/-! ### Section 3.1: an anchor block of type X -/

/-- `B` is a block that meets every other block. -/
def Isolated (F : Fam P) (B : Finset P) : Prop :=
  B ∈ F ∧ ∀ A ∈ F, A ≠ B → #(A ∩ B) = 1

/-- Double counting of the incidences between the points of `B` and the blocks. -/
private theorem block_sum (F : Fam P) (B : Finset P) :
    ∑ p ∈ B, deg F p = ∑ A ∈ F, #(A ∩ B) := by
  unfold deg pencil
  simp_rw [nat_card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [← nat_card_filter, filter_mem_eq_inter, inter_comm]

/-- (1.3) for an isolated block: its point degrees sum to 33. -/
theorem isolated_sum (hv : Valid F) (hc : #F = 27) {B : Finset P} (hB : Isolated F B) :
    ∑ p ∈ B, deg F p = 33 := by
  rw [block_sum, ← add_sum_erase F _ hB.1, inter_self, hv.1 B hB.1]
  have h1 : ∀ A ∈ F.erase B, #(A ∩ B) = 1 := fun A hA =>
    hB.2 A (mem_of_mem_erase hA) (ne_of_mem_erase hA)
  rw [sum_const_nat h1, card_erase_of_mem hB.1, hc]

/-- Every non-isolated block is the second member of an ordered disjoint pair. -/
private theorem nonIso_card (hv : Valid F) :
    #(F.filter fun B => ¬ ∀ A ∈ F, A ≠ B → #(A ∩ B) = 1) ≤ #(bad F) := by
  classical
  have hsub : (F.filter fun B => ¬ ∀ A ∈ F, A ≠ B → #(A ∩ B) = 1) ⊆ (bad F).image Prod.snd := by
    intro B hB
    obtain ⟨hBF, hnot⟩ := mem_filter.mp hB
    by_contra hout
    apply hnot
    intro A hA hne
    have hle := hv.2 A hA B hBF hne
    by_contra h1
    have h0 : #(A ∩ B) = 0 := by omega
    apply hout
    exact mem_image.mpr ⟨(A, B), mem_filter.mpr ⟨mem_product.mpr ⟨hA, hBF⟩, h0⟩, rfl⟩
  exact (card_le_card hsub).trans card_image_le

/-- Blocks through exceptional points (degree not 4 or 5) are few: a point of degree 3 or 6 costs
2 units of the doubled defect and lies on at most 6 blocks; a point of degree 2 costs 6. -/
private theorem exc_card (hv : Valid F) (hc : #F = 27) :
    #(F.filter fun B => ∃ p ∈ B, deg F p ≠ 4 ∧ deg F p ≠ 5) + 3 * #(bad F) ≤ 30 := by
  classical
  have hsub : (F.filter fun B => ∃ p ∈ B, deg F p ≠ 4 ∧ deg F p ≠ 5) ⊆
      (univ.filter fun x => deg F x ≠ 4 ∧ deg F x ≠ 5).biUnion (pencil F) := by
    intro B hB
    obtain ⟨hBF, p, hp, hd⟩ := mem_filter.mp hB
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hd⟩, mem_filter.mpr ⟨hBF, hp⟩⟩
  have h1 : #(F.filter fun B => ∃ p ∈ B, deg F p ≠ 4 ∧ deg F p ≠ 5) ≤
      ∑ x ∈ univ.filter (fun x => deg F x ≠ 4 ∧ deg F x ≠ 5), deg F x :=
    (card_le_card hsub).trans card_biUnion_le
  have h2 : ∀ x ∈ univ.filter (fun x => deg F x ≠ 4 ∧ deg F x ≠ 5),
      deg F x ≤ 3 * (deg F x * deg F x + 20 - 9 * deg F x) := by
    intro x hx
    have hb := deg_bounds hv hc x
    have h3 : deg F x ≠ 4 ∧ deg F x ≠ 5 := (mem_filter.mp hx).2
    generalize deg F x = d at hb h3 ⊢
    obtain ⟨hlo, hhi⟩ := hb
    interval_cases d <;> omega
  have h3 : ∑ x ∈ univ.filter (fun x => deg F x ≠ 4 ∧ deg F x ≠ 5),
      (deg F x * deg F x + 20 - 9 * deg F x) ≤
      ∑ x, (deg F x * deg F x + 20 - 9 * deg F x) :=
    sum_le_sum_of_subset (subset_univ _)
  have h4 := defect_identity hv hc
  have h5 : ∑ x ∈ univ.filter (fun x => deg F x ≠ 4 ∧ deg F x ≠ 5), deg F x ≤
      3 * ∑ x ∈ univ.filter (fun x => deg F x ≠ 4 ∧ deg F x ≠ 5),
        (deg F x * deg F x + 20 - 9 * deg F x) := by
    rw [nat_mul_sum]
    exact sum_le_sum h2
  omega

/-- Disjoint pairs come in both orders. -/
theorem bad_two (hv : Valid F) (h : (bad F).Nonempty) : 2 ≤ #(bad F) := by
  obtain ⟨⟨A, B⟩, hAB⟩ := h
  obtain ⟨hp, h0⟩ := mem_filter.mp hAB
  obtain ⟨hA, hB⟩ := mem_product.mp hp
  have hne : A ≠ B := by
    rintro rfl
    simp only [inter_self] at h0
    have := hv.1 A hA
    omega
  have hBA : (B, A) ∈ bad F :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hB, hA⟩, by simpa [inter_comm] using h0⟩
  exact one_lt_card.mpr ⟨(A, B), hAB, (B, A), hBA, fun heq => hne (congrArg Prod.fst heq)⟩

/-- (3.1) If some two blocks are disjoint, then some block meets all others and has exactly five
points of degree 5 and two points of degree 4.  No assumption on the maximum degree. -/
theorem exists_typeX (hv : Valid F) (hc : #F = 27) (hbad : (bad F).Nonempty) :
    ∃ B, Isolated F B ∧ #(B.filter fun p => deg F p = 5) = 5 ∧
      #(B.filter fun p => deg F p = 4) = 2 := by
  classical
  have hNc := nonIso_card hv
  have hLc := exc_card hv hc
  have hb2 := bad_two hv hbad
  have hex : ∃ B ∈ F, B ∉ (F.filter fun B => ¬ ∀ A ∈ F, A ≠ B → #(A ∩ B) = 1) ∪
      (F.filter fun B => ∃ p ∈ B, deg F p ≠ 4 ∧ deg F p ≠ 5) := by
    by_contra hcon
    have hsub : F ⊆ (F.filter fun B => ¬ ∀ A ∈ F, A ≠ B → #(A ∩ B) = 1) ∪
        (F.filter fun B => ∃ p ∈ B, deg F p ≠ 4 ∧ deg F p ≠ 5) := by
      intro B hB
      by_contra hB'
      exact hcon ⟨B, hB, hB'⟩
    have h1 := card_le_card hsub
    have h2 := card_union_le (F.filter fun B => ¬ ∀ A ∈ F, A ≠ B → #(A ∩ B) = 1)
      (F.filter fun B => ∃ p ∈ B, deg F p ≠ 4 ∧ deg F p ≠ 5)
    omega
  obtain ⟨B, hBF, hB⟩ := hex
  have hiso : Isolated F B := by
    refine ⟨hBF, ?_⟩
    by_contra hcon
    exact hB (mem_union_left _ (mem_filter.mpr ⟨hBF, hcon⟩))
  have hdeg : ∀ p ∈ B, deg F p = 4 ∨ deg F p = 5 := by
    intro p hp
    by_contra hcon
    exact hB (mem_union_right _ (mem_filter.mpr ⟨hBF, p, hp,
      fun h => hcon (Or.inl h), fun h => hcon (Or.inr h)⟩))
  have hsum := isolated_sum hv hc hiso
  have hcard := hv.1 B hBF
  have h45 : ∑ p ∈ B, deg F p = ∑ p ∈ B, (4 + if deg F p = 5 then 1 else 0) := by
    apply sum_congr rfl
    intro p hp
    rcases hdeg p hp with h | h <;> simp [h]
  rw [h45, sum_add_distrib, sum_const, ← nat_card_filter, hcard,
    show (7 • (4 : ℕ)) = 28 by rfl] at hsum
  have hone : ∑ p ∈ B, ((if deg F p = 4 then 1 else 0) + (if deg F p = 5 then 1 else 0)) =
      ∑ _ ∈ B, 1 := by
    apply sum_congr rfl
    intro p hp
    rcases hdeg p hp with h | h <;> simp [h]
  rw [sum_add_distrib, ← nat_card_filter, ← nat_card_filter, ← card_eq_sum_ones, hcard] at hone
  exact ⟨B, hiso, by omega, by omega⟩

/-! ### No block contains two points of degree six -/

/-- The points other than `x` on the blocks through `x` other than `B`. -/
private def others (F : Fam P) (B : Finset P) (x : P) : Finset P :=
  ((pencil F x).erase B).biUnion fun A => A.erase x

private theorem others_card (hv : Valid F) {B : Finset P} (hB : B ∈ F) {x : P} (hx : x ∈ B) :
    #(others F B x) = (deg F x - 1) * 6 := by
  classical
  unfold others
  have hd : (↑((pencil F x).erase B) : Set (Finset P)).PairwiseDisjoint (fun A => A.erase x) := by
    intro A hA A' hA' hne
    have hAm := mem_filter.mp (mem_of_mem_erase hA)
    have hAm' := mem_filter.mp (mem_of_mem_erase hA')
    refine disjoint_left.mpr fun y hyA hyA' => ?_
    have h1 := hv.2 A hAm.1 A' hAm'.1 hne
    exact (ne_of_mem_erase hyA) (card_le_one_iff.mp h1
      (mem_inter.mpr ⟨mem_of_mem_erase hyA, mem_of_mem_erase hyA'⟩)
      (mem_inter.mpr ⟨hAm.2, hAm'.2⟩))
  rw [card_biUnion hd]
  have h6 : ∀ A ∈ (pencil F x).erase B, #(A.erase x) = 6 := by
    intro A hA
    have hAm := mem_filter.mp (mem_of_mem_erase hA)
    rw [card_erase_of_mem hAm.2, hv.1 A hAm.1]
  have hBp : B ∈ pencil F x := mem_filter.mpr ⟨hB, hx⟩
  rw [sum_const_nat h6, card_erase_of_mem hBp]
  rfl

private theorem others_sub (hv : Valid F) {B : Finset P} (hB : B ∈ F) {x : P} (hx : x ∈ B) :
    others F B x ⊆ univ \ B := by
  intro y hy
  obtain ⟨A, hA, hyA⟩ := mem_biUnion.mp hy
  have hAm := mem_filter.mp (mem_of_mem_erase hA)
  refine mem_sdiff.mpr ⟨mem_univ _, fun hyB => ?_⟩
  have h1 := hv.2 A hAm.1 B hB (ne_of_mem_erase hA)
  exact (ne_of_mem_erase hyA) (card_le_one_iff.mp h1
    (mem_inter.mpr ⟨mem_of_mem_erase hyA, hyB⟩) (mem_inter.mpr ⟨hAm.2, hx⟩))

private theorem others_inter (hv : Valid F) {B : Finset P} (hB : B ∈ F) {x x' : P}
    (hx : x ∈ B) (hx' : x' ∈ B) (hne : x ≠ x') :
    #(others F B x ∩ others F B x') ≤ #((pencil F x).erase B) * #((pencil F x').erase B) := by
  classical
  have hsub : others F B x ∩ others F B x' ⊆
      (((pencil F x).erase B) ×ˢ ((pencil F x').erase B)).biUnion (fun p => p.1 ∩ p.2) := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_inter.mp hy
    obtain ⟨A, hA, hyA⟩ := mem_biUnion.mp hy1
    obtain ⟨A', hA', hyA'⟩ := mem_biUnion.mp hy2
    exact mem_biUnion.mpr ⟨(A, A'), mem_product.mpr ⟨hA, hA'⟩,
      mem_inter.mpr ⟨mem_of_mem_erase hyA, mem_of_mem_erase hyA'⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [← card_product, card_eq_sum_ones]
  apply sum_le_sum
  rintro ⟨A, A'⟩ hp
  obtain ⟨hA, hA'⟩ := mem_product.mp hp
  have hAm := mem_filter.mp (mem_of_mem_erase hA)
  have hAm' := mem_filter.mp (mem_of_mem_erase hA')
  have hAA' : A ≠ A' := by
    rintro rfl
    have h1 := hv.2 A hAm.1 B hB (ne_of_mem_erase hA)
    exact hne (card_le_one_iff.mp h1 (mem_inter.mpr ⟨hAm.2, hx⟩) (mem_inter.mpr ⟨hAm'.2, hx'⟩))
  exact hv.2 A hAm.1 A' hAm'.1 hAA'

/-- PROOF.md section 2 (i), valid for every packing: the 5 + 5 further blocks through two points
of degree six on a common block would need 60 - 25 = 35 of the 34 points outside that block. -/
theorem no_two_centers (hv : Valid F) {B : Finset P} (hB : B ∈ F) {x x' : P}
    (hx : x ∈ B) (hx' : x' ∈ B) (hne : x ≠ x') (h6 : deg F x = 6) (h6' : deg F x' = 6) :
    False := by
  classical
  have c1 := others_card hv hB hx
  have c2 := others_card hv hB hx'
  have hi := others_inter hv hB hx hx' hne
  have hu : #(others F B x ∪ others F B x') ≤ #(univ \ B) :=
    card_le_card (union_subset (others_sub hv hB hx) (others_sub hv hB hx'))
  have hsd : #((univ : Finset P) \ B) = 34 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hv.1 B hB]
  have hie := card_union_add_card_inter (others F B x) (others F B x')
  have e1 : #((pencil F x).erase B) = 5 := by
    have hBp : B ∈ pencil F x := mem_filter.mpr ⟨hB, hx⟩
    rw [card_erase_of_mem hBp]
    unfold deg at h6
    omega
  have e2 : #((pencil F x').erase B) = 5 := by
    have hBp : B ∈ pencil F x' := mem_filter.mpr ⟨hB, hx'⟩
    rw [card_erase_of_mem hBp]
    unfold deg at h6'
    omega
  rw [e1, e2] at hi
  rw [h6] at c1
  rw [h6'] at c2
  omega

/-! ### Sections 3.2 and 3.3: two clean classes, core and deleted blocks -/

theorem bad_mem {A C : Finset P} (h : (A, C) ∈ bad F) : A ∈ F ∧ C ∈ F ∧ #(A ∩ C) = 0 := by
  obtain ⟨hp, h0⟩ := mem_filter.mp h
  obtain ⟨hA, hC⟩ := mem_product.mp hp
  exact ⟨hA, hC, h0⟩

theorem bad_symm {A C : Finset P} (h : (A, C) ∈ bad F) : (C, A) ∈ bad F := by
  obtain ⟨hA, hC, h0⟩ := bad_mem h
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hC, hA⟩, by simpa [inter_comm] using h0⟩

private theorem bad_ne_of_isolated (hv : Valid F) {B : Finset P} (hB : Isolated F B)
    {A C : Finset P} (h : (A, C) ∈ bad F) : A ≠ B := by
  obtain ⟨_, hC, h0⟩ := bad_mem h
  intro hAB
  rw [hAB] at h0
  by_cases hCB : C = B
  · rw [hCB, inter_self, hv.1 B hB.1] at h0
    omega
  · have h1 := hB.2 C hC hCB
    rw [inter_comm] at h1
    omega

/-- (3.2) On an isolated block with five points of degree five, two of them have no disjoint pair
between their classes: at most ten ordered disjoint pairs cannot hit all twenty ordered pairs. -/
theorem exists_clean_pair (hv : Valid F) (hc : #F = 27) {B : Finset P} (hB : Isolated F B)
    (h5 : #(B.filter fun p => deg F p = 5) = 5) :
    ∃ p ∈ B, ∃ p' ∈ B, p ≠ p' ∧ deg F p = 5 ∧ deg F p' = 5 ∧
      ∀ A ∈ F, ∀ C ∈ F, p ∈ A → p' ∈ C → (A, C) ∉ bad F := by
  classical
  have hDB : (B.filter fun p => deg F p = 5) ⊆ B := filter_subset _ _
  have hHit : #((bad F).biUnion fun ac =>
      (ac.1 ∩ B.filter fun p => deg F p = 5) ×ˢ (ac.2 ∩ B.filter fun p => deg F p = 5)) ≤
      #(bad F) := by
    refine card_biUnion_le.trans ?_
    rw [card_eq_sum_ones (bad F)]
    apply sum_le_sum
    rintro ⟨A, C⟩ hAC
    obtain ⟨hA, hC, -⟩ := bad_mem hAC
    have hA1 : #(A ∩ B.filter fun p => deg F p = 5) ≤ 1 :=
      (card_le_card (inter_subset_inter_left hDB)).trans
        (hv.2 A hA B hB.1 (bad_ne_of_isolated hv hB hAC))
    have hC1 : #(C ∩ B.filter fun p => deg F p = 5) ≤ 1 :=
      (card_le_card (inter_subset_inter_left hDB)).trans
        (hv.2 C hC B hB.1 (bad_ne_of_isolated hv hB (bad_symm hAC)))
    show #((A ∩ B.filter fun p => deg F p = 5) ×ˢ (C ∩ B.filter fun p => deg F p = 5)) ≤ 1
    rw [card_product]
    exact Nat.mul_le_mul hA1 hC1
  have hoff : #(B.filter fun p => deg F p = 5).offDiag = 20 := by
    rw [offDiag_card, h5]
  have hbad10 := bad_le_ten hv hc
  obtain ⟨⟨p, p'⟩, hpp, hnot⟩ := exists_mem_notMem_of_card_lt_card
    (show #((bad F).biUnion fun ac =>
      (ac.1 ∩ B.filter fun p => deg F p = 5) ×ˢ (ac.2 ∩ B.filter fun p => deg F p = 5)) <
      #(B.filter fun p => deg F p = 5).offDiag by omega)
  obtain ⟨hp, hp', hne⟩ := mem_offDiag.mp hpp
  refine ⟨p, hDB hp, p', hDB hp', hne, (mem_filter.mp hp).2, (mem_filter.mp hp').2, ?_⟩
  intro A _ C _ hpA hpC hAC
  exact hnot (mem_biUnion.mpr ⟨(A, C), hAC,
    mem_product.mpr ⟨mem_inter.mpr ⟨hpA, hp⟩, mem_inter.mpr ⟨hpC, hp'⟩⟩⟩)

/-- Every finite set with a property contains a subset with the property that loses it when any
single element is removed. -/
private theorem exists_minimal_sub (R : Finset (Finset P) → Prop) :
    ∀ n : ℕ, ∀ S : Finset (Finset P), #S ≤ n → R S →
      ∃ S₀, S₀ ⊆ S ∧ R S₀ ∧ ∀ T ∈ S₀, ¬ R (S₀.erase T) := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS hR
    have hS0 : S = ∅ := card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hS0
    exact ⟨∅, Subset.refl _, hR, fun T hT => absurd hT (notMem_empty T)⟩
  | succ n ih =>
    intro S hS hR
    by_cases hmin : ∃ T ∈ S, R (S.erase T)
    · obtain ⟨T, hT, hRT⟩ := hmin
      have hcard : #(S.erase T) ≤ n := by
        rw [card_erase_of_mem hT]
        omega
      obtain ⟨S₀, hsub, hR0, hmin0⟩ := ih (S.erase T) hcard hRT
      exact ⟨S₀, hsub.trans (erase_subset _ _), hR0, hmin0⟩
    · exact ⟨S, Subset.refl _, hR, fun T hT hRT => hmin ⟨T, hT, hRT⟩⟩

/-- (3.3) Given two points with no disjoint pair between their classes, a minimal vertex cover of
the disjointness graph among the blocks avoiding both points: at most five blocks `S`, the remaining
blocks meet pairwise, and every block of `S` is disjoint from some remaining block. -/
theorem exists_core (hv : Valid F) (hc : #F = 27) {p p' : P}
    (clean : ∀ A ∈ F, ∀ C ∈ F, p ∈ A → p' ∈ C → (A, C) ∉ bad F) :
    ∃ S, S ⊆ F ∧ #S ≤ 5 ∧ (∀ T ∈ S, p ∉ T ∧ p' ∉ T) ∧
      (∀ A ∈ F, ∀ C ∈ F, A ∉ S → C ∉ S → (A, C) ∉ bad F) ∧
      (∀ T ∈ S, ∃ A ∈ F, A ∉ S ∧ (T, A) ∈ bad F) := by
  classical
  have hNcov : ∀ ac ∈ bad F, ac.1 ∈ (F.filter fun T => p ∉ T ∧ p' ∉ T) ∨
      ac.2 ∈ (F.filter fun T => p ∉ T ∧ p' ∉ T) := by
    rintro ⟨A, C⟩ hAC
    obtain ⟨hA, hC, h0⟩ := bad_mem hAC
    have hdisj : ∀ x, x ∈ A → x ∉ C := by
      intro x hxA hxC
      have hx : x ∈ A ∩ C := mem_inter.mpr ⟨hxA, hxC⟩
      rw [card_eq_zero.mp h0] at hx
      exact notMem_empty _ hx
    by_cases h1 : p ∈ A
    · right
      exact mem_filter.mpr ⟨hC, hdisj p h1, fun h => clean A hA C hC h1 h hAC⟩
    · by_cases h2 : p' ∈ A
      · right
        exact mem_filter.mpr ⟨hC, fun h => clean C hC A hA h h2 (bad_symm hAC), hdisj p' h2⟩
      · left
        exact mem_filter.mpr ⟨hA, h1, h2⟩
  obtain ⟨S, hSN', hScov, hmin⟩ := exists_minimal_sub
    (fun S => ∀ ac ∈ bad F, ac.1 ∈ S ∨ ac.2 ∈ S) _ (F.filter fun T => p ∉ T ∧ p' ∉ T)
    (Nat.le_refl _) hNcov
  have hSF : S ⊆ F := hSN'.trans (filter_subset _ _)
  have hpriv : ∀ T ∈ S, ∃ A ∈ F, A ∉ S ∧ (T, A) ∈ bad F := by
    intro T hT
    by_contra hcon
    have hcov' : ∀ ac ∈ bad F, ac.1 ∈ S.erase T ∨ ac.2 ∈ S.erase T := by
      rintro ⟨A, C⟩ hAC
      obtain ⟨hA, hC, h0⟩ := bad_mem hAC
      have hAC_ne : A ≠ C := by
        rintro rfl
        rw [inter_self, hv.1 A hA] at h0
        omega
      rcases hScov (A, C) hAC with h | h
      · by_cases hAT : A = T
        · right
          have hCS : C ∈ S := by
            by_contra hCS
            exact hcon ⟨C, hC, hCS, hAT ▸ hAC⟩
          exact mem_erase.mpr ⟨fun h' => hAC_ne (hAT.trans h'.symm), hCS⟩
        · left
          exact mem_erase.mpr ⟨hAT, h⟩
      · by_cases hCT : C = T
        · left
          have hAS : A ∈ S := by
            by_contra hAS
            exact hcon ⟨A, hA, hAS, hCT ▸ bad_symm hAC⟩
          exact mem_erase.mpr ⟨fun h' => hAC_ne (h'.trans hCT.symm), hAS⟩
        · right
          exact mem_erase.mpr ⟨hCT, h⟩
    exact hmin T hT hcov'
  have hsize : #S ≤ 5 := by
    have h1 : S ⊆ ((bad F).filter fun ac => ac.1 ∈ S ∧ ac.2 ∉ S).image Prod.fst := by
      intro T hT
      obtain ⟨A, _, hAS, hTA⟩ := hpriv T hT
      exact mem_image.mpr ⟨(T, A), mem_filter.mpr ⟨hTA, hT, hAS⟩, rfl⟩
    have h2 : S ⊆ ((bad F).filter fun ac => ac.2 ∈ S ∧ ac.1 ∉ S).image Prod.snd := by
      intro T hT
      obtain ⟨A, _, hAS, hTA⟩ := hpriv T hT
      exact mem_image.mpr ⟨(A, T), mem_filter.mpr ⟨bad_symm hTA, hT, hAS⟩, rfl⟩
    have hd : Disjoint ((bad F).filter fun ac => ac.1 ∈ S ∧ ac.2 ∉ S)
        ((bad F).filter fun ac => ac.2 ∈ S ∧ ac.1 ∉ S) := by
      refine disjoint_left.mpr fun ac h h' => ?_
      exact (mem_filter.mp h').2.2 (mem_filter.mp h).2.1
    have hsub : ((bad F).filter fun ac => ac.1 ∈ S ∧ ac.2 ∉ S) ∪
        ((bad F).filter fun ac => ac.2 ∈ S ∧ ac.1 ∉ S) ⊆ bad F :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have hc1 := (card_le_card h1).trans card_image_le
    have hc2 := (card_le_card h2).trans card_image_le
    have hu := card_le_card hsub
    rw [card_union_of_disjoint hd] at hu
    have h10 := bad_le_ten hv hc
    omega
  refine ⟨S, hSF, hsize, fun T hT => (mem_filter.mp (hSN' hT)).2, ?_, hpriv⟩
  intro A _ C _ hAS hCS hAC
  rcases hScov (A, C) hAC with h | h
  · exact hAS h
  · exact hCS h

end FortyOne


/-! ## 2. Witness -/
section

/-!
# A packing of 26 blocks

Jordan Boisclair's construction, as listed in A. E. Brouwer's table at
https://aeb.win.tue.nl/codes/cwc/d12/a41.12.7.26.
The supports in boisclair26.csv use zero-based indices 0 through 40.
-/

namespace FortyOne

def boisclair : Fam P :=
  { {13, 15, 16, 23, 25, 32, 36},
    {12, 20, 21, 22, 25, 26, 33},
    {9, 11, 17, 19, 24, 27, 30},
    {8, 14, 16, 20, 27, 39, 40},
    {7, 12, 15, 18, 30, 35, 39},
    {6, 10, 21, 24, 32, 37, 39},
    {6, 9, 13, 18, 22, 28, 40},
    {5, 11, 16, 26, 28, 35, 37},
    {5, 7, 17, 21, 23, 34, 40},
    {5, 6, 12, 27, 29, 36, 38},
    {4, 9, 23, 26, 31, 38, 39},
    {4, 7, 8, 10, 25, 28, 29},
    {3, 15, 20, 24, 28, 34, 38},
    {3, 6, 7, 16, 19, 31, 33},
    {3, 4, 12, 13, 14, 17, 37},
    {2, 14, 21, 28, 30, 31, 36},
    {2, 11, 13, 29, 33, 34, 39},
    {2, 4, 5, 18, 19, 20, 32},
    {2, 3, 10, 22, 23, 27, 35},
    {1, 8, 13, 19, 21, 35, 38},
    {1, 5, 9, 10, 14, 15, 33},
    {1, 3, 26, 29, 30, 32, 40},
    {0, 7, 11, 14, 22, 32, 38},
    {0, 4, 24, 33, 35, 36, 40},
    {0, 2, 6, 8, 15, 17, 26},
    {0, 1, 18, 25, 31, 34, 37} }

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem boisclair_valid : Valid boisclair ∧ boisclair.card = 26 := by
  unfold Valid
  decide +kernel

theorem attainable : ∃ F : Fam P, Valid F ∧ F.card = 26 :=
  ⟨boisclair, boisclair_valid⟩

end FortyOne

end

/-! ## 3. Coding -/
section

/-!
# Translation to binary constant-weight codes

Count the coordinates of disagreement directly. They are exactly the union
of the supports with the common coordinates removed.
-/

namespace FortyOne
open Finset

abbrev Word := P → Bool

def support (w : Word) : Finset P := univ.filter fun i => w i = true

def weight (w : Word) : ℕ := (support w).card

def hamming (u v : Word) : ℕ := (univ.filter fun i => u i ≠ v i).card

def BinaryCode (C : Finset Word) : Prop :=
  (∀ w ∈ C, weight w = 7) ∧ (∀ u ∈ C, ∀ v ∈ C, u ≠ v → 12 ≤ hamming u v)

@[simp] theorem mem_support (w : Word) (i : P) : i ∈ support w ↔ w i = true := by
  simp [support]

theorem support_injective : Function.Injective support := by
  intro u v huv
  funext i
  rw [Bool.eq_iff_iff, ← mem_support, ← mem_support, huv]

def incidence (b : Finset P) : Word := fun i => decide (i ∈ b)

@[simp] theorem support_incidence (b : Finset P) : support (incidence b) = b := by
  ext i
  simp [incidence]

theorem hamming_add_twice_inter (u v : Word) :
    hamming u v + 2 * (support u ∩ support v).card = weight u + weight v := by
  have hdiff : (univ.filter fun i => u i ≠ v i) =
      (support u ∪ support v) \ (support u ∩ support v) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_union, mem_inter, mem_support]
    cases u i <;> cases v i <;> simp
  have hsub : support u ∩ support v ⊆ support u ∪ support v :=
    inter_subset_left.trans subset_union_left
  unfold hamming weight
  rw [hdiff, card_sdiff_of_subset hsub]
  have := card_union_add_card_inter (support u) (support v)
  have := card_le_card hsub
  omega

theorem binary_support_iff (C : Finset Word) : BinaryCode C ↔ Valid (C.image support) := by
  constructor
  · rintro ⟨hw, hd⟩
    constructor
    · intro b hb
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
      exact hw u hu
    · intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
      have hd' := hd u hu v hv (fun h => hab (congrArg support h))
      have h := hamming_add_twice_inter u v
      rw [hw u hu, hw v hv] at h
      omega
  · rintro ⟨hs, hi⟩
    have hw (u) (hu : u ∈ C) : weight u = 7 := hs _ (mem_image_of_mem _ hu)
    refine ⟨hw, ?_⟩
    intro u hu v hv huv
    have hi' := hi _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv) (support_injective.ne huv)
    have h := hamming_add_twice_inter u v
    rw [hw u hu, hw v hv] at h
    omega

theorem binary_iff (n : ℕ) :
    (∃ C, BinaryCode C ∧ C.card = n) ↔ ∃ F, Valid F ∧ F.card = n := by
  constructor
  · rintro ⟨C, hC, hcard⟩
    exact ⟨_, (binary_support_iff C).mp hC, (card_image_of_injective C support_injective).trans hcard⟩
  · rintro ⟨F, hF, hcard⟩
    refine ⟨F.image incidence, (binary_support_iff _).mpr ?_, ?_⟩
    · simpa [image_image, Function.comp_def] using hF
    · have hinj : Function.Injective incidence :=
        Function.LeftInverse.injective support_incidence
      exact (card_image_of_injective F hinj).trans hcard

end FortyOne

end


namespace FortyOne
open Finset

theorem upper_from_exclusion (k : ℕ)
    (exclude : ∀ F : Fam P, Valid F → F.card = k + 1 → False)
    (F : Fam P) (hv : Valid F) : F.card ≤ k := by
  by_contra h
  have hn : k + 1 ≤ F.card := by omega
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq hn
  exact exclude T ⟨fun b hb => hv.1 b (hT hb),
    fun a ha b hb hab => hv.2 a (hT ha) b (hT hb) hab⟩ ht

theorem exact_from_bounds (k : ℕ)
    (lower : ∃ F : Fam P, Valid F ∧ F.card = k)
    (exclude : ∀ F : Fam P, Valid F → F.card = k + 1 → False) :
    IsGreatest {n : ℕ | ∃ C, BinaryCode C ∧ C.card = n} k := by
  constructor
  · exact (binary_iff k).mpr lower
  · intro n hn
    obtain ⟨F,hv,hf⟩ := (binary_iff n).mp hn
    exact hf ▸ upper_from_exclusion k exclude F hv

end FortyOne


/-! ## 4. Reduction to two open statements -/

namespace FortyOne
open Finset

/-- The pure case: no 27 blocks meet pairwise.  PROOF.md section 2 derives this from the
five-pencil computation T5; it is also a consequence of Y. Gao's theorem that pure partial planes
of order 6 have at most 25 lines.  Not proved in this file. -/
def NoPure : Prop :=
  ∀ F : Fam P, Valid F → #F = 27 → (bad F).Nonempty

/-- PROOF.md section 3 (computation C1): no 27-block packing has a block meeting all others with
five points of degree five and two of degree four.  Not proved in this file. -/
def NoTypeX : Prop :=
  ∀ F : Fam P, Valid F → #F = 27 →
    ¬ ∃ B, Isolated F B ∧ #(B.filter fun p => deg F p = 5) = 5 ∧
      #(B.filter fun p => deg F p = 4) = 2

theorem no27_of (hP : NoPure) (hX : NoTypeX) (F : Fam P) (hv : Valid F)
    (hc : #F = 27) : False :=
  hX F hv hc (exists_typeX hv hc (hP F hv hc))

/-- The finite problem of PROOF.md section 3.4, stated on the packing itself: there is no
27-block packing with a block `B` meeting all others, five points of degree five and two of degree
four on `B`, two of the degree-five points `p`, `p'`, and a set `S` of at most five blocks avoiding
`p` and `p'` such that the blocks outside `S` meet pairwise and every block of `S` is disjoint from
some block outside `S`.  This is what computation C1 establishes.  Not proved in this file. -/
def NoCore : Prop :=
  ∀ F : Fam P, Valid F → #F = 27 → ∀ B, Isolated F B →
    #(B.filter fun p => deg F p = 5) = 5 → #(B.filter fun p => deg F p = 4) = 2 →
    ∀ p ∈ B, ∀ p' ∈ B, p ≠ p' → deg F p = 5 → deg F p' = 5 →
    ¬ ∃ S, S ⊆ F ∧ #S ≤ 5 ∧ (∀ T ∈ S, p ∉ T ∧ p' ∉ T) ∧
      (∀ A ∈ F, ∀ C ∈ F, A ∉ S → C ∉ S → (A, C) ∉ bad F) ∧
      (∀ T ∈ S, ∃ A ∈ F, A ∉ S ∧ (T, A) ∈ bad F)

/-- PROOF.md sections 3.2-3.3: the type-X exclusion follows from the finite problem. -/
theorem noTypeX_of_noCore (h : NoCore) : NoTypeX := by
  intro F hv hc ⟨B, hB, h5, h4⟩
  obtain ⟨p, hp, p', hp', hne, hd, hd', clean⟩ := exists_clean_pair hv hc hB h5
  exact h F hv hc B hB h5 h4 p hp p' hp' hne hd hd' (exists_core hv hc clean)

/-- Abstract form of computation T5 (five-pencil lemma) for 27 pairwise meeting blocks: no block
has five points of degree exactly five.  Not proved in this file. -/
def FivePencil : Prop :=
  ∀ F : Fam P, Valid F → #F = 27 → ¬ (bad F).Nonempty →
    ∀ B ∈ F, #(B.filter fun p => deg F p = 5) ≤ 4

/-- PROOF.md section 2: the pure case follows from the five-pencil lemma. -/
theorem noPure_of_fivePencil (h5 : FivePencil) : NoPure := by
  intro F hv hc
  by_contra hbad
  classical
  have hiso : ∀ B ∈ F, Isolated F B := by
    intro B hB
    refine ⟨hB, fun A hA hne => ?_⟩
    have h1 := hv.2 A hA B hB hne
    by_contra h
    have h0 : #(A ∩ B) = 0 := by omega
    exact hbad ⟨(A, B), mem_filter.mpr ⟨mem_product.mpr ⟨hA, hB⟩, h0⟩⟩
  have hcen : ∀ B ∈ F, ∃ p ∈ B, deg F p = 6 := by
    intro B hB
    by_contra hno
    have hle : ∀ p ∈ B, deg F p ≤ 4 + if deg F p = 5 then 1 else 0 := by
      intro p hp
      have h6 := deg_le_six hv p
      have hn6 : deg F p ≠ 6 := fun h => hno ⟨p, hp, h⟩
      split <;> omega
    have hsum := isolated_sum hv hc (hiso B hB)
    have hb := sum_le_sum hle
    rw [hsum, sum_add_distrib, sum_const, ← nat_card_filter, hv.1 B hB,
      show (7 • (4 : ℕ)) = 28 by rfl] at hb
    have := h5 F hv hc hbad B hB
    omega
  have hone : ∀ B ∈ F, #(B ∩ univ.filter fun p => deg F p = 6) = 1 := by
    intro B hB
    apply le_antisymm
    · apply card_le_one.mpr
      intro a ha b hb
      by_contra hab
      obtain ⟨haB, ha6⟩ := mem_inter.mp ha
      obtain ⟨hbB, hb6⟩ := mem_inter.mp hb
      exact no_two_centers hv hB haB hbB hab (mem_filter.mp ha6).2 (mem_filter.mp hb6).2
    · obtain ⟨p, hp, h6⟩ := hcen B hB
      exact card_pos.mpr ⟨p, mem_inter.mpr ⟨hp, mem_filter.mpr ⟨mem_univ _, h6⟩⟩⟩
  have hcount := block_sum F (univ.filter fun p => deg F p = 6)
  have hL : ∑ p ∈ univ.filter (fun p => deg F p = 6), deg F p =
      #(univ.filter fun p => deg F p = 6) * 6 :=
    sum_const_nat fun p hp => (mem_filter.mp hp).2
  have hR : ∑ A ∈ F, #(A ∩ univ.filter fun p => deg F p = 6) = 27 := by
    rw [sum_const_nat hone, hc]
  rw [hL, hR] at hcount
  omega

/-- Conditional packing form. -/
theorem packing41_of (hP : NoPure) (hX : NoTypeX) :
    IsGreatest {n : ℕ | ∃ F : Fam P, Valid F ∧ F.card = n} 26 :=
  ⟨attainable, fun _ ⟨F, hv, hf⟩ =>
    hf ▸ upper_from_exclusion 26 (fun G hG hc => no27_of hP hX G hG hc) F hv⟩

/-- Conditional coding form: A(41,12,7) = 26 given the two open statements. -/
theorem A_41_12_7_of (hP : NoPure) (hX : NoTypeX) :
    IsGreatest {n : ℕ | ∃ C, BinaryCode C ∧ C.card = n} 26 :=
  exact_from_bounds 26 attainable (fun G hG hc => no27_of hP hX G hG hc)

/-- The same with the pure case reduced to the five-pencil lemma. -/
theorem A_41_12_7_of' (h5 : FivePencil) (hX : NoTypeX) :
    IsGreatest {n : ℕ | ∃ C, BinaryCode C ∧ C.card = n} 26 :=
  A_41_12_7_of (noPure_of_fivePencil h5) hX

/-- The exact value, conditional on the two computational statements `FivePencil` (T5) and
`NoCore` (C1).  Everything else in the argument is checked in this file. -/
theorem A_41_12_7_of_computations (h5 : FivePencil) (hC : NoCore) :
    IsGreatest {n : ℕ | ∃ C, BinaryCode C ∧ C.card = n} 26 :=
  A_41_12_7_of (noPure_of_fivePencil h5) (noTypeX_of_noCore hC)

/-- Packing form of the same statement. -/
theorem packing41_of_computations (h5 : FivePencil) (hC : NoCore) :
    IsGreatest {n : ℕ | ∃ F : Fam P, Valid F ∧ F.card = n} 26 :=
  packing41_of (noPure_of_fivePencil h5) (noTypeX_of_noCore hC)

end FortyOne


/-! ## 5. The search (definitions only; evaluated by the compiler elsewhere, not by the kernel) -/

namespace S41

def W : Nat := 4294967296

/-- Distinct non-zero codes usable for a new block of the class with mask `cm`, and the number of
unused points. -/
def elig (cm D : Nat) : List Nat → List Nat × Nat
  | [] => ([], 0)
  | e :: es =>
    let r := elig cm D es
    let c := e % W
    if c &&& cm != 0 then r
    else if D ≤ e / W then r
    else if c == 0 then (r.1, r.2 + 1)
    else if r.1.contains c then r else (c :: r.1, r.2)

def lowbit (n : Nat) : Nat := n - (n &&& (n - 1))

def popc : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n == 0 then 0 else n % 2 + popc f (n / 2)

/-- All ways to choose at most `slots` pairwise disjoint available codes inside `need`, leaving at
most `allow` bits of `need` uncovered.  Result: (codes ordered by lowest bit, mask of missed bits). -/
def cover : (fuel need : Nat) → (av : List Nat) → (slots allow : Nat) → List (List Nat × Nat)
  | 0, need, _, _, _ => if need == 0 then [([], 0)] else []
  | f + 1, need, av, slots, allow =>
    if need == 0 then [([], 0)] else
    let b := lowbit need
    let av' := av.filter fun c => c &&& need == c
    let withCode := if slots == 0 then [] else
      av'.flatMap fun c =>
        if c &&& b != 0 then (cover f (need - c) av' (slots - 1) allow).map fun r => (c :: r.1, r.2)
        else []
    let withMiss := if allow == 0 then [] else
      (cover f (need - b) av' slots (allow - 1)).map fun r => (r.1, r.2 ||| b)
    withCode ++ withMiss

def lexle : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else lexle as bs

def lexlt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else lexlt as bs

def mark1 (c bitv : Nat) : List Nat → List Nat
  | [] => []
  | e :: es => if e % W == c then (e + bitv) :: es else e :: mark1 c bitv es

def markAll (bitv : Nat) : List Nat → List Nat → List Nat
  | [], st => st
  | c :: cs, st => markAll bitv cs (mark1 c bitv st)

def markFresh (bitv : Nat) : Nat → List Nat → List Nat
  | 0, st => st
  | n + 1, st => markFresh bitv n (mark1 0 bitv st)

/-! ### Orbit filter for the third class (rows = blocks 0..3, columns = blocks 4..7) -/

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def sortNat (l : List Nat) : List Nat := l.foldr insertSorted []

def perms4 : List (List Nat) :=
  let d := [0, 1, 2, 3]
  d.flatMap fun a => (d.erase a).flatMap fun b => ((d.erase a).erase b).flatMap fun c =>
    (((d.erase a).erase b).erase c).map fun e => [a, b, c, e]

/-- Cells (row, column) of the block with index `t`. -/
def cellsOf (st : List Nat) (t : Nat) : List (Nat × Nat) :=
  st.filterMap fun e =>
    let c := e % W
    let r := c &&& 15
    let k := (c >>> 4) &&& 15
    if c.testBit t && r != 0 && k != 0 then some (Nat.log2 r, Nat.log2 k) else none

def imageMask (a b : List Nat) (tr : Bool) (cells : List (Nat × Nat)) : Nat :=
  cells.foldl (fun m ij =>
    let i := a.getD ij.1 0
    let j := b.getD ij.2 0
    m ||| (1 <<< (if tr then j * 4 + i else i * 4 + j))) 0

/-- `true` iff no relabelling of rows/columns (and their interchange if `useTr`) gives a
lexicographically smaller sorted list of cell masks for the blocks 8 .. 8+n-1. -/
def canonical (useTr : Bool) (n : Nat) (st : List Nat) : Bool :=
  let blocks := (List.range n).map fun t => cellsOf st (8 + t)
  let idp := [0, 1, 2, 3]
  let cur := sortNat (blocks.map (imageMask idp idp false))
  let trs := if useTr then [false, true] else [false]
  trs.all fun tr => perms4.all fun a => perms4.all fun b =>
    !(lexlt (sortNat (blocks.map (imageMask a b tr))) cur)

/-! ### The search -/

structure Step where
  cls : Nat
  first : Bool      -- first block of its plan step (no ordering constraint)
  isX : Bool        -- defect block
  orbit : Nat       -- 0 = no filter; n+1 = apply the orbit filter for n third-class blocks first

/-- `true` iff the plan can be completed. -/
def go (D budget : Nat) (useTr : Bool) :
    List Step → (st cms : List Nat) → (nb used core : Nat) → (prev : List Nat) → Bool
  | [], _, _, _, _, _, _ => true
  | s :: rest, st, cms, nb, used, core, prev =>
    if s.orbit != 0 && !(canonical useTr (s.orbit - 1) st) then false else
    let cm := cms.getD s.cls 0
    let placed := 2 ^ nb - 1
    let need := placed - (placed &&& cm)
    let el := elig cm D st
    let bitv := 2 ^ nb + W
    let allow := if s.isX then budget - used else 0
    (cover (6 + allow) need el.1 6 allow).any fun r =>
      Nat.ble (6 - r.1.length) el.2 && (s.first || lexle prev r.1) &&
      (!s.isX || (r.2 &&& core != 0)) &&
      go D budget useTr rest (markFresh bitv (6 - r.1.length) (markAll bitv r.1 st))
        (cms.set s.cls (cm + 2 ^ nb)) (nb + 1) (used + popc 32 r.2)
        (if s.isX then core else core + 2 ^ nb) r.1

/-- Plan from a list of (class, count, isX); the orbit filter is applied when the fourth step starts
(after the third class, which has `n3` blocks). -/
def mkPlan (steps : List (Nat × Nat × Bool)) : List Step :=
  let n3 := match steps with
    | _ :: _ :: (_, n, _) :: _ => n
    | _ => 0
  (steps.zipIdx).flatMap fun (s, idx) =>
    (List.range s.2.1).map fun j =>
      { cls := s.1, first := j == 0, isX := s.2.2,
        orbit := if idx == 3 && j == 0 then n3 + 1 else 0 }

def run (D budget : Nat) (useTr : Bool) (steps : List (Nat × Nat × Bool)) : Bool :=
  go D budget useTr (mkPlan steps) (List.replicate 34 0) (List.replicate 7 0) 0 0 0 []

end S41

/-! ## 6. Exactly what remains

`S41.run D budget useTr plan` is the search of section 5.  A plan step is (class, count, isDefect).
The 53 plans below are those of the ledger (`logs/ledgerX_two.jsonl`), in ledger order; the comment
gives the deletion vector over the classes p0..p4 | q0,q1.

Nothing in this section is evidence.  It records, as Lean statements, the four obligations whose
proofs would turn the conditional theorem into an unconditional one:
  `EvalC1`, `EvalT5`   the search returns `false` (so far only observed with compiled code);
  `SoundC1`, `SoundT5` the search is sound for `NoCore` and `FivePencil` (not proved).
-/

namespace FortyOne

def planT5 : List (Nat × Nat × Bool) :=
  [(0, 4, false), (1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (5, 1, false)]

def plans53 : List (List (Nat × Nat × Bool)) :=
  [ [(0, 4, false), (1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (5, 3, false), (6, 3, false)],
    [(0, 4, false), (1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (6, 3, false), (5, 2, false), (5, 1, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (0, 3, false), (5, 3, false), (6, 3, false), (0, 1, true)],
    [(0, 4, false), (1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (6, 3, false), (5, 1, false), (5, 2, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (5, 3, false), (6, 3, false), (0, 2, false), (0, 2, true)],
    [(0, 4, false), (1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (6, 3, false), (5, 3, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (5, 3, false), (6, 3, false), (0, 1, false), (0, 3, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (5, 3, false), (6, 3, false), (0, 4, true)],
    [(0, 4, false), (1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (5, 2, false), (6, 2, false), (5, 1, true), (6, 1, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (0, 3, false), (6, 3, false), (5, 2, false), (0, 1, true), (5, 1, true)],
    [(2, 4, false), (3, 4, false), (4, 4, false), (0, 3, false), (1, 3, false), (5, 3, false), (6, 3, false), (0, 1, true), (1, 1, true)],
    [(0, 4, false), (1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (6, 2, false), (5, 1, false), (6, 1, true), (5, 2, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (0, 3, false), (6, 3, false), (5, 1, false), (0, 1, true), (5, 2, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (6, 3, false), (0, 2, false), (5, 2, false), (0, 2, true), (5, 1, true)],
    [(2, 4, false), (3, 4, false), (4, 4, false), (1, 3, false), (5, 3, false), (6, 3, false), (0, 2, false), (1, 1, true), (0, 2, true)],
    [(0, 4, false), (1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (5, 1, false), (6, 1, false), (5, 2, true), (6, 2, true)],
    [(0, 4, false), (1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (6, 2, false), (6, 1, true), (5, 3, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (0, 3, false), (6, 3, false), (0, 1, true), (5, 3, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (6, 3, false), (0, 2, false), (5, 1, false), (0, 2, true), (5, 2, true)],
    [(2, 4, false), (3, 4, false), (4, 4, false), (5, 3, false), (6, 3, false), (0, 2, false), (1, 2, false), (0, 2, true), (1, 2, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (6, 3, false), (5, 2, false), (0, 1, false), (5, 1, true), (0, 3, true)],
    [(2, 4, false), (3, 4, false), (4, 4, false), (1, 3, false), (5, 3, false), (6, 3, false), (0, 1, false), (1, 1, true), (0, 3, true)],
    [(0, 4, false), (1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (6, 1, false), (6, 2, true), (5, 3, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (6, 3, false), (0, 2, false), (0, 2, true), (5, 3, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (6, 3, false), (0, 1, false), (5, 1, false), (0, 3, true), (5, 2, true)],
    [(2, 4, false), (3, 4, false), (4, 4, false), (5, 3, false), (6, 3, false), (1, 2, false), (0, 1, false), (1, 2, true), (0, 3, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (6, 3, false), (5, 2, false), (5, 1, true), (0, 4, true)],
    [(2, 4, false), (3, 4, false), (4, 4, false), (1, 3, false), (5, 3, false), (6, 3, false), (1, 1, true), (0, 4, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (0, 3, false), (5, 2, false), (6, 2, false), (0, 1, true), (5, 1, true), (6, 1, true)],
    [(2, 4, false), (3, 4, false), (4, 4, false), (0, 3, false), (1, 3, false), (6, 3, false), (5, 2, false), (0, 1, true), (1, 1, true), (5, 1, true)],
    [(3, 4, false), (4, 4, false), (0, 3, false), (1, 3, false), (2, 3, false), (5, 3, false), (6, 3, false), (0, 1, true), (1, 1, true), (2, 1, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (0, 3, false), (6, 2, false), (5, 1, false), (0, 1, true), (6, 1, true), (5, 2, true)],
    [(2, 4, false), (3, 4, false), (4, 4, false), (0, 3, false), (1, 3, false), (6, 3, false), (5, 1, false), (0, 1, true), (1, 1, true), (5, 2, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (0, 2, false), (5, 2, false), (6, 2, false), (0, 2, true), (5, 1, true), (6, 1, true)],
    [(2, 4, false), (3, 4, false), (4, 4, false), (1, 3, false), (6, 3, false), (0, 2, false), (5, 2, false), (1, 1, true), (0, 2, true), (5, 1, true)],
    [(3, 4, false), (4, 4, false), (1, 3, false), (2, 3, false), (5, 3, false), (6, 3, false), (0, 2, false), (1, 1, true), (2, 1, true), (0, 2, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (0, 3, false), (5, 1, false), (6, 1, false), (0, 1, true), (5, 2, true), (6, 2, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (0, 3, false), (6, 2, false), (0, 1, true), (6, 1, true), (5, 3, true)],
    [(2, 4, false), (3, 4, false), (4, 4, false), (0, 3, false), (1, 3, false), (6, 3, false), (0, 1, true), (1, 1, true), (5, 3, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (0, 2, false), (6, 2, false), (5, 1, false), (0, 2, true), (6, 1, true), (5, 2, true)],
    [(2, 4, false), (3, 4, false), (4, 4, false), (1, 3, false), (6, 3, false), (0, 2, false), (5, 1, false), (1, 1, true), (0, 2, true), (5, 2, true)],
    [(2, 4, false), (3, 4, false), (4, 4, false), (6, 3, false), (0, 2, false), (1, 2, false), (5, 2, false), (0, 2, true), (1, 2, true), (5, 1, true)],
    [(3, 4, false), (4, 4, false), (2, 3, false), (5, 3, false), (6, 3, false), (0, 2, false), (1, 2, false), (2, 1, true), (0, 2, true), (1, 2, true)],
    [(1, 4, false), (2, 4, false), (3, 4, false), (4, 4, false), (5, 2, false), (6, 2, false), (0, 1, false), (5, 1, true), (6, 1, true), (0, 3, true)],
    [(2, 4, false), (3, 4, false), (4, 4, false), (1, 3, false), (6, 3, false), (5, 2, false), (0, 1, false), (1, 1, true), (5, 1, true), (0, 3, true)],
    [(3, 4, false), (4, 4, false), (1, 3, false), (2, 3, false), (5, 3, false), (6, 3, false), (0, 1, false), (1, 1, true), (2, 1, true), (0, 3, true)],
    [(2, 4, false), (3, 4, false), (4, 4, false), (0, 3, false), (1, 3, false), (5, 2, false), (6, 2, false), (0, 1, true), (1, 1, true), (5, 1, true), (6, 1, true)],
    [(3, 4, false), (4, 4, false), (0, 3, false), (1, 3, false), (2, 3, false), (6, 3, false), (5, 2, false), (0, 1, true), (1, 1, true), (2, 1, true), (5, 1, true)],
    [(2, 4, false), (3, 4, false), (4, 4, false), (0, 3, false), (1, 3, false), (6, 2, false), (5, 1, false), (0, 1, true), (1, 1, true), (6, 1, true), (5, 2, true)],
    [(3, 4, false), (4, 4, false), (0, 3, false), (1, 3, false), (2, 3, false), (6, 3, false), (5, 1, false), (0, 1, true), (1, 1, true), (2, 1, true), (5, 2, true)],
    [(2, 4, false), (3, 4, false), (4, 4, false), (1, 3, false), (0, 2, false), (5, 2, false), (6, 2, false), (1, 1, true), (0, 2, true), (5, 1, true), (6, 1, true)],
    [(3, 4, false), (4, 4, false), (1, 3, false), (2, 3, false), (6, 3, false), (0, 2, false), (5, 2, false), (1, 1, true), (2, 1, true), (0, 2, true), (5, 1, true)],
    [(3, 4, false), (4, 4, false), (0, 3, false), (1, 3, false), (2, 3, false), (5, 2, false), (6, 2, false), (0, 1, true), (1, 1, true), (2, 1, true), (5, 1, true), (6, 1, true)] ]

/-- Deletion vectors of `plans53`, in the same order (p0..p4, q0, q1). -/
def vectors53 : List (List Nat) :=
  [ [0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0],
    [1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 2, 0],
    [2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 3, 0],
    [3, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 1],
    [1, 0, 0, 0, 0, 1, 0],
    [1, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 2, 1],
    [1, 0, 0, 0, 0, 2, 0],
    [2, 0, 0, 0, 0, 1, 0],
    [2, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 2, 2],
    [0, 0, 0, 0, 0, 3, 1],
    [1, 0, 0, 0, 0, 3, 0],
    [2, 0, 0, 0, 0, 2, 0],
    [2, 2, 0, 0, 0, 0, 0],
    [3, 0, 0, 0, 0, 1, 0],
    [3, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 3, 2],
    [2, 0, 0, 0, 0, 3, 0],
    [3, 0, 0, 0, 0, 2, 0],
    [3, 2, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 1, 0],
    [4, 1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 1, 1],
    [1, 1, 0, 0, 0, 1, 0],
    [1, 1, 1, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 2, 1],
    [1, 1, 0, 0, 0, 2, 0],
    [2, 0, 0, 0, 0, 1, 1],
    [2, 1, 0, 0, 0, 1, 0],
    [2, 1, 1, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 2, 2],
    [1, 0, 0, 0, 0, 3, 1],
    [1, 1, 0, 0, 0, 3, 0],
    [2, 0, 0, 0, 0, 2, 1],
    [2, 1, 0, 0, 0, 2, 0],
    [2, 2, 0, 0, 0, 1, 0],
    [2, 2, 1, 0, 0, 0, 0],
    [3, 0, 0, 0, 0, 1, 1],
    [3, 1, 0, 0, 0, 1, 0],
    [3, 1, 1, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 1, 1],
    [1, 1, 1, 0, 0, 1, 0],
    [1, 1, 0, 0, 0, 2, 1],
    [1, 1, 1, 0, 0, 2, 0],
    [2, 1, 0, 0, 0, 1, 1],
    [2, 1, 1, 0, 0, 1, 0],
    [1, 1, 1, 0, 0, 1, 1] ]

theorem plans53_length : plans53.length = 53 ∧ vectors53.length = 53 := by decide

def EvalT5 : Prop := S41.run 7 5 true planT5 = false
def EvalC1 : Prop := ∀ plan ∈ plans53, S41.run 7 5 true plan = false
def SoundT5 : Prop := EvalT5 → FivePencil
def SoundC1 : Prop := EvalC1 → NoCore

/-- The exact value from the four remaining obligations. -/
theorem A_41_12_7_of_search (s1 : SoundC1) (s5 : SoundT5) (e1 : EvalC1) (e5 : EvalT5) :
    IsGreatest {n : ℕ | ∃ C, BinaryCode C ∧ C.card = n} 26 :=
  A_41_12_7_of_computations (s5 e5) (s1 e1)

end FortyOne

#print axioms FortyOne.attainable
#print axioms FortyOne.binary_iff
#print axioms FortyOne.exists_typeX
#print axioms FortyOne.exists_clean_pair
#print axioms FortyOne.exists_core
#print axioms FortyOne.noPure_of_fivePencil
#print axioms FortyOne.A_41_12_7_of_computations
#print axioms FortyOne.A_41_12_7_of_search
