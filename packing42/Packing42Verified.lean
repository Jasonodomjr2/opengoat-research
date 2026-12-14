/-
A(42, 12, 7) = 30
Private verification copy for Jason Odom (Jasonodomjr2).
AI-assisted research and formalization. Lower construction by Jordan Boisclair.
Lean 4.36.0, mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Run in the pinned environment with lake env lean -j1 -s24000 Packing42Verified.lean.
This proof covers all 56 reduced Latin squares by verified relabelings to two
representatives. The exact packing and code theorems appear in §20.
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

/-! ## 1. Proof outline

Sections 2–5 build the three full pencils. Sections 6–7 extract a grid.
Sections 8–16 rule it out using two representative squares. Sections 17–20
verify the 30-block construction and state the exact maximum in both forms.
-/

/-! ## 2. Common -/
section

open Finset
namespace FortyTwo

abbrev P := Fin 42
abbrev Q := Option P
abbrev Fam (α : Type) := Finset (Finset α)
def pencil {α : Type} [DecidableEq α] (F : Fam α) (x : α) : Fam α :=
  F.filter fun b => x ∈ b
def Cov {α : Type} (F : Fam α) (x y : α) : Prop :=
  ∃ b ∈ F, x ∈ b ∧ y ∈ b
def reg (F : Fam P) : Finset P := univ.filter fun x => (pencil F x).card = 6
noncomputable def missed (F : Fam P) (x : P) : Finset P := by
  classical
  exact univ.filter fun y => y ≠ x ∧ ¬Cov F x y
def bad (F : Fam P) : Finset (Finset P × Finset P) :=
  (F ×ˢ F).filter fun ab => (ab.1 ∩ ab.2).card = 0

structure Pack (F : Fam P) : Prop where
  size : F.card = 31
  seven : ∀ b ∈ F, b.card = 7
  linear : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1

structure Stats (F : Fam P) : Prop where
  cap : ∀ x, (pencil F x).card ≤ 6
  many : 7 ≤ (reg F).card
  tight : (reg F).card = 7 → ∀ x ∉ reg F, (pencil F x).card = 5
  few : (bad F).card ≤ 20
  five : ∀ x ∈ reg F, (missed F x).card = 5
  apart : ∀ x ∈ reg F, ∀ y ∈ reg F, x ≠ y → Cov F x y → Disjoint (missed F x) (missed F y)
  cross : ∀ x ∈ reg F, ∀ y ∈ reg F, x ≠ y → Cov F x y →
    ∀ a ∈ pencil F x, ∀ b ∈ pencil F y, 1 ≤ (a ∩ b).card
  hits : ∀ x ∈ reg F, ∀ b ∈ F, x ∉ b → 1 ≤ (b ∩ missed F x).card
  single : ∀ x ∈ reg F, ∀ b ∈ F, x ∉ b →
    (∀ a ∈ pencil F x, 1 ≤ (a ∩ b).card) → (b ∩ missed F x).card = 1

structure Trio {α : Type} (F : Fam α) (x y z : α) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  cxy : Cov F x y
  cxz : Cov F x z
  cyz : Cov F y z
  off : ∀ b ∈ F, x ∈ b → y ∈ b → z ∉ b

structure Pure (F : Fam Q) (x y z : Q) : Prop where
  size : 24 ≤ F.card
  seven : ∀ b ∈ F, b.card = 7
  meet : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card = 1
  trio : Trio F x y z
  fullx : (pencil F x).card = 7
  fully : (pencil F y).card = 7
  fullz : (pencil F z).card = 7
end FortyTwo

end

/-! ## 3. Counts -/
section

/-!
# Degrees, disjoint pairs and regular pencils

Incidences with ordered block pairs count the sum of squares of the point
degrees. Separately, intersections with the pencil at a point partition
any set avoiding the point, apart from its missed points.
-/

open Finset

namespace FortyTwo

/-- The only multiplication rule for finite sums needed here.
A local proof lets us keep the dependencies of the witness check small. -/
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

/-- A point belongs to d² ordered intersections when its degree is d. -/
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

private theorem square_lower (n : ℕ) (h : n ≤ 6) :
    11 * n ≤ n * n + 30 := by
  interval_cases n <;> decide

private theorem diag_count {α : Type*} [DecidableEq α] (s : Finset α) :
    (∑ p ∈ s ×ˢ s, 6 * (if p.1 = p.2 then 1 else 0 : ℕ)) = 6 * #s := by
  rw [← nat_mul_sum, ← nat_card_filter, ← diag_eq_filter, diag_card]

/-- Disjoint nonempty hits of a set S by #S sets are singleton hits covering S. -/
private theorem hit_count {α β : Type*} [DecidableEq α]
    (S : Finset α) (P : Finset β) (f : β → Finset α)
    (h : (↑P : Set β).PairwiseDisjoint (fun B => S ∩ f B))
    (hc : #P = #S) (hne : ∀ B ∈ P, (S ∩ f B).Nonempty) :
    S ⊆ P.biUnion f ∧ ∀ B ∈ P, #(S ∩ f B) = 1 := by
  have hlo : ∀ B ∈ P, 1 ≤ #(S ∩ f B) := fun B hB => card_pos.mpr (hne B hB)
  have hcard : ∑ B ∈ P, #(S ∩ f B) = #(S ∩ P.biUnion f) := by
    rw [inter_biUnion, card_biUnion h]
  have hi : #(S ∩ P.biUnion f) ≤ #S := card_le_card inter_subset_left
  have heq : (∑ _ ∈ P, 1) = ∑ B ∈ P, #(S ∩ f B) :=
    le_antisymm (sum_le_sum hlo) (by rw [hcard, ← card_eq_sum_ones, hc]; exact hi)
  have heq' : S ∩ P.biUnion f = S :=
    eq_of_subset_of_card_le inter_subset_left
      (by rw [← hcard, ← heq, ← card_eq_sum_ones, hc])
  exact ⟨inter_eq_left.mp heq', fun B hB => ((sum_eq_sum_iff_of_le hlo).mp heq B hB).symm⟩

private theorem bound_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α))
    (size : ∀ A ∈ F, #A = 7)
    (cap : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) ≤ 1) :
    (∑ x, #(F.filter fun A => x ∈ A) * #(F.filter fun A => x ∈ A)) +
    #((F ×ˢ F).filter fun p => #(p.1 ∩ p.2) = 0) ≤ #F * #F + 6 * #F := by
  rw [incidence_sq_count, nat_card_filter, ← card_product, ← diag_count,
    ← sum_add_distrib, card_eq_sum_ones (F ×ˢ F), ← sum_add_distrib]
  apply sum_le_sum
  rintro ⟨A,B⟩ hp
  obtain ⟨hA,hB⟩ := mem_product.mp hp
  dsimp
  by_cases hd : #(A ∩ B) = 0
  · simp [hd]
  · rw [ite_eq_right hd]
    by_cases he : A = B
    · subst B
      simp [size A hA]
    · simpa [he] using cap A hA B hB he

private theorem restricted_disjoint {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (cap : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) ≤ 1)
    {x : α} {P : Finset (Finset α)}
    (hP : ∀ A ∈ P, A ∈ F ∧ x ∈ A) {S : Finset α} (hs : x ∉ S) :
    (↑P : Set (Finset α)).PairwiseDisjoint (fun A => S ∩ A) := by
  intro A hA B hB hne
  obtain ⟨a,xa⟩ := hP A hA
  obtain ⟨b,xb⟩ := hP B hB
  refine disjoint_left.mpr ?_
  intro y hya hyb
  obtain ⟨ys,ya⟩ := mem_inter.mp hya
  have yb := (mem_inter.mp hyb).2
  have hxy := card_le_one_iff.mp (cap A a B b hne)
    (mem_inter.mpr ⟨xa,xb⟩) (mem_inter.mpr ⟨ya,yb⟩)
  exact hs (hxy ▸ ys)

/-- Summing the upper bound of five plus one for each regular point also
characterizes equality in the lower bound on the regular count. -/
private theorem regularity {α : Type*} [Fintype α] (d : α → ℕ)
    (d6 : ∀ x, d x ≤ 6) (total : ∑ x, d x = 217) (n : Fintype.card α = 42) :
    7 ≤ #(univ.filter fun x => d x = 6) ∧
      (#(univ.filter fun x => d x = 6) = 7 → ∀ x, d x ≠ 6 → d x = 5) := by
  have h : ∀ x ∈ (univ : Finset α), d x ≤ 5 + if d x = 6 then 1 else 0 := by
    intro x _
    have := d6 x
    split <;> omega
  have hr : (∑ x, (5 + if d x = 6 then 1 else 0 : ℕ)) =
      210 + #(univ.filter fun x => d x = 6) := by
    rw [sum_add_distrib, ← nat_card_filter, sum_const, card_univ, n]; rfl
  have hb := sum_le_sum h
  rw [hr, total] at hb
  refine ⟨by omega, ?_⟩
  intro h7 x hx
  have he := (sum_eq_sum_iff_of_le h).mp (by rw [hr, total, h7]) x (mem_univ _)
  simpa [hx] using he

variable {F : Fam P}

/-- Count incidences in two ways, once for each point and once for each block. -/
private theorem total_degree (h : Pack F) : ∑ x, #(pencil F x) = 217 := by
  unfold pencil
  rw [incidence_count F (fun b => b), sum_const_nat (m := 7) h.seven, h.size]

/-- Each diagonal pair contributes seven instead of one. Each disjoint pair
contributes zero. For integers 0 to 6, the inequality d² ≥ 11d − 30
thus gives an upper bound on the number of ordered disjoint pairs. -/
private theorem few_bad (h : Pack F)
    (hd : ∀ x, #(pencil F x) ≤ 6) : #(bad F) ≤ 20 := by
  have h₁ : (∑ x, #(pencil F x) * #(pencil F x)) + #(bad F) ≤ #F * #F + 6 * #F :=
    bound_disjoint F h.seven h.linear
  have h₂ := sum_le_sum (s := (univ : Finset P)) (fun x _ => square_lower _ (hd x))
  rw [h.size] at h₁
  rw [← nat_mul_sum, total_degree h, sum_add_distrib, sum_const, card_fin] at h₂
  rw [show (42 • (30 : ℕ)) = 1260 by rfl] at h₂
  omega

/-- Every point of S is missed or belongs to one unique block through x. -/
private theorem pencil_count (h : Pack F) {x : P} {S : Finset P} (hx : x ∉ S) :
    #(S ∩ missed F x) + ∑ A ∈ pencil F x, #(S ∩ A) = #S := by
  have hm : S ∩ missed F x = S \ (pencil F x).biUnion (fun b => b) := by
    ext y
    by_cases hy : y ∈ S
    · have hne : y ≠ x := fun he => hx (he ▸ hy)
      simp [hy, hne, missed, Cov, pencil, and_assoc]
    · simp [hy]
  have hd := restricted_disjoint h.linear (P := pencil F x)
    (fun _ ha => mem_filter.mp ha) hx
  have hs : (∑ A ∈ pencil F x, #(S ∩ A)) = #(S ∩ (pencil F x).biUnion (fun b => b)) := by
    rw [inter_biUnion, card_biUnion hd]
  rw [hm, hs, add_comm, card_inter_add_card_sdiff]

private theorem companions (h : Pack F) (x : P) :
    #(missed F x) + #(pencil F x) * 6 = 41 := by
  classical
  let S : Finset P := univ.erase x
  have hc := pencil_count h (x := x) (S := S) (notMem_erase _ _)
  have hm : S ∩ missed F x = missed F x := by
    apply inter_eq_right.mpr
    intro y hy
    exact mem_erase.mpr ⟨(mem_filter.mp hy).2.1, mem_univ _⟩
  have hd : ∀ A ∈ pencil F x, #(S ∩ A) = 6 := by
    intro A hA
    obtain ⟨hA', xa⟩ := mem_filter.mp hA
    have hs : S ∩ A = A.erase x := by ext; simp [S]
    rw [hs, card_erase_of_mem xa, h.seven A hA']
  have hs : #S = 41 := by
    unfold S
    rw [card_erase_of_mem (mem_univ _), card_fin]
  rw [hm, sum_const_nat hd, hs] at hc
  exact hc

private theorem five_of_regular (h : Pack F) {x : P} (hx : x ∈ reg F) :
    #(missed F x) = 5 := by
  have he := companions h x
  rw [(mem_filter.mp hx).2] at he
  omega

/-- A block avoiding a regular center has at least one missed point.
It has exactly one if and only if it meets the entire pencil. -/
private theorem avoiding (h : Pack F) {x : P} (hx : x ∈ reg F)
    {B : Finset P} (hB : B ∈ F) (hxB : x ∉ B) :
    1 ≤ #(B ∩ missed F x) ∧
    (#(B ∩ missed F x) = 1 ↔ ∀ A ∈ pencil F x, 1 ≤ #(A ∩ B)) := by
  have hc := pencil_count h hxB
  rw [h.seven B hB] at hc
  have hle : ∀ A ∈ pencil F x, #(B ∩ A) ≤ 1 := by
    intro A hA
    obtain ⟨ha,xa⟩ := mem_filter.mp hA
    exact h.linear B hB A ha (fun he => hxB (he ▸ xa))
  have hone : (∑ _ ∈ pencil F x, 1 : ℕ) = 6 := by
    rw [← card_eq_sum_ones, (mem_filter.mp hx).2]
  have hsum := sum_le_sum hle
  refine ⟨by omega, ?_, ?_⟩
  · intro hs A hA
    have he := (sum_eq_sum_iff_of_le hle).mp (by omega) A hA
    rw [inter_comm, he]
  · intro hmeet
    have he : ∑ A ∈ pencil F x, #(B ∩ A) = ∑ _ ∈ pencil F x, 1 := by
      apply (sum_eq_sum_iff_of_le hle).mpr
      intro A hA
      exact le_antisymm (hle A hA) (by rw [inter_comm]; exact hmeet A hA)
    omega

/-- For two regular points sharing C, all five other blocks through y avoid x.
Each must hit the five missed points at x. These hits are pairwise disjoint,
so each is a singleton and together they cover the missed set. -/
private theorem shared (h : Pack F) {x y : P} (hx : x ∈ reg F) (hy : y ∈ reg F)
    (hne : x ≠ y) (hxy : Cov F x y) :
    Disjoint (missed F x) (missed F y) ∧
    ∀ A ∈ pencil F x, ∀ B ∈ pencil F y, 1 ≤ #(A ∩ B) := by
  classical
  obtain ⟨C,hC,xC,yC⟩ := hxy
  let T := (pencil F y).erase C
  have hT : ∀ B ∈ T, B ∈ F ∧ y ∈ B := fun _ hb => mem_filter.mp (mem_erase.mp hb).2
  have hxb : ∀ B ∈ T, x ∉ B := by
    intro B hb xb
    obtain ⟨hB,yb⟩ := hT B hb
    exact hne (card_le_one_iff.mp (h.linear B hB C hC (mem_erase.mp hb).1)
      (mem_inter.mpr ⟨xb,xC⟩) (mem_inter.mpr ⟨yb,yC⟩))
  have hmy : y ∉ missed F x :=
    fun hmy => (mem_filter.mp hmy).2.2 ⟨C,hC,xC,yC⟩
  have hd := restricted_disjoint h.linear hT hmy
  have ht : #T = #(missed F x) := by
    have hcy : C ∈ pencil F y := mem_filter.mpr ⟨hC,yC⟩
    unfold T
    rw [card_erase_of_mem hcy, (mem_filter.mp hy).2, five_of_regular h hx]
  have hits : ∀ B ∈ T, (missed F x ∩ B).Nonempty := by
    intro B hB
    rw [inter_comm]
    exact card_pos.mp (avoiding h hx (hT B hB).1 (hxb B hB)).1
  obtain ⟨sub,one⟩ := hit_count (missed F x) T (fun B => B) hd ht hits
  constructor
  · apply disjoint_left.mpr
    intro z hz hm
    obtain ⟨B,hB,zB⟩ := mem_biUnion.mp (sub hz)
    exact (mem_filter.mp hm).2.2 ⟨B,(hT B hB).1,(hT B hB).2,zB⟩
  · intro A hA B hB
    by_cases he : B = C
    · subst B
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨(mem_filter.mp hA).2,xC⟩⟩
    have bt : B ∈ T := mem_erase.mpr ⟨he,hB⟩
    apply (avoiding h hx (hT B bt).1 (hxb B bt)).2.mp _ A hA
    rw [inter_comm]
    exact one B bt

/-- Degree and incidence facts for a hypothetical 31-block packing. -/
theorem stats (h : Pack F) : Stats F := by
  have cap : ∀ x, #(pencil F x) ≤ 6 := by
    intro x
    have := companions h x
    omega
  obtain ⟨many,tight⟩ := regularity _ cap (total_degree h) (Fintype.card_fin 42)
  refine ⟨cap, many, ?_, few_bad h cap, fun _ => five_of_regular h,
    fun _ hx _ hy hne hxy => (shared h hx hy hne hxy).1,
    fun _ hx _ hy hne hxy => (shared h hx hy hne hxy).2,
    fun _ hx _ hb hxb => (avoiding h hx hb hxb).1,
    fun _ hx _ hb hxb => (avoiding h hx hb hxb).2.mpr⟩
  intro he x hx
  exact tight he x (fun h6 => hx (mem_filter.mpr ⟨mem_univ x,h6⟩))

end FortyTwo

end

/-! ## 4. Classes -/
section

open Finset

namespace FortyTwo

/-- A two-element set can be written as a pair starting with either member. -/
private lemma pair_at {β : Type*} [DecidableEq β] {w : Finset β} {u : β}
    (h : #w = 2) (hu : u ∈ w) : ∃ v, u ≠ v ∧ w = {u, v} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h
  rcases mem_insert.mp hu with h | h
  · exact ⟨b, h ▸ hab, by rw [h]⟩
  · rw [mem_singleton] at h
    exact ⟨a, by rw [h]; exact hab.symm, by rw [h, pair_comm]⟩

/-- The pairs outside a class of four would cover the seven remaining blocks.
If two pairs shared just one point, at least two blocks would contain both
other points. Thus the pairs are equal or disjoint. In fact each pair must
occur three times, which cannot partition a class of four. -/
private lemma no_four_pairs {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (R : Finset γ) (W : α → Finset β) (g : β → Finset γ)
    (ha : #A = 4) (hr : #R = 7)
    (hw : ∀ x ∈ A, #(W x) = 2)
    (hcov : ∀ x ∈ A, ∀ u v, W x = {u, v} → g u ∪ g v = R)
    (hdeg : ∀ x ∈ A, ∀ u ∈ W x, #(g u) + #(A.filter fun y => u ∉ W y) = 5)
    (hpair : ∀ u v, u ≠ v → #(g u ∩ g v) ≤ 1) : False := by
  have equal : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ W x, u ∈ W y → W x = W y := by
    intro x hx y hy u hux huy
    obtain ⟨v, _, hv⟩ := pair_at (hw x hx) hux
    obtain ⟨w, _, hw'⟩ := pair_at (hw y hy) huy
    by_cases h : v = w
    · rw [hv, hw', h]
    have hsub : R ⊆ g u ∪ (g v ∩ g w) := by
      intro b hb
      have h₁ : b ∈ g u ∪ g v := (hcov x hx u v hv).symm ▸ hb
      have h₂ : b ∈ g u ∪ g w := (hcov y hy u w hw').symm ▸ hb
      by_cases hu : b ∈ g u
      · exact mem_union_left _ hu
      exact mem_union_right _ (mem_inter.mpr
        ⟨(mem_union.mp h₁).resolve_left hu, (mem_union.mp h₂).resolve_left hu⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    have := hdeg x hx u hux
    have := hpair v w h
    omega
  let other (x : α) := A.filter fun y => W y ≠ W x
  have count : ∀ x ∈ A, #(other x) = 1 := by
    intro x hx
    have deg : ∀ u ∈ W x, #(g u) + #(other x) = 5 := by
      intro u hu
      have he : other x = A.filter fun y => u ∉ W y := by
        apply filter_congr
        intro y hy
        exact ⟨fun h h' => h (equal y hy x hx u h' hu), fun h h' => h (h'.symm ▸ hu)⟩
      rw [he]
      exact hdeg x hx u hu
    obtain ⟨u, v, huv, hxw⟩ := card_eq_two.mp (hw x hx)
    have hd₁ := deg u (by simp [hxw])
    have hd₂ := deg v (by simp [hxw])
    -- The two incidence counts coincide. Their sum is either seven or eight,
    -- so both equal four. Exactly one member of A uses a different pair.
    have h := card_union_add_card_inter (g u) (g v)
    rw [hcov x hx u v hxw, hr] at h
    have := hpair u v huv
    omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #A by omega)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < #(other x) by rw [count x hx]; decide)
  obtain ⟨hy, hyx⟩ := mem_filter.mp hy
  -- Two distinct pairs leave at most one exception each, but every
  -- member of A would have to be an exception to at least one of them.
  have sub : A ⊆ other x ∪ other y := by
    intro z hz
    by_cases h : W z = W x
    · exact mem_union_right _ (mem_filter.mpr ⟨hz, fun h' => hyx (h'.symm.trans h)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, h⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [count x hx, count y hy, ha] at h
  omega

variable {F : Fam P} {x y z : P} {A B : Finset P}

private def Link (F : Fam P) (x y : P) : Prop := x ≠ y ∧ Cov F x y

private lemma Link.symm (h : Link F x y) : Link F y x := by
  obtain ⟨hne, b, hb, hx, hy⟩ := h
  exact ⟨hne.symm, b, hb, hy, hx⟩

private lemma missed_iff : y ∈ missed F x ↔ y ≠ x ∧ ¬Cov F x y := by
  simp [missed]

/-- No third point can be missed by the endpoints of a covered regular pair. -/
private lemma link_or (hs : Stats F) (hx : x ∈ reg F) (hy : y ∈ reg F)
    (h : Link F x y) (z : P) : Link F x z ∨ Link F y z := by
  by_cases hxz : x = z
  · subst z
    exact .inr h.symm
  by_cases hyz : y = z
  · subst z
    exact .inl h
  by_cases h₁ : Cov F x z
  · exact .inl ⟨hxz, h₁⟩
  right
  refine ⟨hyz, ?_⟩
  by_contra h₂
  exact disjoint_left.mp (hs.apart x hx y hy h.1 h.2)
    (missed_iff.mpr ⟨Ne.symm hxz, h₁⟩) (missed_iff.mpr ⟨Ne.symm hyz, h₂⟩)

private lemma unique_block (hp : Pack F) {a b : Finset P} (ha : a ∈ F) (hb : b ∈ F)
    (hxy : x ≠ y) (hxa : x ∈ a) (hya : y ∈ a) (hxb : x ∈ b) (hyb : y ∈ b) :
    a = b := by
  by_contra h
  exact hxy (card_le_one_iff.mp (hp.linear a ha b hb h)
    (mem_inter.mpr ⟨hxa, hxb⟩) (mem_inter.mpr ⟨hya, hyb⟩))

private lemma pencil_inter_le (hp : Pack F) (hxy : x ≠ y) :
    #(pencil F x ∩ pencil F y) ≤ 1 := by
  apply card_le_one_iff.mpr
  intro a b ha hb
  simp only [pencil, mem_inter, mem_filter] at ha hb
  exact unique_block hp ha.1.1 hb.1.1 hxy ha.1.2 ha.2.2 hb.1.2 hb.2.2

private lemma pencil_size (hx : x ∈ reg F) : #(pencil F x) = 6 := (mem_filter.mp hx).2

/-- The members of an independent class have disjoint pencils. -/
private def Independent (F : Fam P) (A : Finset P) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ¬ Link F x y

private lemma Independent.pencils (ha : Independent F A) :
    (↑A : Set P).PairwiseDisjoint (pencil F) := by
  intro x hx y hy hxy
  apply disjoint_left.mpr
  intro b hbx hby
  exact ha x hx y hy ⟨hxy, b, (mem_filter.mp hbx).1,
    (mem_filter.mp hbx).2, (mem_filter.mp hby).2⟩

private def touch (F : Fam P) (A : Finset P) : Fam P := A.biUnion (pencil F)

private lemma touch_sub (F : Fam P) (A : Finset P) : touch F A ⊆ F :=
  biUnion_subset.mpr fun _ _ => filter_subset _ _

private lemma touch_card (ha : A ⊆ reg F) (hia : Independent F A) :
    #(touch F A) = #A * 6 := by
  rw [touch, card_biUnion hia.pencils]
  exact sum_const_nat fun _ hx => pencil_size (ha hx)

private lemma class_size (hp : Pack F) (ha : A ⊆ reg F) (hia : Independent F A) :
    #A ≤ 5 := by
  have h := card_le_card (touch_sub F A)
  rw [touch_card ha hia, hp.size] at h
  omega

/-- Count members of one pencil that are also in a class of pencils. -/
private lemma touch_inter (hp : Pack F) (hia : Independent F A) (hx : x ∉ A) :
    #(pencil F x ∩ touch F A) = #(A.filter fun y => x ∉ missed F y) := by
  have hd : (↑A : Set P).PairwiseDisjoint (fun y => pencil F x ∩ pencil F y) :=
    hia.pencils.mono fun _ => inter_subset_right
  rw [touch, inter_biUnion, card_biUnion hd, nat_card_filter]
  apply sum_congr rfl
  intro y hy
  have hxy : x ≠ y := fun h => hx (h.symm ▸ hy)
  have hle := pencil_inter_le hp hxy
  split
  · next h =>
    have hc : Cov F y x := by
      by_contra hn
      exact h (missed_iff.mpr ⟨hxy, hn⟩)
    obtain ⟨b, hb, hyb, hxb⟩ := hc
    exact le_antisymm hle (one_le_card.mpr ⟨b, mem_inter.mpr
      ⟨mem_filter.mpr ⟨hb, hxb⟩, mem_filter.mpr ⟨hb, hyb⟩⟩⟩)
  · next h =>
    have hm := (missed_iff.mp (not_not.mp h)).2
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    simp only [pencil, mem_inter, mem_filter] at hb
    exact hm ⟨b, hb.1.1, hb.2.2, hb.1.2⟩

private lemma two_sizes (a b : ℕ) (ha : a ≤ 5) (hb : b ≤ 5)
    (hc : 7 ≤ a + b) (hd : b * 6 + a * 6 ≤ 31 + b * a) :
    a + b = 7 ∧ (a = 4 ∨ b = 4) := by
  interval_cases a <;> omega

/-- Two independent classes covering the regulars must have sizes four and three. -/
private lemma two_classes (hp : Pack F) (hs : Stats F)
    (ha : A ⊆ reg F) (hb : B ⊆ reg F)
    (hia : Independent F A) (hib : Independent F B)
    (hd : Disjoint A B) (hu : A ∪ B = reg F) :
    #(reg F) = 7 ∧ (#A = 4 ∨ #B = 4) := by
  have hcross : #(touch F B ∩ touch F A) ≤ #B * #A := by
    unfold touch
    rw [biUnion_inter]
    apply card_biUnion_le.trans
    rw [← sum_const_nat (s := B) (f := fun _ => #A) (fun _ _ => rfl)]
    apply sum_le_sum
    intro x hx
    rw [← touch, touch_inter hp hia (disjoint_right.mp hd hx)]
    exact card_filter_le _ _
  have hbound : #B * 6 + #A * 6 ≤ 31 + #B * #A := by
    have hlo := card_union_add_card_inter (touch F B) (touch F A)
    have hhi := card_le_card (union_subset (touch_sub F B) (touch_sub F A))
    rw [touch_card hb hib, touch_card ha hia] at hlo
    rw [hp.size] at hhi
    omega
  have hn : #(reg F) = #A + #B := by rw [← hu, card_union_of_disjoint hd]
  have hm := hs.many
  rw [hn] at hm ⊢
  exact two_sizes _ _ (class_size hp ha hia) (class_size hp hb hib) hm hbound

/-- For each member of a class of four, the three classmates account for
three of the five misses. The other two form the forbidden covering pairs. -/
private lemma no_class_four (hp : Pack F) (hs : Stats F)
    (ha : A ⊆ reg F) (hia : Independent F A)
    (hfull : ∀ x ∈ A, ∀ y ∈ reg F, y ∉ A → Link F x y)
    (hn : #(reg F) = 7) (hfour : #A = 4) : False := by
  let R := F \ touch F A
  let W := fun x => missed F x \ A
  let g := fun u => pencil F u \ touch F A
  have hr : #R = 7 := by
    rw [show R = F \ touch F A from rfl, card_sdiff_of_subset (touch_sub F A),
      hp.size, touch_card ha hia, hfour]
  apply no_four_pairs A R W g hfour hr
  · intro x hx
    have hi : missed F x ∩ A = A.erase x := by
      ext y
      rw [mem_inter, missed_iff, mem_erase]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
        ⟨⟨h.1, fun hc => hia x hx y h.2 ⟨h.1.symm, hc⟩⟩, h.2⟩⟩
    have h := card_sdiff_add_card_inter (missed F x) A
    rw [hi, card_erase_of_mem hx, hfour, hs.five x (ha hx)] at h
    unfold W
    omega
  · intro x hx u v hpw
    have sub : ∀ a, g a ⊆ R := by
      intro a b h
      obtain ⟨h₁, h₂⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨(mem_filter.mp h₁).1, h₂⟩
    apply Subset.antisymm (union_subset (sub u) (sub v))
    intro b hb
    obtain ⟨hbf, hbt⟩ := mem_sdiff.mp hb
    have hnone : ∀ a ∈ A, a ∉ b := by
      intro a ha hab
      exact hbt (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hbf, hab⟩⟩)
    obtain ⟨w, hw⟩ := one_le_card.mp (hs.hits x (ha hx) b hbf (hnone x hx))
    obtain ⟨hwb, hwm⟩ := mem_inter.mp hw
    have hww : w ∈ W x := mem_sdiff.mpr ⟨hwm, fun hw' => hnone w hw' hwb⟩
    have hwg : b ∈ g w := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hbf, hwb⟩, hbt⟩
    rw [hpw, mem_insert, mem_singleton] at hww
    rcases hww with rfl | rfl
    · exact mem_union_left _ hwg
    · exact mem_union_right _ hwg
  · intro x hx u hu
    obtain ⟨hum, hua⟩ := mem_sdiff.mp hu
    have hur : u ∉ reg F := fun h => (missed_iff.mp hum).2 (hfull x hx u h hua).2
    have he : (A.filter fun y => u ∉ W y) = (A.filter fun y => u ∉ missed F y) := by
      simp [W, hua]
    rw [he, ← touch_inter hp hia hua, ← hs.tight hn u hur]
    exact card_sdiff_add_card_inter _ _
  · intro u v huv
    exact (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans
      (pencil_inter_le hp huv)

/-- Fix a regular point and separate its class from the remaining regulars.
If the latter contained no linked pair, these would be the only two classes. -/
private lemma three_classes (hp : Pack F) (hs : Stats F) :
    ∃ x ∈ reg F, ∃ y ∈ reg F, ∃ z ∈ reg F, Link F x y ∧ Link F x z ∧ Link F y z := by
  classical
  obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 7) hs.many)
  let A := (reg F).filter fun y => ¬Link F x y
  let B := reg F \ A
  have ha : A ⊆ reg F := filter_subset _ _
  have hb : B ⊆ reg F := sdiff_subset
  have ha' : ∀ y ∈ A, ¬Link F x y := fun _ hy => (mem_filter.mp hy).2
  have hb' : ∀ y ∈ B, Link F x y := by
    intro y hy
    by_contra h
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hb hy, h⟩)
  have hia : Independent F A := by
    intro a h₁ b h₂ h
    rcases link_or hs (ha h₁) (ha h₂) h x with h' | h'
    · exact ha' a h₁ h'.symm
    · exact ha' b h₂ h'.symm
  have cross : ∀ a ∈ A, ∀ b ∈ B, Link F a b := by
    intro a h₁ b h₂
    exact ((link_or hs hx (hb h₂) (hb' b h₂) a).resolve_left (ha' a h₁)).symm
  by_contra h
  have hib : Independent F B := fun y hy z hz hyz =>
    h ⟨x, hx, y, hb hy, z, hb hz, hb' y hy, hb' z hz, hyz⟩
  obtain ⟨hn, hsz⟩ := two_classes hp hs ha hb hia hib disjoint_sdiff (union_sdiff_of_subset ha)
  rcases hsz with h₁ | h₂
  · refine no_class_four hp hs ha hia ?_ hn h₁
    exact fun a haa b hbr hba => cross a haa b (mem_sdiff.mpr ⟨hbr, hba⟩)
  · refine no_class_four hp hs hb hib ?_ hn h₂
    intro b hbb a har hab
    have haa : a ∈ A := by
      by_contra h'
      exact hab (mem_sdiff.mpr ⟨har, h'⟩)
    exact (cross a haa b hbb).symm

/-- If all regulars lay on one block, their five remaining blocks apiece
would give at least 35 distinct blocks. -/
private lemma regular_off (hp : Pack F) (hs : Stats F) {b : Finset P} (hb : b ∈ F) :
    ∃ w ∈ reg F, w ∉ b := by
  by_contra h
  have hall : reg F ⊆ b := by
    intro x hx
    by_contra h'
    exact h ⟨x, hx, h'⟩
  let g := fun x => (pencil F x).erase b
  have hd : (↑(reg F) : Set P).PairwiseDisjoint g := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro a hax hay
    obtain ⟨hab, hax⟩ := mem_erase.mp hax
    obtain ⟨haf, hxa⟩ := mem_filter.mp hax
    have hya := (mem_filter.mp (mem_erase.mp hay).2).2
    exact hab (unique_block hp haf hb hxy hxa hya (hall hx) (hall hy))
  have hdeg : ∀ x ∈ reg F, #(g x) = 5 := by
    intro x hx
    have hbx : b ∈ pencil F x := mem_filter.mpr ⟨hb, hall hx⟩
    rw [show g x = (pencil F x).erase b from rfl, card_erase_of_mem hbx, pencil_size hx]
  have hsub : (reg F).biUnion g ⊆ F := by
    apply biUnion_subset.mpr
    exact fun x _ => (erase_subset b (pencil F x)).trans (filter_subset _ _)
  have hc := card_le_card hsub
  rw [card_biUnion hd, sum_const_nat hdeg, hp.size] at hc
  have := hs.many
  omega

private lemma trio_off (hp : Pack F) (hxy : Link F x y) (hxz : Link F x z)
    (hyz : Link F y z) {b : Finset P} (hb : b ∈ F)
    (hx : x ∈ b) (hy : y ∈ b) (hz : z ∉ b) : Trio F x y z := by
  refine ⟨hxy.1, hxz.1, hyz.1, hxy.2, hxz.2, hyz.2, ?_⟩
  intro a ha hxa hya
  rw [unique_block hp ha hb hxy.1 hxa hya hx hy]
  exact hz

/-- Three regular points from distinct classes can be chosen noncollinear. -/
theorem trio_exists (hp : Pack F) (hs : Stats F) :
    ∃ x ∈ reg F, ∃ y ∈ reg F, ∃ z ∈ reg F, Trio F x y z := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := three_classes hp hs
  obtain ⟨b, hb, hxb, hyb⟩ := hxy.2
  by_cases hzb : z ∈ b
  · -- A fourth regular point off the block links to at least two of x, y, z.
    obtain ⟨w, hw, hwb⟩ := regular_off hp hs hb
    rcases link_or hs hx hy hxy w with hxw | hyw
    · rcases link_or hs hy hz hyz w with hyw | hzw
      · exact ⟨x, hx, y, hy, w, hw, trio_off hp hxy hxw hyw hb hxb hyb hwb⟩
      · exact ⟨x, hx, z, hz, w, hw, trio_off hp hxz hxw hzw hb hxb hzb hwb⟩
    · rcases link_or hs hx hz hxz w with hxw | hzw
      · exact ⟨x, hx, y, hy, w, hw, trio_off hp hxy hxw hyw hb hxb hyb hwb⟩
      · exact ⟨y, hy, z, hz, w, hw, trio_off hp hyz hyw hzw hb hyb hzb hwb⟩
  · exact ⟨x, hx, y, hy, z, hz, trio_off hp hxy hxz hyz hb hxb hyb hzb⟩

end FortyTwo

end

/-! ## 5. Extend -/
section

open Finset
namespace FortyTwo
namespace Extension

/-- For each unordered bad pair, delete one endpoint outside the protected set.
The two orientations in the count are removed together. -/
private theorem cover {α : Type} [DecidableEq α] (P : α → Prop) (n : ℕ)
    (D : Finset (α × α))
    (hD : ∀ a b, (a, b) ∈ D → (b, a) ∈ D ∧ a ≠ b ∧ ¬(P a ∧ P b))
    (hc : D.card ≤ 2 * n) :
    ∃ R : Finset α, R.card ≤ n ∧ (∀ a ∈ R, ¬P a) ∧
      ∀ a b, (a, b) ∈ D → a ∈ R ∨ b ∈ R := by
  induction n generalizing D with
  | zero =>
    have he : D = ∅ := card_eq_zero.mp (by omega)
    exact ⟨∅, by simp, by simp, by simp [he]⟩
  | succ n ih =>
    rcases D.eq_empty_or_nonempty with he | ⟨⟨a, b⟩, hab⟩
    · exact ⟨∅, by simp, by simp, by simp [he]⟩
    obtain ⟨hba, hne, hp⟩ := hD a b hab
    have hn : (b, a) ≠ (a, b) := fun h => hne (congrArg Prod.snd h)
    let E := (D.erase (a, b)).erase (b, a)
    have ec : E.card ≤ 2 * n := by
      dsimp [E]
      rw [card_erase_of_mem (mem_erase.mpr ⟨hn, hba⟩), card_erase_of_mem hab]
      omega
    have eh : ∀ x y, (x, y) ∈ E → (y, x) ∈ E ∧ x ≠ y ∧ ¬(P x ∧ P y) := by
      intro x y h
      obtain ⟨h₁, h₂, hxy⟩ := (show (x,y) ≠ (b,a) ∧ (x,y) ≠ (a,b) ∧ (x,y) ∈ D from
        by simpa only [E, mem_erase] using h)
      obtain ⟨hyx, hnxy, hpxy⟩ := hD x y hxy
      exact ⟨mem_erase.mpr ⟨fun h => h₂ (congrArg Prod.swap h),
        mem_erase.mpr ⟨fun h => h₁ (congrArg Prod.swap h), hyx⟩⟩, hnxy, hpxy⟩
    obtain ⟨R, hR, hP, hcov⟩ := ih E eh ec
    obtain ⟨c, hcP, hcab⟩ : ∃ c, ¬P c ∧ (c = a ∨ c = b) := by
      by_cases ha : P a
      · exact ⟨b, fun hb => hp ⟨ha, hb⟩, .inr rfl⟩
      · exact ⟨a, ha, .inl rfl⟩
    refine ⟨insert c R, (card_insert_le _ _).trans (Nat.succ_le_succ hR), ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact hcP
      · exact hP x h
    · intro x y hxy
      by_cases h₁ : (x,y) = (b,a)
      · cases h₁
        rcases hcab with rfl | rfl <;> simp
      by_cases h₂ : (x,y) = (a,b)
      · cases h₂
        rcases hcab with rfl | rfl <;> simp
      exact (hcov x y (mem_erase.mpr ⟨h₁, mem_erase.mpr ⟨h₂, hxy⟩⟩)).imp
        (mem_insert_of_mem) (mem_insert_of_mem)

/-- A mutually intersecting subfamily retaining all pencils at the centers. -/
private structure Core (F G : Fam P) (C : Finset P) : Prop where
  many : 21 ≤ G.card
  sub : G ⊆ F
  keep : ∀ u ∈ C, pencil F u ⊆ G
  meet : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → (a ∩ b).card = 1

variable {F G : Fam P} {C : Finset P}

private theorem thin (h : Pack F) (s : Stats F) (hr : C ⊆ reg F)
    (hc : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Cov F u v) : ∃ G, Core F G C := by
  let protect (a : Finset P) := ∃ u ∈ C, u ∈ a
  have hd : ∀ a b, (a,b) ∈ bad F →
      (b,a) ∈ bad F ∧ a ≠ b ∧ ¬(protect a ∧ protect b) := by
    intro a b hab
    obtain ⟨⟨ha,hb⟩, h0⟩ := (show (a ∈ F ∧ b ∈ F) ∧ (a ∩ b).card = 0 from
      by simpa only [bad, mem_filter, mem_product] using hab)
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩, ?_⟩, ?_, ?_⟩
    · simpa only [inter_comm b a] using h0
    · rintro rfl
      rw [inter_self, h.seven a ha] at h0
      contradiction
    · rintro ⟨⟨u, hu, hua⟩, ⟨v, hv, hvb⟩⟩
      have hpos : 1 ≤ (a ∩ b).card := by
        by_cases huv : u = v
        · subst v
          exact card_pos.mpr ⟨u,mem_inter.mpr ⟨hua,hvb⟩⟩
        exact s.cross u (hr hu) v (hr hv) huv (hc u hu v hv huv)
          a (mem_filter.mpr ⟨ha,hua⟩) b (mem_filter.mpr ⟨hb,hvb⟩)
      omega
  obtain ⟨R, hR, hp, hcover⟩ := cover protect 10 (bad F) hd s.few
  refine ⟨F \ R, ?_, sdiff_subset, ?_, ?_⟩
  · have := le_card_sdiff R F
    rw [h.size] at this
    omega
  · intro u hu a ha
    obtain ⟨ha, hua⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨ha, fun hm => hp a hm ⟨u,hu,hua⟩⟩
  · intro a ha b hb hne
    obtain ⟨ha, hna⟩ := mem_sdiff.mp ha
    obtain ⟨hb, hnb⟩ := mem_sdiff.mp hb
    have hle := h.linear a ha b hb hne
    have hne0 : (a ∩ b).card ≠ 0 := fun h0 =>
      (hcover a b (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,h0⟩)).elim hna hnb
    omega

/-- The old blocks avoid the point at infinity, represented by `none`. -/
private def old (B : Finset P) : Finset Q := B.image some

@[simp] private theorem old_mem {u : P} {B : Finset P} : some u ∈ old B ↔ u ∈ B := by
  simp [old]

@[simp] private theorem old_none {B : Finset P} : none ∉ old B := by simp [old]

private theorem old_inj : Function.Injective old :=
  image_injective (Option.some_injective _)

@[simp] private theorem old_card (B : Finset P) : (old B).card = B.card :=
  card_image_of_injective B (Option.some_injective _)

private theorem old_meet (A B : Finset P) :
    (old A ∩ old B).card = (A ∩ B).card := by
  unfold old
  rw [← image_inter _ _ (Option.some_injective _), card_image_of_injective _
    (Option.some_injective _)]

/-- Adjoin infinity to a center and the five points it misses. -/
private noncomputable def fresh (F : Fam P) (u : P) : Finset Q :=
  insert none (old (insert u (missed F u)))

private noncomputable def enlarged (F G : Fam P) (C : Finset P) : Fam Q :=
  G.image old ∪ C.image (fresh F)

private theorem fresh_not_old {u : P} {B : Finset P} : fresh F u ≠ old B := by
  intro h
  have hm : none ∈ fresh F u := mem_insert_self _ _
  rw [h] at hm
  exact old_none hm

private theorem fresh_size (s : Stats F) {u : P} (hu : u ∈ reg F) : (fresh F u).card = 7 := by
  classical
  have hn : u ∉ missed F u := fun hm => (mem_filter.mp hm).2.1 rfl
  rw [fresh, card_insert_of_notMem old_none, old_card, card_insert_of_notMem hn, s.five u hu]

private theorem cov_rev {u v : P} (h : Cov F u v) : Cov F v u := by
  obtain ⟨b, hb, hu, hv⟩ := h
  exact ⟨b, hb, hv, hu⟩

private theorem not_missed {u v : P} (h : Cov F u v) : v ∉ missed F u := by
  classical
  exact fun hm => (mem_filter.mp hm).2.2 h

private theorem fresh_meet (s : Stats F) {u v : P} (hu : u ∈ reg F) (hv : v ∈ reg F)
    (hne : u ≠ v) (h : Cov F u v) : (fresh F u ∩ fresh F v).card = 1 := by
  have hd : Disjoint (insert u (missed F u)) (insert v (missed F v)) := by
    rw [disjoint_insert_left, disjoint_insert_right]
    exact ⟨by simp [hne, not_missed (cov_rev h)], not_missed h, s.apart u hu v hv hne h⟩
  unfold fresh
  rw [← insert_inter_distrib, card_insert_of_notMem (by simp), old_meet,
    disjoint_iff_inter_eq_empty.mp hd, card_empty]

private theorem old_fresh (s : Stats F) (g : Core F G C) {u : P}
    (hu : u ∈ C) (hr : u ∈ reg F) {b : Finset P} (hb : b ∈ G) :
    (old b ∩ fresh F u).card = 1 := by
  rw [fresh, inter_insert_of_notMem old_none, old_meet]
  by_cases hub : u ∈ b
  · have hd : Disjoint b (missed F u) := disjoint_left.mpr fun _ ht =>
      not_missed ⟨b, g.sub hb, hub, ht⟩
    simp [inter_insert_of_mem hub, disjoint_iff_inter_eq_empty.mp hd, card_singleton]
  · rw [inter_insert_of_notMem hub]
    apply s.single u hr b (g.sub hb) hub
    intro a ha
    have hn : a ≠ b := fun e => hub (e ▸ (mem_filter.mp ha).2)
    exact (g.meet a (g.keep u hu ha) b hb hn).ge

private theorem center_iff (hc : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Cov F u v)
    {u v : P} (hu : u ∈ C) (hv : v ∈ C) : some u ∈ fresh F v ↔ u = v := by
  by_cases he : u = v
  · simp [fresh, he]
  · simp [fresh, he, not_missed (hc v hv u hu (Ne.symm he))]

private theorem enlarged_size (g : Core F G C) (hc : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Cov F u v)
    (ct : C.card = 3) : 24 ≤ (enlarged F G C).card := by
  have hd : Disjoint (G.image old) (C.image (fresh F)) := by
    apply disjoint_left.mpr
    intro B h1 h2
    obtain ⟨b, _, rfl⟩ := mem_image.mp h1
    obtain ⟨u, _, h⟩ := mem_image.mp h2
    exact fresh_not_old h
  have hinj : Set.InjOn (fresh F) ↑C := by
    intro u hu v hv h
    apply (center_iff hc hu hv).mp
    rw [← h]
    exact (center_iff hc hu hu).mpr rfl
  rw [enlarged, card_union_of_disjoint hd, card_image_of_injective _ old_inj,
    card_image_of_injOn hinj, ct]
  have := g.many
  omega

private theorem enlarged_seven (h : Pack F) (s : Stats F) (g : Core F G C)
    (hr : C ⊆ reg F) : ∀ b ∈ enlarged F G C, b.card = 7 := by
  intro b hb
  rcases mem_union.mp hb with ho | hn
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp ho
    rw [old_card, h.seven a (g.sub ha)]
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hn
    exact fresh_size s (hr hu)

private theorem enlarged_meet (s : Stats F) (g : Core F G C) (hr : C ⊆ reg F)
    (hc : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Cov F u v) :
    ∀ a ∈ enlarged F G C, ∀ b ∈ enlarged F G C, a ≠ b → (a ∩ b).card = 1 := by
  intro a ha b hb hn
  rcases mem_union.mp ha with ho | hf
  · obtain ⟨a, haG, rfl⟩ := mem_image.mp ho
    rcases mem_union.mp hb with ho | hf
    · obtain ⟨b, hbG, rfl⟩ := mem_image.mp ho
      rw [old_meet]
      exact g.meet a haG b hbG (fun e => hn (congrArg old e))
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hf
      exact old_fresh s g hu (hr hu) haG
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hf
    rcases mem_union.mp hb with ho | hf
    · obtain ⟨b, hbG, rfl⟩ := mem_image.mp ho
      rw [inter_comm]
      exact old_fresh s g hu (hr hu) hbG
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hf
      have hne : u ≠ v := fun e => hn (congrArg (fresh F) e)
      exact fresh_meet s (hr hu) (hr hv) hne (hc u hu v hv hne)

private theorem full (g : Core F G C) (hr : C ⊆ reg F)
    (hc : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Cov F u v) {u : P} (hu : u ∈ C) :
    (pencil (enlarged F G C) (some u)).card = 7 := by
  have he : pencil (enlarged F G C) (some u) = insert (fresh F u) ((pencil F u).image old) := by
    ext b
    constructor
    · intro h
      obtain ⟨hb, hub⟩ := mem_filter.mp h
      rcases mem_union.mp hb with ho | hf
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp ho
        exact mem_insert_of_mem (mem_image_of_mem old
          (mem_filter.mpr ⟨g.sub ha, old_mem.mp hub⟩))
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hf
        rw [(center_iff hc hu hv).mp hub]
        exact mem_insert_self _ _
    · intro h
      rcases mem_insert.mp h with rfl | ho
      · exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ hu),
          (center_iff hc hu hu).mpr rfl⟩
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp ho
        exact mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ (g.keep u hu ha)),
          old_mem.mpr (mem_filter.mp ha).2⟩
  have hn : fresh F u ∉ (pencil F u).image old := by
    intro h
    obtain ⟨a, _, ha⟩ := mem_image.mp h
    exact fresh_not_old ha.symm
  rw [he, card_insert_of_notMem hn, card_image_of_injective _ old_inj, (mem_filter.mp (hr hu)).2]

private theorem enlarged_cov (g : Core F G C) {u v : P} (hu : u ∈ C) (h : Cov F u v) :
    Cov (enlarged F G C) (some u) (some v) := by
  obtain ⟨a, ha, hua, hva⟩ := h
  have hG := g.keep u hu (mem_filter.mpr ⟨ha,hua⟩)
  exact ⟨old a, mem_union_left _ (mem_image_of_mem old hG), old_mem.mpr hua, old_mem.mpr hva⟩

private theorem enlarged_trio (g : Core F G C)
    (hc : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Cov F u v) {x y z : P}
    (hx : x ∈ C) (hy : y ∈ C) (t : Trio F x y z) :
    Trio (enlarged F G C) (some x) (some y) (some z) := by
  refine ⟨fun e => t.xy (Option.some.inj e), fun e => t.xz (Option.some.inj e),
    fun e => t.yz (Option.some.inj e), enlarged_cov g hx t.cxy, enlarged_cov g hx t.cxz,
    enlarged_cov g hy t.cyz, ?_⟩
  intro b hb hxb hyb hzb
  rcases mem_union.mp hb with ho | hf
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp ho
    exact t.off a (g.sub ha) (old_mem.mp hxb) (old_mem.mp hyb) (old_mem.mp hzb)
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hf
    exact t.xy (((center_iff hc hx hu).mp hxb).trans ((center_iff hc hy hu).mp hyb).symm)

end Extension

open Extension in
/-- Protect the three pencils while deleting at most ten old blocks. Their
extensions through a common point at infinity yield three full pencils. -/
theorem extend_pure {F : Fam P} (hp : Pack F) (hs : Stats F) {x y z : P}
    (hx : x ∈ reg F) (hy : y ∈ reg F) (hz : z ∈ reg F) (ht : Trio F x y z) :
    ∃ G : Fam Q, Pure G (some x) (some y) (some z) := by
  let C : Finset P := {x,y,z}
  have htC : C.card = 3 := by simp [C, ht.xy, ht.xz, ht.yz]
  have hr : C ⊆ reg F := by
    intro u hu
    simp only [C, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hc : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Cov F u v := by
    intro u hu v hv hn
    simp only [C, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · contradiction
    · exact ht.cxy
    · exact ht.cxz
    · exact cov_rev ht.cxy
    · contradiction
    · exact ht.cyz
    · exact cov_rev ht.cxz
    · exact cov_rev ht.cyz
    · contradiction
  obtain ⟨G, hg⟩ := thin hp hs hr hc
  have hxc : x ∈ C := by simp [C]
  have hyc : y ∈ C := by simp [C]
  have hzc : z ∈ C := by simp [C]
  exact ⟨enlarged F G C, enlarged_size hg hc htC, enlarged_seven hp hs hg hr,
    enlarged_meet hs hg hr hc, enlarged_trio hg hc hxc hyc ht,
    full hg hr hc hxc, full hg hr hc hyc, full hg hr hc hzc⟩

end FortyTwo

end

/-! ## 6. GridBase -/
section

namespace FortyTwo

/-- The off-side points carry three labelings. A pair of labels determines
a point, and the six extra lines are recorded by their cells and missing labels. -/
structure GridData where
  pts : Finset Q
  card : pts.card = 25
  row : Q → Fin 5
  col : Q → Fin 5
  sym : Q → Fin 5
  rc : Set.InjOn (fun x => (row x, col x)) ↑pts
  rs : Set.InjOn (fun x => (row x, sym x)) ↑pts
  cs : Set.InjOn (fun x => (col x, sym x)) ↑pts
  cells : Fin 6 → Finset Q
  mr : Fin 6 → Fin 5
  mc : Fin 6 → Fin 5
  ms : Fin 6 → Fin 5
  sub : ∀ i, cells i ⊆ pts
  size : ∀ i, (cells i).card = 4
  injR : ∀ i, Set.InjOn row ↑(cells i)
  injC : ∀ i, Set.InjOn col ↑(cells i)
  injS : ∀ i, Set.InjOn sym ↑(cells i)
  missR : ∀ i x, x ∈ cells i → row x ≠ mr i
  missC : ∀ i x, x ∈ cells i → col x ≠ mc i
  missS : ∀ i x, x ∈ cells i → sym x ≠ ms i
  meet : ∀ i j, i ≠ j → (cells i ∩ cells j).card +
    (if mr i = mr j then 1 else 0) + (if mc i = mc j then 1 else 0) +
    (if ms i = ms j then 1 else 0) = 1

end FortyTwo

end

/-! ## 7. Grid -/
section

/-!
# Three full pencils

Choose six lines outside the pencils. In each pencil label its five
non-side lines by `Fin 5`. A label applies both to points off the sides and
to markers on the opposite side. Thus we can compare the omitted labels
of any two chosen lines by counting their shared markers.
-/

open Finset
namespace FortyTwo
namespace Grid

/-- Counts both the three pencils and the three sides. -/
private theorem three_sets {α : Type} [DecidableEq α] {A B C : Finset α} {a b c : α}
    (ha : A.card = 7) (hb : B.card = 7) (hc : C.card = 7)
    (hab : A ∩ B = {c}) (hac : A ∩ C = {b}) (hbc : B ∩ C = {a}) (hne : b ≠ a) :
    (A ∪ B ∪ C).card = 18 := by
  rw [card_union (A ∪ B) C, card_union A B, union_inter_distrib_right,
    hab, hac, hbc, ha, hb, hc, singleton_union, card_pair hne, card_singleton]

variable {F : Fam Q} {x y z : Q} {A B C : Finset Q} {p q : Q}

private theorem through_two (h : Pure F x y z) (hA : A ∈ F) (hB : B ∈ F)
    (hpq : p ≠ q) (hpa : p ∈ A) (hqa : q ∈ A) (hpb : p ∈ B) (hqb : q ∈ B) :
    A = B := by
  by_contra hne
  exact hpq (card_le_one_iff.mp (h.meet A hA B hB hne).le
    (mem_inter.mpr ⟨hpa, hpb⟩) (mem_inter.mpr ⟨hqa, hqb⟩))

private theorem side_inter (h : Pure F x y z) (hA : A ∈ F) (hB : B ∈ F)
    (hne : A ≠ B) (hpa : p ∈ A) (hpb : p ∈ B) : A ∩ B = {p} := by
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hpa, hpb⟩))
    (by rw [h.meet A hA B hB hne, card_singleton])).symm

private theorem pencil_inter (h : Pure F x y z) (hpq : p ≠ q)
    (hA : A ∈ F) (hpa : p ∈ A) (hqa : q ∈ A) :
    pencil F p ∩ pencil F q = {A} := by
  ext D
  simp only [pencil, mem_inter, mem_filter, mem_singleton]
  exact ⟨fun hD => through_two h hD.1.1 hA hpq hD.1.2 hD.2.2 hpa hqa,
    by rintro rfl; exact ⟨⟨hA, hpa⟩, hA, hqa⟩⟩

/-- Pick six lines avoiding all three centers. -/
private theorem extra_lines (h : Pure F x y z) :
    ∃ E : Fin 6 → Finset Q, Function.Injective E ∧
      ∀ i, E i ∈ F ∧ x ∉ E i ∧ y ∉ E i ∧ z ∉ E i := by
  obtain ⟨A, hA, ya, za⟩ := h.trio.cyz
  obtain ⟨B, hB, xb, zb⟩ := h.trio.cxz
  obtain ⟨C, hC, xc, yc⟩ := h.trio.cxy
  have ba : B ≠ A := by
    rintro rfl
    exact h.trio.off B hB xb ya za
  let D := pencil F x ∪ pencil F y ∪ pencil F z
  have dc : D.card = 18 :=
    three_sets h.fullx h.fully h.fullz (pencil_inter h h.trio.xy hC xc yc)
      (pencil_inter h h.trio.xz hB xb zb) (pencil_inter h h.trio.yz hA ya za) ba
  have many : 6 ≤ (F \ D).card := by
    have := card_le_card_sdiff_add_card (s := F) (t := D)
    have := h.size
    omega
  obtain ⟨S, sub, sz⟩ := exists_subset_card_eq many
  let e : Fin 6 ≃ ↥S := (equivFinOfCardEq sz).symm
  refine ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij), ?_⟩
  intro i
  obtain ⟨hi, hd⟩ := mem_sdiff.mp (sub (e i).property)
  simp only [D, pencil, notMem_union, mem_filter, hi, true_and] at hd
  exact ⟨hi, hd.1.1, hd.1.2, hd.2⟩

/-- The seven lines through a full point exhaust every other point. -/
private theorem covered (h : Pure F x y z) (hp : (pencil F p).card = 7)
    (hq : q ≠ p) : Cov F p q := by
  let t := fun D : Finset Q => D.erase p
  have dis : (↑(pencil F p) : Set (Finset Q)).PairwiseDisjoint t := by
    intro D hD K hK hne
    obtain ⟨hd, pd⟩ := mem_filter.mp hD
    obtain ⟨hk, pk⟩ := mem_filter.mp hK
    apply disjoint_left.mpr
    intro r hr hs
    obtain ⟨rp, rd⟩ := mem_erase.mp hr
    exact hne (through_two h hd hk rp rd pd (mem_erase.mp hs).2 pk)
  have sz : ((pencil F p).biUnion t).card = 42 := by
    rw [card_biUnion dis]
    have six : ∀ D ∈ pencil F p, (t D).card = 6 := by
      intro D hD
      obtain ⟨hd, pd⟩ := mem_filter.mp hD
      rw [show t D = D.erase p from rfl, card_erase_of_mem pd, h.seven D hd]
    rw [sum_congr rfl six, sum_const, hp]
    decide
  have all : (pencil F p).biUnion t = univ.erase p := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨D, _, hD⟩ := mem_biUnion.mp hr
      exact mem_erase.mpr ⟨(mem_erase.mp hD).1, mem_univ r⟩
    · rw [sz, card_erase_of_mem (mem_univ p), card_univ, Fintype.card_option, Fintype.card_fin]
  have hq' : q ∈ (pencil F p).biUnion t := by
    rw [all]
    exact mem_erase.mpr ⟨hq, mem_univ q⟩
  obtain ⟨D, hd, hqD⟩ := mem_biUnion.mp hq'
  obtain ⟨hD, pd⟩ := mem_filter.mp hd
  exact ⟨D, hD, pd, (mem_erase.mp hqD).2⟩

/-- A label identifies the line joining the point to the center `p`.
Only points outside the two adjacent sides need labels. -/
private theorem label_pencil (h : Pure F x y z) (hp : (pencil F p).card = 7)
    (hB : B ∈ F) (hC : C ∈ F) (pb : p ∈ B) (pc : p ∈ C) (bc : B ≠ C) :
    ∃ f : Q → Fin 5, ∀ r s, r ∉ B → r ∉ C → s ∉ B → s ∉ C → f r = f s →
      ∃ D ∈ F, p ∈ D ∧ r ∈ D ∧ s ∈ D := by
  let S := ((pencil F p).erase B).erase C
  have sz : S.card = 5 := by
    have ms : B ∈ pencil F p := mem_filter.mpr ⟨hB, pb⟩
    have mt : C ∈ pencil F p := mem_filter.mpr ⟨hC, pc⟩
    rw [show S = ((pencil F p).erase B).erase C from rfl,
      card_erase_of_mem (mem_erase.mpr ⟨bc.symm, mt⟩), card_erase_of_mem ms, hp]
  let e := equivFinOfCardEq sz
  have line : ∀ r : Q, r ∉ B ∧ r ∉ C → ∃ D : ↥S, r ∈ D.val := by
    rintro r ⟨rb, rc⟩
    obtain ⟨D, hd, pd, rd⟩ := covered h hp (q := r) (by rintro rfl; exact rb pb)
    have db : D ≠ B := by rintro rfl; exact rb rd
    have dc : D ≠ C := by rintro rfl; exact rc rd
    have ds : D ∈ S := mem_erase.mpr ⟨dc, mem_erase.mpr ⟨db, mem_filter.mpr ⟨hd, pd⟩⟩⟩
    exact ⟨⟨D, ds⟩, rd⟩
  refine ⟨fun r => if hr : r ∉ B ∧ r ∉ C then e (line r hr).choose else 0, ?_⟩
  intro r s rb rc sb sc he
  dsimp only at he
  rw [dite_eq_left (And.intro rb rc), dite_eq_left (And.intro sb sc)] at he
  have heq := e.injective he
  let D := (line r ⟨rb, rc⟩).choose
  obtain ⟨hd, pd⟩ := mem_filter.mp (mem_erase.mp (mem_erase.mp D.property).2).2
  refine ⟨D.val, hd, pd, (line r ⟨rb, rc⟩).choose_spec, ?_⟩
  rw [show D = (line s ⟨sb, sc⟩).choose from heq]
  exact (line s ⟨sb, sc⟩).choose_spec

variable {X : Finset Q} {E : Fin 6 → Finset Q}

/-- Properties of one of the three coordinate functions, with `A` the
side opposite the center `p`. -/
private structure Axis (F : Fam Q) (p : Q) (X A : Finset Q) (E : Fin 6 → Finset Q)
    (f : Q → Fin 5) (m : Fin 6 → Fin 5) : Prop where
  join : ∀ r ∈ X, ∀ s ∈ X, f r = f s → ∃ D ∈ F, p ∈ D ∧ r ∈ D ∧ s ∈ D
  inj : ∀ i, Set.InjOn f ↑(E i ∩ X)
  miss : ∀ i r, r ∈ E i ∩ X → f r ≠ m i
  share : ∀ i j, (E i ∩ E j ∩ A).card = if m i = m j then 1 else 0

private theorem make_axis (h : Pure F x y z) (hp : (pencil F p).card = 7)
    (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F) (pa : p ∉ A) (pb : p ∈ B) (pc : p ∈ C)
    (bc : B ≠ C) (hx : ∀ r ∈ X, r ∉ A ∧ r ∉ B ∧ r ∉ C)
    (he : ∀ i, E i ∈ F) (pe : ∀ i, p ∉ E i)
    (ha : ∀ i, (E i ∩ A).card = 1)
    (hab : ∀ i, Disjoint (E i ∩ A) (E i ∩ B))
    (hac : ∀ i, Disjoint (E i ∩ A) (E i ∩ C)) :
    ∃ f m, Axis F p X A E f m := by
  obtain ⟨f, hf⟩ := label_pencil h hp hB hC pb pc bc
  -- Equal labels on a line avoiding the center can only name the same point.
  have onLine : ∀ D ∈ F, p ∉ D → ∀ r ∈ D, ∀ s ∈ D, r ∉ B → r ∉ C →
      s ∉ B → s ∉ C → f r = f s → r = s := by
    intro D hd pd r rd s sd rb rc sb sc eq
    obtain ⟨K, hk, pk, rk, sk⟩ := hf r s rb rc sb sc eq
    by_contra rs
    exact pd ((through_two h hk hd rs rk sk rd sd) ▸ pk)
  -- Each extra line meets the opposite side at its marker `u i`.
  let u := fun i => (card_eq_one.mp (ha i)).choose
  have eu : ∀ i, E i ∩ A = {u i} := fun i => (card_eq_one.mp (ha i)).choose_spec
  have hu : ∀ i, u i ∈ E i ∧ u i ∈ A ∧ u i ∉ B ∧ u i ∉ C := by
    intro i
    have ui : u i ∈ E i ∩ A := by rw [eu]; exact mem_singleton_self _
    obtain ⟨ue, ua⟩ := mem_inter.mp ui
    exact ⟨ue, ua, fun ub => disjoint_left.mp (hab i) ui (mem_inter.mpr ⟨ue, ub⟩),
      fun uc => disjoint_left.mp (hac i) ui (mem_inter.mpr ⟨ue, uc⟩)⟩
  refine ⟨f, fun i => f (u i), ?_, ?_, ?_, ?_⟩
  · intro r hr s hs
    exact hf r s (hx r hr).2.1 (hx r hr).2.2 (hx s hs).2.1 (hx s hs).2.2
  · intro i r hr s hs
    obtain ⟨re, rx⟩ := mem_inter.mp hr
    obtain ⟨se, sx⟩ := mem_inter.mp hs
    exact onLine _ (he i) (pe i) r re s se (hx r rx).2.1 (hx r rx).2.2
      (hx s sx).2.1 (hx s sx).2.2
  · intro i r hr eq
    obtain ⟨re, rx⟩ := mem_inter.mp hr
    obtain ⟨ra, rb, rc⟩ := hx r rx
    obtain ⟨ue, ua, ub, uc⟩ := hu i
    have ru := onLine _ (he i) (pe i) r re (u i) ue rb rc ub uc eq
    exact ra (ru.symm ▸ ua)
  · intro i j
    obtain ⟨_, ia, ib, ic⟩ := hu i
    obtain ⟨_, ja, jb, jc⟩ := hu j
    have eq : f (u i) = f (u j) ↔ u i = u j :=
      ⟨onLine A hA pa (u i) ia (u j) ja ib ic jb jc, congrArg f⟩
    have inter : E i ∩ E j ∩ A = (E i ∩ A) ∩ (E j ∩ A) := by
      rw [inter_inter_inter_comm, inter_self]
    rw [inter, eu, eu]
    by_cases hij : u i = u j <;> simp [eq, hij]

/-- A pair of labels determines an off-side point. Two different points
with the same labels would lie on the side through both centers. -/
private theorem unique_cell {f g : Q → Fin 5} {m n : Fin 6 → Fin 5}
    (h : Pure F x y z) (hf : Axis F p X A E f m) (hg : Axis F q X B E g n)
    (pq : p ≠ q) (hC : C ∈ F) (pc : p ∈ C) (qc : q ∈ C) (hc : ∀ r ∈ X, r ∉ C) :
    Set.InjOn (fun r => (f r, g r)) ↑X := by
  intro r hr s hs heq
  obtain ⟨D, hd, pd, rd, sd⟩ := hf.join r hr s hs (congrArg Prod.fst heq)
  obtain ⟨K, hk, qk, rk, sk⟩ := hg.join r hr s hs (congrArg Prod.snd heq)
  by_contra rs
  have dk := through_two h hd hk rs rd sd rk sk
  have dc := through_two h hd hC pq pd (dk.symm ▸ qk) pc qc
  exact hc r hr (dc ▸ rd)

private theorem apart {D : Finset Q} (h : A ∩ B = {p}) (hp : p ∉ D) :
    Disjoint (D ∩ A) (D ∩ B) := by
  apply disjoint_left.mpr
  intro r hr hs
  have hrp : r ∈ A ∩ B := mem_inter.mpr ⟨(mem_inter.mp hr).2, (mem_inter.mp hs).2⟩
  rw [h, mem_singleton] at hrp
  exact hp (hrp ▸ (mem_inter.mp hr).1)

/-- For any set `D` avoiding the centers, the three sides and their
complement split `D` into four disjoint parts. -/
private theorem partition_count {D : Finset Q}
    (hab : Disjoint (D ∩ A) (D ∩ B)) (hac : Disjoint (D ∩ A) (D ∩ C))
    (hbc : Disjoint (D ∩ B) (D ∩ C)) :
    (D ∩ (A ∪ B ∪ C)ᶜ).card + (D ∩ A).card + (D ∩ B).card + (D ∩ C).card = D.card := by
  have sum := card_sdiff_add_card_inter D (A ∪ B ∪ C)
  rw [sdiff_eq_inter_compl, inter_union_distrib_left, inter_union_distrib_left,
    card_union_of_disjoint (disjoint_union_left.mpr ⟨hac, hbc⟩), card_union_of_disjoint hab] at sum
  omega

end Grid
open Grid

/-- The three full pencils determine an order-five grid. Any six extra
lines yield six four-cell partial transversals, with shared markers counted
by equality of the missing row, column and symbol. -/
theorem grid_exists {F : Fam Q} {x y z : Q} (h : Pure F x y z) : Nonempty GridData := by
  obtain ⟨A, hA, ya, za⟩ := h.trio.cyz
  obtain ⟨B, hB, xb, zb⟩ := h.trio.cxz
  obtain ⟨C, hC, xc, yc⟩ := h.trio.cxy
  have xa : x ∉ A := fun ha => h.trio.off A hA ha ya za
  have yb : y ∉ B := fun hb => h.trio.off B hB xb hb zb
  have zc : z ∉ C := h.trio.off C hC xc yc
  have ab : A ≠ B := fun e => xa (e.symm ▸ xb)
  have ac : A ≠ C := fun e => xa (e.symm ▸ xc)
  have bc : B ≠ C := fun e => yb (e.symm ▸ yc)
  have iab := side_inter h hA hB ab za zb
  have iac := side_inter h hA hC ac ya yc
  have ibc := side_inter h hB hC bc xb xc
  let X := (A ∪ B ∪ C)ᶜ
  have hx : X.card = 25 := by
    have sz := three_sets (h.seven A hA) (h.seven B hB) (h.seven C hC)
      iab iac ibc h.trio.xy.symm
    rw [show X = (A ∪ B ∪ C)ᶜ from rfl, card_compl, sz, Fintype.card_option, Fintype.card_fin]
  have off : ∀ r ∈ X, r ∉ A ∧ r ∉ B ∧ r ∉ C := by
    simp [X]
  obtain ⟨E, inj, he⟩ := extra_lines h
  have mem : ∀ i, E i ∈ F := fun i => (he i).1
  have xe := fun i => (he i).2.1
  have ye := fun i => (he i).2.2.1
  have ze := fun i => (he i).2.2.2
  have ea := fun i => h.meet _ (mem i) A hA (fun eq => ye i (eq.symm ▸ ya))
  have eb := fun i => h.meet _ (mem i) B hB (fun eq => xe i (eq.symm ▸ xb))
  have ec := fun i => h.meet _ (mem i) C hC (fun eq => xe i (eq.symm ▸ xc))
  have dab := fun i => apart iab (ze i)
  have dac := fun i => apart iac (ye i)
  have dbc := fun i => apart ibc (xe i)
  obtain ⟨r, mr, hr⟩ := make_axis h h.fullx hA hB hC xa xb xc bc off mem xe ea dab dac
  obtain ⟨c, mc, hc⟩ := make_axis h h.fully hB hA hC yb ya yc ac
    (X := X) (fun p hp => ⟨(off p hp).2.1, (off p hp).1, (off p hp).2.2⟩)
    mem ye eb (fun i => (dab i).symm) dbc
  obtain ⟨s, ms, hs⟩ := make_axis h h.fullz hC hA hB zc za zb ab
    (X := X) (fun p hp => ⟨(off p hp).2.2, (off p hp).1, (off p hp).2.1⟩)
    mem ze ec (fun i => (dac i).symm) (fun i => (dbc i).symm)
  refine ⟨⟨X, hx, r, c, s,
    unique_cell h hr hc h.trio.xy hC xc yc (fun p hp => (off p hp).2.2),
    unique_cell h hr hs h.trio.xz hB xb zb (fun p hp => (off p hp).2.1),
    unique_cell h hc hs h.trio.yz hA ya za (fun p hp => (off p hp).1),
    fun i => E i ∩ X, mr, mc, ms, fun _ => inter_subset_right, ?_,
    hr.inj, hc.inj, hs.inj, hr.miss, hc.miss, hs.miss, ?_⟩⟩
  · intro i
    have sz := partition_count (dab i) (dac i) (dbc i)
    rw [ea i, eb i, ec i, h.seven _ (mem i)] at sz
    change (E i ∩ X).card + 1 + 1 + 1 = 7 at sz
    omega
  · intro i j hij
    have nx : x ∉ E i ∩ E j := fun u => xe i (mem_inter.mp u).1
    have ny : y ∉ E i ∩ E j := fun u => ye i (mem_inter.mp u).1
    have nz : z ∉ E i ∩ E j := fun u => ze i (mem_inter.mp u).1
    have sz := partition_count (apart iab nz) (apart iac ny) (apart ibc nx)
    rw [hr.share i j, hc.share i j, hs.share i j,
      h.meet _ (mem i) _ (mem j) (fun eq => hij (inj eq))] at sz
    rw [inter_inter_inter_comm, inter_self]
    exact sz

end FortyTwo

end

/-! ## 8. TriangleBase -/
section

/-!
# Finite computation for three noncollinear full pencils

The calculation generates all reduced Latin squares of order 5. For each,
it enumerates partial transversals of length four. Add one formal point
for each of the missing row, column and symbol. Two such seven-point
sets can coexist precisely when they intersect in one point.

The enumeration below supplies the finite calculation. The other sections
prove that it covers every geometric configuration used by the upper bound.
-/

namespace Packing42.Triangle

abbrev Row := List Nat
abbrev Square := List Row

def digits : Row := [0,1,2,3,4]

/-- Choose the next entry among unused digits. -/
def arrangements : Nat → Row → List Row
  | 0, _ => [[]]
  | n + 1, left =>
    left.flatMap fun x => (arrangements n (left.erase x)).map (x :: ·)

def perms : List Row := arrangements 5 digits

/-- Bit j in row group i records column i carrying symbol j. -/
def rowBits (r : Row) : Nat :=
  (r.zipIdx).foldl (fun m e => m ||| (1 <<< (5 * e.snd + e.fst))) 0

def rowOptions (i : Nat) : List (Row × Nat) :=
  (arrangements 4 (digits.erase i)).map fun tail =>
    let r := i :: tail
    (r, rowBits r)

/-- The first row and first column are both 0,1,2,3,4. -/
def squares : List Square :=
  let a := rowBits digits
  (rowOptions 1).flatMap fun (r, b) =>
    if (a &&& b) != 0 then [] else
    (rowOptions 2).flatMap fun (s,c) =>
      if ((a ||| b) &&& c) != 0 then [] else
      (rowOptions 3).flatMap fun (t,d) =>
        if ((a ||| b ||| c) &&& d) != 0 then [] else
        (rowOptions 4).filterMap fun (u,e) =>
          if ((a ||| b ||| c ||| d) &&& e) != 0 then none else some [digits,r,s,t,u]

/-- Bits 0–24 name cells in row-major order. The remaining groups
of five bits name a missing row, column and symbol, respectively. -/
def extra (L : Square) (missing : Nat) (p : Row) : Option Nat :=
  let cells := digits.erase missing
  let col := fun i => p.getD i 5
  let symbols := cells.map fun i => (L.getD i []).getD (col i) 5
  match digits.filter (fun s => !(symbols.contains s)) with
  | [s] =>
    let grid := cells.foldl (fun m i => m ||| (1 <<< (5*i + col i))) 0
    some (grid ||| (1 <<< (25 + missing)) ||| (1 <<< (30 + col missing)) ||| (1 <<< (35 + s)))
  | _ => none

def extras (L : Square) : List Nat :=
  digits.flatMap fun i => perms.filterMap (extra L i)

/-- A positive integer is a power of two iff clearing its lowest
set bit leaves zero. -/
def compatible (x y : Nat) : Bool :=
  let z := x &&& y
  z != 0 && (z &&& (z - 1)) == 0

/-- Try each element as first choice, passing along the tail. -/
def someFirst (ok : Nat → List Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: xs => ok x xs || someFirst ok xs

/-- Look for k pairwise compatible candidates. Sorting choices by
their original list positions avoids trying different orderings. -/
def clique : Nat → List Nat → Bool
  | 0, _ => true
  | k+1, lines =>
    someFirst (fun x rest =>
      rest.length >= k && clique k (rest.filter (compatible x))) lines

/-- We require a five-clique and exclude any six-clique. -/
def stats (L : Square) : Nat × Bool × Bool :=
  let C := extras L
  (C.length, clique 5 C, clique 6 C)

/- The explicit intermediate squares keep kernel reduction bounded.
They are verified against the independent generator above. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

def L0 : Square := [[0,1,2,3,4],[1,0,3,4,2],[2,3,4,0,1],[3,4,1,2,0],[4,2,0,1,3]]
def L1 : Square := [[0,1,2,3,4],[1,0,3,4,2],[2,3,4,1,0],[3,4,0,2,1],[4,2,1,0,3]]
def L2 : Square := [[0,1,2,3,4],[1,0,3,4,2],[2,4,0,1,3],[3,2,4,0,1],[4,3,1,2,0]]
def L3 : Square := [[0,1,2,3,4],[1,0,3,4,2],[2,4,1,0,3],[3,2,4,1,0],[4,3,0,2,1]]
def L4 : Square := [[0,1,2,3,4],[1,0,4,2,3],[2,3,0,4,1],[3,4,1,0,2],[4,2,3,1,0]]
def L5 : Square := [[0,1,2,3,4],[1,0,4,2,3],[2,3,1,4,0],[3,4,0,1,2],[4,2,3,0,1]]
def L6 : Square := [[0,1,2,3,4],[1,0,4,2,3],[2,4,3,0,1],[3,2,1,4,0],[4,3,0,1,2]]
def L7 : Square := [[0,1,2,3,4],[1,0,4,2,3],[2,4,3,1,0],[3,2,0,4,1],[4,3,1,0,2]]
def L8 : Square := [[0,1,2,3,4],[1,2,0,4,3],[2,3,4,0,1],[3,4,1,2,0],[4,0,3,1,2]]
def L9 : Square := [[0,1,2,3,4],[1,2,0,4,3],[2,3,4,1,0],[3,4,1,0,2],[4,0,3,2,1]]
def L10 : Square := [[0,1,2,3,4],[1,2,0,4,3],[2,4,3,0,1],[3,0,4,1,2],[4,3,1,2,0]]
def L11 : Square := [[0,1,2,3,4],[1,2,0,4,3],[2,4,3,1,0],[3,0,4,2,1],[4,3,1,0,2]]
def L12 : Square := [[0,1,2,3,4],[1,2,3,4,0],[2,0,4,1,3],[3,4,0,2,1],[4,3,1,0,2]]
def L13 : Square := [[0,1,2,3,4],[1,2,3,4,0],[2,0,4,1,3],[3,4,1,0,2],[4,3,0,2,1]]
def L14 : Square := [[0,1,2,3,4],[1,2,3,4,0],[2,3,4,0,1],[3,4,0,1,2],[4,0,1,2,3]]
def L15 : Square := [[0,1,2,3,4],[1,2,3,4,0],[2,4,0,1,3],[3,0,4,2,1],[4,3,1,0,2]]
def L16 : Square := [[0,1,2,3,4],[1,2,3,4,0],[2,4,1,0,3],[3,0,4,1,2],[4,3,0,2,1]]
def L17 : Square := [[0,1,2,3,4],[1,2,3,4,0],[2,4,1,0,3],[3,0,4,2,1],[4,3,0,1,2]]
def L18 : Square := [[0,1,2,3,4],[1,2,4,0,3],[2,0,3,4,1],[3,4,0,1,2],[4,3,1,2,0]]
def L19 : Square := [[0,1,2,3,4],[1,2,4,0,3],[2,0,3,4,1],[3,4,1,2,0],[4,3,0,1,2]]
def L20 : Square := [[0,1,2,3,4],[1,2,4,0,3],[2,3,0,4,1],[3,4,1,2,0],[4,0,3,1,2]]
def L21 : Square := [[0,1,2,3,4],[1,2,4,0,3],[2,3,1,4,0],[3,4,0,1,2],[4,0,3,2,1]]
def L22 : Square := [[0,1,2,3,4],[1,2,4,0,3],[2,3,1,4,0],[3,4,0,2,1],[4,0,3,1,2]]
def L23 : Square := [[0,1,2,3,4],[1,2,4,0,3],[2,4,3,1,0],[3,0,1,4,2],[4,3,0,2,1]]
def L24 : Square := [[0,1,2,3,4],[1,3,0,4,2],[2,0,4,1,3],[3,4,1,2,0],[4,2,3,0,1]]
def L25 : Square := [[0,1,2,3,4],[1,3,0,4,2],[2,4,1,0,3],[3,0,4,2,1],[4,2,3,1,0]]
def L26 : Square := [[0,1,2,3,4],[1,3,0,4,2],[2,4,1,0,3],[3,2,4,1,0],[4,0,3,2,1]]
def L27 : Square := [[0,1,2,3,4],[1,3,0,4,2],[2,4,3,0,1],[3,2,4,1,0],[4,0,1,2,3]]
def L28 : Square := [[0,1,2,3,4],[1,3,0,4,2],[2,4,3,1,0],[3,0,4,2,1],[4,2,1,0,3]]
def L29 : Square := [[0,1,2,3,4],[1,3,0,4,2],[2,4,3,1,0],[3,2,4,0,1],[4,0,1,2,3]]
def L30 : Square := [[0,1,2,3,4],[1,3,4,0,2],[2,0,1,4,3],[3,4,0,2,1],[4,2,3,1,0]]
def L31 : Square := [[0,1,2,3,4],[1,3,4,0,2],[2,0,3,4,1],[3,4,1,2,0],[4,2,0,1,3]]
def L32 : Square := [[0,1,2,3,4],[1,3,4,0,2],[2,4,0,1,3],[3,2,1,4,0],[4,0,3,2,1]]
def L33 : Square := [[0,1,2,3,4],[1,3,4,0,2],[2,4,3,1,0],[3,2,0,4,1],[4,0,1,2,3]]
def L34 : Square := [[0,1,2,3,4],[1,3,4,2,0],[2,0,1,4,3],[3,4,0,1,2],[4,2,3,0,1]]
def L35 : Square := [[0,1,2,3,4],[1,3,4,2,0],[2,0,3,4,1],[3,4,0,1,2],[4,2,1,0,3]]
def L36 : Square := [[0,1,2,3,4],[1,3,4,2,0],[2,0,3,4,1],[3,4,1,0,2],[4,2,0,1,3]]
def L37 : Square := [[0,1,2,3,4],[1,3,4,2,0],[2,4,0,1,3],[3,0,1,4,2],[4,2,3,0,1]]
def L38 : Square := [[0,1,2,3,4],[1,3,4,2,0],[2,4,1,0,3],[3,2,0,4,1],[4,0,3,1,2]]
def L39 : Square := [[0,1,2,3,4],[1,3,4,2,0],[2,4,3,0,1],[3,0,1,4,2],[4,2,0,1,3]]
def L40 : Square := [[0,1,2,3,4],[1,4,0,2,3],[2,0,3,4,1],[3,2,4,1,0],[4,3,1,0,2]]
def L41 : Square := [[0,1,2,3,4],[1,4,0,2,3],[2,3,1,4,0],[3,0,4,1,2],[4,2,3,0,1]]
def L42 : Square := [[0,1,2,3,4],[1,4,0,2,3],[2,3,1,4,0],[3,2,4,0,1],[4,0,3,1,2]]
def L43 : Square := [[0,1,2,3,4],[1,4,0,2,3],[2,3,4,0,1],[3,0,1,4,2],[4,2,3,1,0]]
def L44 : Square := [[0,1,2,3,4],[1,4,0,2,3],[2,3,4,0,1],[3,2,1,4,0],[4,0,3,1,2]]
def L45 : Square := [[0,1,2,3,4],[1,4,0,2,3],[2,3,4,1,0],[3,0,1,4,2],[4,2,3,0,1]]
def L46 : Square := [[0,1,2,3,4],[1,4,3,0,2],[2,0,1,4,3],[3,2,4,1,0],[4,3,0,2,1]]
def L47 : Square := [[0,1,2,3,4],[1,4,3,0,2],[2,0,4,1,3],[3,2,0,4,1],[4,3,1,2,0]]
def L48 : Square := [[0,1,2,3,4],[1,4,3,0,2],[2,0,4,1,3],[3,2,1,4,0],[4,3,0,2,1]]
def L49 : Square := [[0,1,2,3,4],[1,4,3,0,2],[2,3,0,4,1],[3,2,4,1,0],[4,0,1,2,3]]
def L50 : Square := [[0,1,2,3,4],[1,4,3,0,2],[2,3,1,4,0],[3,0,4,2,1],[4,2,0,1,3]]
def L51 : Square := [[0,1,2,3,4],[1,4,3,0,2],[2,3,4,1,0],[3,2,0,4,1],[4,0,1,2,3]]
def L52 : Square := [[0,1,2,3,4],[1,4,3,2,0],[2,0,1,4,3],[3,2,4,0,1],[4,3,0,1,2]]
def L53 : Square := [[0,1,2,3,4],[1,4,3,2,0],[2,0,4,1,3],[3,2,0,4,1],[4,3,1,0,2]]
def L54 : Square := [[0,1,2,3,4],[1,4,3,2,0],[2,3,0,4,1],[3,0,4,1,2],[4,2,1,0,3]]
def L55 : Square := [[0,1,2,3,4],[1,4,3,2,0],[2,3,4,0,1],[3,0,1,4,2],[4,2,0,1,3]]

theorem generated : squares = [L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16, L17, L18, L19, L20, L21, L22, L23, L24, L25, L26, L27, L28, L29, L30, L31, L32, L33, L34, L35, L36, L37, L38, L39, L40, L41, L42, L43, L44, L45, L46, L47, L48, L49, L50, L51, L52, L53, L54, L55] := by decide +kernel


end Packing42.Triangle

end

/-! ## 9. Encoding -/
section

namespace Packing42.Triangle

/-- The order used in the finite search is the natural order on `Fin 5`. -/
def encRow (f : Fin 5 → Fin 5) : Row := List.ofFn fun i => (f i).val

def encSquare (L : Fin 5 → Fin 5 → Fin 5) : Square :=
  List.ofFn fun i => encRow (L i)

@[simp] theorem getD_encRow (f : Fin 5 → Fin 5) (i : Fin 5) (d : ℕ) :
    (encRow f).getD i.val d = (f i).val := by
  rw [encRow, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

@[simp] theorem getD_encSquare (L : Fin 5 → Fin 5 → Fin 5) (i : Fin 5) (d : Row) :
    (encSquare L).getD i.val d = encRow (L i) := by
  rw [encSquare, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

@[simp] theorem mem_digits (i : ℕ) : i ∈ digits ↔ i < 5 := by
  simp [digits]
  omega

theorem testBit_foldl_iff {α : Type} (xs : List α) (f : α → ℕ) (m k : ℕ) :
    (xs.foldl (fun s i => s ||| (1 <<< f i)) m).testBit k = true ↔
      m.testBit k = true ∨ ∃ x ∈ xs, f x = k := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, or_assoc]

end Packing42.Triangle

end

/-! ## 10. Square -/
section

/-!
# Completeness of the reduced Latin square enumeration

The search chooses a permutation for each row and compares bit masks to rule
out repeated symbols in a column. We show that any given reduced Latin square
can follow these choices without failing any mask test.
-/

namespace Packing42.Triangle

private theorem mem_arrangements {r left : Row} (h : r.Nodup) (hs : r ⊆ left) :
    r ∈ arrangements r.length left := by
  induction r generalizing left with
  | nil => simp [arrangements]
  | cons x r ih =>
    obtain ⟨hx, hr⟩ := List.nodup_cons.mp h
    rw [List.length_cons, arrangements, List.mem_flatMap]
    refine ⟨x, hs List.mem_cons_self, List.mem_map.mpr ⟨r, ih hr ?_, rfl⟩⟩
    intro y hy
    have hyx : y ≠ x := by rintro rfl; exact hx hy
    exact (List.mem_erase_of_ne hyx).mpr (hs (List.mem_cons_of_mem _ hy))

theorem encRow_mem (f : Fin 5 → Fin 5) (hf : Function.Injective f) :
    encRow f ∈ perms := by
  have hn : (encRow f).Nodup := List.nodup_ofFn.mpr (Fin.val_injective.comp hf)
  have hs : encRow f ⊆ digits := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (mem_digits _).mpr (f i).isLt
  have hlen : (encRow f).length = 5 := List.length_ofFn
  have hm := mem_arrangements hn hs
  rw [hlen] at hm
  exact hm

private theorem mem_rowOptions {i : ℕ} {r : Row} (hr : i :: r ∈ perms) :
    (i :: r, rowBits (i :: r)) ∈ rowOptions i := by
  rw [perms, arrangements, List.mem_flatMap] at hr
  obtain ⟨x, _, hx⟩ := hr
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hx
  obtain ⟨rfl, rfl⟩ := List.cons.inj he
  exact List.mem_map.mpr ⟨_, ht, rfl⟩

private theorem encRow_option (f : Fin 5 → Fin 5) (hf : Function.Injective f) :
    (encRow f, rowBits (encRow f)) ∈ rowOptions (f 0).val := by
  have h := encRow_mem f hf
  rw [encRow, List.ofFn_succ] at h ⊢
  exact mem_rowOptions h

/-- A set bit determines a column and the symbol in that column. -/
private theorem rowBit {f : Fin 5 → Fin 5} {k : ℕ}
    (h : (rowBits (encRow f)).testBit k = true) :
    ∃ i : Fin 5, 5 * i.val + (f i).val = k := by
  rw [rowBits, testBit_foldl_iff] at h
  rcases h with h | ⟨⟨x, i⟩, hi, hk⟩
  · simp at h
  rw [List.mem_zipIdx_iff_getElem?, encRow, List.getElem?_ofFn] at hi
  dsimp only at hi hk
  split at hi
  · rename_i hi'
    obtain rfl := Option.some.inj hi
    exact ⟨⟨i, hi'⟩, hk⟩
  · contradiction

private theorem rowBits_disjoint {f g : Fin 5 → Fin 5} (h : ∀ i, f i ≠ g i) :
    rowBits (encRow f) &&& rowBits (encRow g) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.zero_testBit, Bool.eq_false_iff]
  intro hk
  obtain ⟨hf, hg⟩ := Bool.and_eq_true_iff.mp hk
  obtain ⟨i, hi⟩ := rowBit hf
  obtain ⟨j, hj⟩ := rowBit hg
  have hij : i = j := by omega
  subst j
  exact h i (Fin.ext (by omega))

theorem encSquare_mem (L : Fin 5 → Fin 5 → Fin 5)
    (hr : ∀ i, Function.Injective (L i))
    (hc : ∀ j, Function.Injective (fun i => L i j))
    (h0 : ∀ i, L 0 i = i) (h1 : ∀ i, L i 0 = i) :
    encSquare L ∈ squares := by
  have hfirst : encRow (L 0) = digits := by
    rw [show L 0 = id from funext h0]
    rfl
  have hrow (i : Fin 5) :
      (encRow (L i), rowBits (encRow (L i))) ∈ rowOptions i.val := by
    have h := encRow_option (L i) (hr i)
    rw [h1] at h
    exact h
  have hbits (i j : Fin 5) (hij : i ≠ j) :
      rowBits (encRow (L i)) &&& rowBits (encRow (L j)) = 0 :=
    rowBits_disjoint fun k => (hc k).ne hij
  unfold squares
  dsimp only
  rw [← hfirst]
  refine List.mem_flatMap.mpr ⟨_, hrow 1, ?_⟩
  simp (disch := decide) only [hbits, bne_self_eq_false, Bool.false_eq_true, ite_false]
  refine List.mem_flatMap.mpr ⟨_, hrow 2, ?_⟩
  simp (disch := decide) only [Nat.and_or_distrib_right, hbits, Nat.zero_or,
    bne_self_eq_false, Bool.false_eq_true, ite_false]
  refine List.mem_flatMap.mpr ⟨_, hrow 3, ?_⟩
  simp (disch := decide) only [hbits, Nat.zero_or,
    bne_self_eq_false, Bool.false_eq_true, ite_false]
  refine List.mem_filterMap.mpr ⟨_, hrow 4, ?_⟩
  simp (disch := decide) only [hbits, Nat.zero_or,
    bne_self_eq_false, Bool.false_eq_true, ite_false]
  rfl

end Packing42.Triangle

end

/-! ## 11. Positions -/
section

namespace Packing42.Triangle

/-- Positions of the three markers and the four chosen cells. -/
def positions (m : Fin 5) (p : Fin 5 → Fin 5) (s : Fin 5) : Finset ℕ :=
  {25 + m.val, 30 + (p m).val, 35 + s.val} ∪
    (((Finset.univ : Finset (Fin 5)).erase m).image fun i => 5 * i.val + (p i).val)

end Packing42.Triangle

end

/-! ## 12. Bits -/
section

/-!
# Completeness of the extra-line search

We relate the labels of an extra line to the masks used by the finite
computation, then show that a family of compatible masks forces the
recursive search to succeed.
-/

namespace Packing42.Triangle

private theorem cells_iff (m : Fin 5) (P : ℕ → Prop) :
    (∃ i ∈ digits.erase m.val, P i) ↔ ∃ i : Fin 5, i ≠ m ∧ P i.val := by
  have hd : digits.Nodup := by decide
  simp only [hd.mem_erase_iff, mem_digits]
  constructor
  · rintro ⟨i, ⟨hne, hi⟩, h⟩
    exact ⟨⟨i, hi⟩, fun e => hne (congrArg Fin.val e), h⟩
  · rintro ⟨i, hne, h⟩
    exact ⟨i.val, ⟨mt Fin.ext hne, i.isLt⟩, h⟩

/-- The test for omitted symbols returns exactly the singleton [s]. -/
private theorem skipped (L : Fin 5 → Fin 5 → Fin 5)
    (m : Fin 5) (p : Fin 5 → Fin 5) (s : Fin 5)
    (hs : ∀ t, (∃ i, i ≠ m ∧ L i (p i) = t) ↔ t ≠ s) :
    digits.filter (fun t => !(((digits.erase m.val).map fun i =>
      ((encSquare L).getD i []).getD ((encRow p).getD i 5) 5).contains t)) = [s.val] := by
  have hd : digits.Nodup := by decide
  apply List.perm_singleton.mp
  apply (List.perm_ext_iff_of_nodup (hd.filter _) (by simp)).mpr
  intro t
  rw [List.mem_filter, mem_digits, List.mem_singleton]
  by_cases ht : t < 5
  · let u : Fin 5 := ⟨t, ht⟩
    change (u.val < 5 ∧ _ = true) ↔ u.val = s.val
    rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem,
      List.mem_map, cells_iff]
    simp only [u.isLt, true_and, getD_encSquare, getD_encRow]
    change (¬∃ i, i ≠ m ∧ (L i (p i)).val = u.val) ↔ u.val = s.val
    simp only [← Fin.ext_iff, hs, ne_eq, not_not]
  · have h : t ≠ s.val := by omega
    simp [ht, h]

/-- Every permutation selecting four cells with exactly one missing symbol
produces a mask having precisely the prescribed seven positions. -/
theorem extra_complete (L : Fin 5 → Fin 5 → Fin 5)
    (m : Fin 5) (p : Fin 5 → Fin 5) (s : Fin 5)
    (hp : Function.Injective p)
    (hs : ∀ t, (∃ i, i ≠ m ∧ L i (p i) = t) ↔ t ≠ s) :
    ∃ x ∈ extras (encSquare L), ∀ k, x.testBit k = true ↔ k ∈ positions m p s := by
  let col := fun i => (encRow p).getD i 5
  let grid := (digits.erase m.val).foldl (fun a i => a ||| (1 <<< (5 * i + col i))) 0
  refine ⟨grid ||| (1 <<< (25 + m.val)) ||| (1 <<< (30 + col m.val)) |||
      (1 <<< (35 + s.val)), ?_, ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨m.val, (mem_digits _).mpr m.isLt, List.mem_filterMap.mpr ⟨encRow p, encRow_mem p hp, ?_⟩⟩
    unfold extra
    dsimp only
    rw [skipped L m p s hs]
  · intro k
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_iff]
    rw [testBit_foldl_iff _ (fun i => 5 * i + col i) 0 k, cells_iff]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, col, getD_encRow,
      positions, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    simp only [or_assoc, or_comm, or_left_comm, eq_comm]

/-- One shared label means the bitwise intersection is exactly a power of two. -/
theorem compatible_of_inter {x y : ℕ} {A B : Finset ℕ}
    (hx : ∀ k, x.testBit k = true ↔ k ∈ A)
    (hy : ∀ k, y.testBit k = true ↔ k ∈ B)
    (h : (A ∩ B).card = 1) : compatible x y = true := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  have hz : x &&& y = 2 ^ i := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Bool.eq_iff_iff, Nat.testBit_and, Bool.and_eq_true, hx, hy,
      ← Finset.mem_inter, hi, Finset.mem_singleton, Nat.testBit_two_pow,
      decide_eq_true_iff, eq_comm]
  simp [compatible, hz]

/-- The search cannot skip a clique. Take the first list element belonging
to the proposed family. The other members all occur later and survive
the compatibility filter, even if the initial list has duplicates. -/
theorem clique_complete {k : ℕ} {l : List ℕ} {S : Finset ℕ}
    (hcard : S.card = k) (hmem : ∀ x ∈ S, x ∈ l)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatible x y = true) :
    clique k l = true := by
  induction k generalizing S l with
  | zero => rfl
  | succ k ih =>
    rw [clique]
    induction l with
    | nil =>
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      exact False.elim (List.not_mem_nil (hmem x hx))
    | cons x xs tail =>
      rw [someFirst, Bool.or_eq_true]
      by_cases hx : x ∈ S
      · left
        have hc : (S.erase x).card = k := by
          rw [Finset.card_erase_of_mem hx, hcard]
          rfl
        have hm : ∀ y ∈ S.erase x, y ∈ xs := by
          intro y hy
          obtain ⟨hne, hyS⟩ := Finset.mem_erase.mp hy
          exact (List.mem_cons.mp (hmem y hyS)).resolve_left hne
        rw [Bool.and_eq_true, decide_eq_true_iff]
        constructor
        · rw [← hc]
          exact (Finset.card_le_card (t := xs.toFinset) (fun y hy =>
            List.mem_toFinset.mpr (hm y hy))).trans xs.toFinset_card_le
        · apply ih hc
          · intro y hy
            obtain ⟨hne, hyS⟩ := Finset.mem_erase.mp hy
            exact List.mem_filter.mpr ⟨hm y hy, hpair x hx y hyS hne.symm⟩
          · exact fun y hy z hz => hpair y (Finset.erase_subset x S hy) z (Finset.erase_subset x S hz)
      · right
        apply tail
        intro y hy
        exact (List.mem_cons.mp (hmem y hy)).resolve_left (fun e => hx (e ▸ hy))

end Packing42.Triangle

end

/-! ## 13. Isotopy -/
section

/-!
# A cover of the reduced Latin squares by two representatives

Each line of the table specifies a source square, a target square and three
permutations in one-line notation. The kernel checks that the source column
is exactly the enumeration, that each map is injective, that the target is
one of the stated representatives, and that all 25 cells correspond.
-/

namespace Packing42.Triangle

private structure Relabeling where
  source : Square
  target : Square
  rows : Row
  cols : Row
  syms : Row

private def table : List Relabeling :=
  [ ⟨L0, L0, [0,1,2,3,4], [0,1,2,3,4], [0,1,2,3,4]⟩,
    ⟨L1, L0, [1,0,4,3,2], [1,0,4,3,2], [0,1,2,4,3]⟩,
    ⟨L2, L0, [1,0,2,4,3], [0,1,4,3,2], [1,0,2,4,3]⟩,
    ⟨L3, L0, [0,1,4,2,3], [1,0,2,3,4], [1,0,2,3,4]⟩,
    ⟨L4, L0, [1,0,2,3,4], [0,1,4,2,3], [1,0,2,3,4]⟩,
    ⟨L5, L0, [0,1,4,3,2], [1,0,2,4,3], [1,0,2,4,3]⟩,
    ⟨L6, L0, [1,0,4,2,3], [1,0,4,2,3], [0,1,2,3,4]⟩,
    ⟨L7, L0, [0,1,2,4,3], [0,1,2,4,3], [0,1,2,4,3]⟩,
    ⟨L8, L0, [3,1,0,4,2], [4,3,1,0,2], [0,2,4,3,1]⟩,
    ⟨L9, L0, [1,4,2,0,3], [1,4,2,0,3], [0,2,3,1,4]⟩,
    ⟨L10, L0, [1,4,2,3,0], [1,4,2,3,0], [0,2,3,4,1]⟩,
    ⟨L11, L0, [3,1,0,2,4], [4,3,1,2,0], [0,2,4,1,3]⟩,
    ⟨L12, L0, [2,3,0,1,4], [3,0,1,2,4], [0,2,3,4,1]⟩,
    ⟨L13, L0, [0,2,4,1,3], [0,2,4,1,3], [0,2,4,1,3]⟩,
    ⟨L14, L14, [0,1,2,3,4], [0,1,2,3,4], [0,1,2,3,4]⟩,
    ⟨L15, L0, [2,3,1,4,0], [4,3,0,1,2], [1,0,2,3,4]⟩,
    ⟨L16, L0, [4,0,3,1,2], [2,1,3,4,0], [0,2,1,3,4]⟩,
    ⟨L17, L0, [4,3,0,2,1], [2,3,1,0,4], [0,1,2,4,3]⟩,
    ⟨L18, L0, [0,2,4,3,1], [0,2,4,3,1], [0,2,4,3,1]⟩,
    ⟨L19, L0, [2,3,0,4,1], [3,0,1,4,2], [0,2,3,1,4]⟩,
    ⟨L20, L0, [2,3,1,0,4], [4,3,0,2,1], [1,0,2,4,3]⟩,
    ⟨L21, L0, [4,0,3,2,1], [2,1,3,0,4], [0,2,1,4,3]⟩,
    ⟨L22, L0, [4,3,0,1,2], [2,3,1,4,0], [0,1,2,3,4]⟩,
    ⟨L23, L14, [0,1,2,4,3], [0,1,2,4,3], [0,1,2,4,3]⟩,
    ⟨L24, L14, [0,1,4,2,3], [0,1,4,2,3], [0,1,4,2,3]⟩,
    ⟨L25, L0, [0,2,3,4,1], [0,2,3,4,1], [0,2,3,4,1]⟩,
    ⟨L26, L0, [4,0,2,3,1], [2,1,0,3,4], [0,2,4,1,3]⟩,
    ⟨L27, L0, [3,2,1,0,4], [4,2,3,1,0], [0,1,2,4,3]⟩,
    ⟨L28, L0, [2,3,4,0,1], [3,0,4,1,2], [0,2,1,3,4]⟩,
    ⟨L29, L0, [3,4,0,1,2], [2,4,3,0,1], [1,0,2,3,4]⟩,
    ⟨L30, L0, [1,4,3,2,0], [1,4,3,2,0], [0,2,4,3,1]⟩,
    ⟨L31, L0, [3,1,2,0,4], [4,3,2,1,0], [0,2,1,4,3]⟩,
    ⟨L32, L0, [1,4,0,2,3], [1,4,0,2,3], [0,2,1,3,4]⟩,
    ⟨L33, L0, [3,1,4,0,2], [4,3,0,1,2], [0,2,3,4,1]⟩,
    ⟨L34, L0, [4,0,1,3,2], [2,1,4,3,0], [0,2,3,1,4]⟩,
    ⟨L35, L0, [2,4,3,0,1], [3,4,0,1,2], [0,1,2,3,4]⟩,
    ⟨L36, L0, [4,2,3,1,0], [3,2,1,0,4], [1,0,2,4,3]⟩,
    ⟨L37, L0, [0,2,1,4,3], [0,2,1,4,3], [0,2,1,4,3]⟩,
    ⟨L38, L14, [0,1,3,2,4], [0,1,3,2,4], [0,1,3,2,4]⟩,
    ⟨L39, L0, [2,3,1,0,4], [3,0,2,1,4], [0,2,4,3,1]⟩,
    ⟨L40, L14, [0,1,4,3,2], [0,1,4,3,2], [0,1,4,3,2]⟩,
    ⟨L41, L0, [4,0,2,1,3], [2,1,0,4,3], [0,2,4,3,1]⟩,
    ⟨L42, L0, [0,2,3,1,4], [0,2,3,1,4], [0,2,3,1,4]⟩,
    ⟨L43, L0, [3,4,0,2,1], [2,4,3,1,0], [1,0,2,4,3]⟩,
    ⟨L44, L0, [2,3,4,1,0], [3,0,4,2,1], [0,2,1,4,3]⟩,
    ⟨L45, L0, [3,2,1,4,0], [4,2,3,0,1], [0,1,2,3,4]⟩,
    ⟨L46, L0, [4,0,1,2,3], [2,1,4,0,3], [0,2,3,4,1]⟩,
    ⟨L47, L0, [4,2,3,0,1], [3,2,1,4,0], [1,0,2,3,4]⟩,
    ⟨L48, L0, [2,4,3,1,0], [3,4,0,2,1], [0,1,2,4,3]⟩,
    ⟨L49, L0, [0,2,1,3,4], [0,2,1,3,4], [0,2,1,3,4]⟩,
    ⟨L50, L14, [0,1,3,4,2], [0,1,3,4,2], [0,1,3,4,2]⟩,
    ⟨L51, L0, [2,3,1,4,0], [3,0,2,4,1], [0,2,4,1,3]⟩,
    ⟨L52, L0, [1,4,3,0,2], [1,4,3,0,2], [0,2,4,1,3]⟩,
    ⟨L53, L0, [3,1,2,4,0], [4,3,2,0,1], [0,2,1,3,4]⟩,
    ⟨L54, L0, [1,4,0,3,2], [1,4,0,3,2], [0,2,1,4,3]⟩,
    ⟨L55, L0, [3,1,4,2,0], [4,3,0,2,1], [0,2,3,1,4]⟩ ]

private def lookup (r : Row) (i : Fin 5) : Fin 5 := Fin.ofNat 5 (r.getD i.val 0)

private def decode (S : Square) (i : Fin 5) : Fin 5 → Fin 5 := lookup (S.getD i.val [])

private theorem decode_enc (L : Fin 5 → Fin 5 → Fin 5) : decode (encSquare L) = L := by
  funext i j
  apply Fin.ext
  rw [decode, lookup, getD_encSquare, getD_encRow, Fin.val_ofNat, Nat.mod_eq_of_lt (L i j).isLt]

private def checked (w : Relabeling) : Prop :=
  Function.Injective (lookup w.rows) ∧
  Function.Injective (lookup w.cols) ∧
  Function.Injective (lookup w.syms) ∧
  (encSquare (decode w.target) = L0 ∨ encSquare (decode w.target) = L14) ∧
  ∀ i j, decode w.target (lookup w.rows i) (lookup w.cols j) =
    lookup w.syms (decode w.source i j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem checked_all : ∀ w ∈ table, checked w := by
  unfold checked
  decide +kernel

private theorem table_exact : squares = table.map Relabeling.source :=
  generated.trans (by rfl)

private noncomputable def asPerm (f : Fin 5 → Fin 5) (hf : Function.Injective f) :
    Equiv.Perm (Fin 5) :=
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)

theorem iso_cover (L : Fin 5 → Fin 5 → Fin 5) (h : encSquare L ∈ squares) :
    ∃ r c s : Equiv.Perm (Fin 5), ∃ T : Fin 5 → Fin 5 → Fin 5,
      (encSquare T = L0 ∨ encSquare T = L14) ∧
      ∀ i j, T (r i) (c j) = s (L i j) := by
  rw [table_exact] at h
  obtain ⟨w, hw, he⟩ := List.mem_map.mp h
  obtain ⟨hr, hc, hs, ht, hcell⟩ := checked_all w hw
  rw [he, decode_enc] at hcell
  exact ⟨asPerm _ hr, asPerm _ hc, asPerm _ hs, decode w.target, ht, hcell⟩

end Packing42.Triangle

end

/-! ## 14. TwoCases -/
section

/-!
# Checking the two representatives

Only the two displayed squares require clique computations. The separate
isotopy argument ensures that every reduced square can be relabeled to
one of them.
-/

namespace Packing42.Triangle

section
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000

theorem stats_L0 : stats L0 = (79, true, false) := by decide +kernel
theorem stats_L14 : stats L14 = (75, true, false) := by decide +kernel

end

private theorem no_six {T : Square} (h : T = L0 ∨ T = L14) :
    clique 6 (extras T) = false := by
  change (stats T).2.2 = false
  rcases h with rfl | rfl
  · rw [stats_L0]
  · rw [stats_L14]

/-- Six pairwise singly intersecting choices would force the six-clique
test to succeed on one of the two representatives. -/
theorem forbidden (L : Fin 5 → Fin 5 → Fin 5) (hL : encSquare L = L0 ∨ encSquare L = L14)
    (m : Fin 6 → Fin 5) (p : Fin 6 → Fin 5 → Fin 5) (s : Fin 6 → Fin 5)
    (hp : ∀ a, Function.Injective (p a))
    (hs : ∀ a t, (∃ i, i ≠ m a ∧ L i (p a i) = t) ↔ t ≠ s a)
    (hm : ∀ a b, a ≠ b →
      (positions (m a) (p a) (s a) ∩ positions (m b) (p b) (s b)).card = 1) :
    False := by
  choose x hx hbits using fun i => extra_complete L (m i) (p i) (s i) (hp i) (hs i)
  have hinj : Function.Injective x := by
    intro i j heq
    by_contra hne
    have he : positions (m i) (p i) (s i) = positions (m j) (p j) (s j) := by
      ext k
      rw [← hbits i k, ← hbits j k, heq]
    have h := hm i j hne
    rw [← he, Finset.inter_self] at h
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
    have ha : 25 + (m i).val ∈ positions (m i) (p i) (s i) := by simp [positions]
    have hb : 30 + (p i (m i)).val ∈ positions (m i) (p i) (s i) := by simp [positions]
    rw [hv, Finset.mem_singleton] at ha hb
    omega
  have hfound : clique 6 (extras (encSquare L)) = true := by
    apply clique_complete (S := Finset.univ.image x)
    · rw [Finset.card_image_of_injective _ hinj]
      simp
    · intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact hx i
    · intro a ha b hb hab
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      exact compatible_of_inter (hbits i) (hbits j) (hm i j (mt (congrArg x) hab))
  rw [no_six hL] at hfound
  contradiction

end Packing42.Triangle

end

/-! ## 15. Normalize -/
section

/-!
# From a labeled grid to a reduced Latin square

The 25 row-column pairs occur exactly once. Their symbols form a Latin
square, which can be reduced by permuting its symbol and row labels.
Apply those same permutations to the missing labels of all extra lines.
-/

open Finset Packing42.Triangle

namespace FortyTwo.GridData

/-- Recover the Latin square on the original labels. -/
private theorem latin (g : GridData) :
    ∃ L : Fin 5 → Fin 5 → Fin 5,
      (∀ i, Function.Injective (L i)) ∧ (∀ j, Function.Injective (fun i => L i j)) ∧
      ∀ x ∈ g.pts, L (g.row x) (g.col x) = g.sym x := by
  have he : g.pts.image (fun x => (g.row x, g.col x)) = univ ×ˢ univ := by
    apply eq_of_subset_of_card_le
    · intro p _
      exact mem_product.mpr ⟨mem_univ _, mem_univ _⟩
    · rw [card_product, card_image_of_injOn g.rc, g.card]
      simp
  have hex : ∀ i j : Fin 5, ∃ x ∈ g.pts, g.row x = i ∧ g.col x = j := by
    intro i j
    have hm : (i, j) ∈ g.pts.image (fun x => (g.row x, g.col x)) := by
      rw [he]
      exact mem_product.mpr ⟨mem_univ _, mem_univ _⟩
    obtain ⟨x, hx, h⟩ := mem_image.mp hm
    exact ⟨x, hx, Prod.mk.inj h⟩
  choose p hp hr hc using hex
  refine ⟨fun i j => g.sym (p i j), ?_, ?_, ?_⟩
  · intro i j k h
    have e := g.rs (hp i j) (hp i k) (Prod.ext ((hr i j).trans (hr i k).symm) h)
    exact (hc i j).symm.trans ((congrArg g.col e).trans (hc i k))
  · intro j i k h
    have e := g.cs (hp i j) (hp k j) (Prod.ext ((hc i j).trans (hc k j).symm) h)
    exact (hr i j).symm.trans ((congrArg g.row e).trans (hr k j))
  · intro x hx
    exact congrArg g.sym (g.rc (hp _ _) hx (Prod.ext (hr _ _) (hc _ _)))

/-- Permuting two families of labels preserves each extra line and all
intersection counts, including coincidences of missing labels. -/
private def relabel (g : GridData) (r s : Equiv.Perm (Fin 5)) : GridData where
  pts := g.pts
  card := g.card
  row := r ∘ g.row
  col := g.col
  sym := s ∘ g.sym
  rc := by
    intro x hx y hy h
    obtain ⟨hr, hc⟩ := Prod.mk.inj h
    exact g.rc hx hy (Prod.ext (r.injective hr) hc)
  rs := by
    intro x hx y hy h
    obtain ⟨hr, hs⟩ := Prod.mk.inj h
    exact g.rs hx hy (Prod.ext (r.injective hr) (s.injective hs))
  cs := by
    intro x hx y hy h
    obtain ⟨hc, hs⟩ := Prod.mk.inj h
    exact g.cs hx hy (Prod.ext hc (s.injective hs))
  cells := g.cells
  mr := r ∘ g.mr
  mc := g.mc
  ms := s ∘ g.ms
  sub := g.sub
  size := g.size
  injR i := r.injective.comp_injOn (g.injR i)
  injC := g.injC
  injS i := s.injective.comp_injOn (g.injS i)
  missR i x hx := r.injective.ne (g.missR i x hx)
  missC := g.missC
  missS i x hx := s.injective.ne (g.missS i x hx)
  meet := by
    intro i j h
    simpa only [Function.comp_apply, r.injective.eq_iff, s.injective.eq_iff] using g.meet i j h

/-- First use the inverse of row zero to rename symbols. Then the new
column zero gives the desired permutation of the rows. -/
theorem normalized (g : GridData) :
    ∃ (g' : GridData) (L : Fin 5 → Fin 5 → Fin 5), encSquare L ∈ squares ∧
      ∀ x ∈ g'.pts, L (g'.row x) (g'.col x) = g'.sym x := by
  obtain ⟨L, hr, hc, hL⟩ := latin g
  let s := (Equiv.ofBijective (L 0) (Finite.injective_iff_bijective.mp (hr 0))).symm
  have hs (i : Fin 5) : s (L 0 i) = i := s.apply_symm_apply i
  let r := Equiv.ofBijective (fun i => s (L i 0))
    (Finite.injective_iff_bijective.mp (s.injective.comp (hc 0)))
  have hz : r.symm 0 = 0 := r.symm_apply_eq.mpr (hs 0).symm
  let M := fun i j => s (L (r.symm i) j)
  refine ⟨relabel g r s, M, encSquare_mem M ?_ ?_ ?_ ?_, ?_⟩
  · intro i
    exact s.injective.comp (hr (r.symm i))
  · intro j
    exact s.injective.comp ((hc j).comp r.symm.injective)
  · intro i
    dsimp [M]
    rw [hz, hs]
  · intro i
    exact r.apply_symm_apply i
  · intro x hx
    change s (L (r.symm (r (g.row x))) (g.col x)) = s (g.sym x)
    rw [r.symm_apply_apply, hL _ hx]

end FortyTwo.GridData

end

/-! ## 16. TwoMarks -/
section

/-!
# Encoding extra lines

A four-cell transversal determines a permutation after filling its single
missing coordinate. Three further positions in the set representation
record the absent row, column and symbol. Counting common positions
then counts precisely the common cells and common markers.
-/

open Finset Packing42.Triangle
namespace FortyTwo.GridData

private theorem rangeFour (c : Finset Q) (f : Q → Fin 5) (u : Fin 5)
    (h : c.card = 4) (hf : Set.InjOn f ↑c) (hu : ∀ x ∈ c, f x ≠ u) :
    c.image f = univ.erase u := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨hu x hx, mem_univ _⟩
  · rw [card_image_of_injOn hf, h, card_erase_of_mem (mem_univ _), card_fin]

private theorem rangeFour' (c : Finset Q) (f : Q → Fin 5) (u : Fin 5)
    (h : c.card = 4) (hf : Set.InjOn f ↑c) (hu : ∀ x ∈ c, f x ≠ u)
    (i : Fin 5) (hi : i ≠ u) : ∃ x ∈ c, f x = i := by
  rw [← mem_image, rangeFour c f u h hf hu]
  exact mem_erase.mpr ⟨hi, mem_univ _⟩

/-- Complete the row-to-column map by matching the two missing labels. -/
theorem perm_exists (g : GridData) (a : Fin 6) :
    ∃ p : Fin 5 → Fin 5, Function.Injective p ∧ p (g.mr a) = g.mc a ∧
      ∀ x ∈ g.cells a, p (g.row x) = g.col x := by
  classical
  have pick := rangeFour' _ _ _ (g.size a) (g.injR a) (g.missR a)
  let p : Fin 5 → Fin 5 := fun i =>
    if h : i ≠ g.mr a then g.col (pick i h).choose else g.mc a
  have hpm : p (g.mr a) = g.mc a := by simp [p]
  have hpx (x : Q) (hx : x ∈ g.cells a) : p (g.row x) = g.col x := by
    have hh := g.missR a x hx
    dsimp only [p]
    rw [dite_eq_left hh]
    have ht := (pick (g.row x) hh).choose_spec
    exact congrArg g.col (g.injR a ht.1 hx ht.2)
  refine ⟨p, Finite.injective_iff_surjective.mpr ?_, hpm, hpx⟩
  intro j
  by_cases hj : j = g.mc a
  · exact ⟨g.mr a, hpm.trans hj.symm⟩
  obtain ⟨x,hx,he⟩ := rangeFour' _ _ _ (g.size a) (g.injC a) (g.missC a) j hj
  exact ⟨g.row x,(hpx x hx).trans he⟩

theorem used_symbols (g : GridData) (a : Fin 6)
    (L : Fin 5 → Fin 5 → Fin 5) (hL : ∀ x ∈ g.pts, L (g.row x) (g.col x) = g.sym x)
    (p : Fin 5 → Fin 5) (hp : ∀ x ∈ g.cells a, p (g.row x) = g.col x)
    (t : Fin 5) : (∃ i, i ≠ g.mr a ∧ L i (p i) = t) ↔ t ≠ g.ms a := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨x,hx,rfl⟩ := rangeFour' _ _ _ (g.size a) (g.injR a) (g.missR a) i hi
    rw [hp x hx,hL x (g.sub a hx)]
    exact g.missS a x hx
  · intro h
    obtain ⟨x,hx,rfl⟩ := rangeFour' _ _ _ (g.size a) (g.injS a) (g.missS a) t h
    refine ⟨g.row x, g.missR a x hx, ?_⟩
    rw [hp x hx,hL x (g.sub a hx)]

def indexCell (g : GridData) (x : Q) : ℕ := 5 * (g.row x).val + (g.col x).val

theorem index_lt (g : GridData) (x : Q) : g.indexCell x < 25 := by
  unfold indexCell
  omega

theorem index_inj (g : GridData) : Set.InjOn g.indexCell ↑g.pts := by
  intro x hx y hy he
  apply g.rc hx hy
  unfold indexCell at he
  apply Prod.ext <;> simp only <;> omega

/-- Insert one marker in each candidate. All old positions precede
the range of marker labels. -/
private theorem marker {A B : Finset ℕ} (n : ℕ) (u v : Fin 5)
    (ha : ∀ k ∈ A, k < n) (hb : ∀ k ∈ B, k < n) :
    (insert (n + u.val) A ∩ insert (n + v.val) B).card =
      (A ∩ B).card + if u = v then 1 else 0 := by
  by_cases h : u = v
  · subst v
    have eq : insert (n + u.val) A ∩ insert (n + u.val) B =
        insert (n + u.val) (A ∩ B) := by
      ext i
      simp only [mem_insert, mem_inter]
      tauto
    have hn : n + u.val ∉ A ∩ B := by
      intro hm
      have := ha _ (mem_inter.mp hm).1
      omega
    rw [eq, card_insert_of_notMem hn, ite_eq_left rfl]
  · have eq : insert (n + u.val) A ∩ insert (n + v.val) B = A ∩ B := by
      ext i
      simp only [mem_insert,mem_inter]
      constructor
      · rintro ⟨h₁,h₂⟩
        rcases h₁ with rfl|hm
        · rcases h₂ with hh|hn
          · omega
          · have := hb _ hn
            omega
        · rcases h₂ with rfl|hn
          · have := ha _ hm
            omega
          · exact ⟨hm,hn⟩
      · exact fun H => ⟨.inr H.1,.inr H.2⟩
    rw [eq, ite_eq_right h, Nat.add_zero]

private theorem upperInsert {A : Finset ℕ} {n : ℕ} (u : Fin 5)
    (h : ∀ k ∈ A, k < n) :
    ∀ k ∈ insert (n + u.val) A, k < n + 5 := by
  intro k hk
  rcases mem_insert.mp hk with rfl | hm
  · omega
  · have := h k hm
    omega

def region (g : GridData) (a : Fin 6) : Finset ℕ :=
  (g.cells a).image g.indexCell

def record (g : GridData) (a : Fin 6) : Finset ℕ :=
  insert (35 + (g.ms a).val) (insert (30 + (g.mc a).val)
    (insert (25 + (g.mr a).val) (g.region a)))

theorem region_lt (g : GridData) (a : Fin 6) : ∀ k ∈ g.region a, k < 25 := by
  intro k hk
  obtain ⟨x,_,rfl⟩ := mem_image.mp hk
  exact g.index_lt x

theorem region_inter (g : GridData) (a b : Fin 6) :
    (g.region a ∩ g.region b).card = (g.cells a ∩ g.cells b).card := by
  have hinj : Set.InjOn g.indexCell (↑(g.cells a) ∪ ↑(g.cells b)) :=
    g.index_inj.mono (Set.union_subset (g.sub a) (g.sub b))
  unfold region
  rw [← image_inter_of_injOn _ _ hinj]
  apply card_image_of_injOn
  exact g.index_inj.mono (fun _ h => g.sub a (mem_inter.mp h).1)

theorem record_inter (g : GridData) (a b : Fin 6) (h : a ≠ b) :
    (g.record a ∩ g.record b).card = 1 := by
  have h₁ (i : Fin 6) := upperInsert (g.mr i) (g.region_lt i)
  have h₂ (i : Fin 6) := upperInsert (g.mc i) (h₁ i)
  unfold record
  rw [marker 35 _ _ (h₂ a) (h₂ b), marker 30 _ _ (h₁ a) (h₁ b),
      marker 25 _ _ (g.region_lt a) (g.region_lt b), g.region_inter]
  exact g.meet a b h

/-- The actual positions used by the search include exactly the
cells and markers of an extra line. -/
theorem record_eq (g : GridData) (a : Fin 6) (p : Fin 5 → Fin 5)
    (hm : p (g.mr a) = g.mc a) (hp : ∀ x ∈ g.cells a, p (g.row x) = g.col x) :
    positions (g.mr a) p (g.ms a) = g.record a := by
  have hcells : ((univ.erase (g.mr a)).image fun i => 5 * i.val + (p i).val) =
      g.region a := by
    rw [← rangeFour _ _ _ (g.size a) (g.injR a) (g.missR a), image_image]
    apply image_congr
    intro x hx
    simp only [Function.comp_apply, indexCell, hp x hx]
  unfold positions
  rw [hm, hcells]
  ext k
  simp only [record, mem_insert, mem_union, mem_singleton]
  tauto

/-- Relabel the rows, columns and symbols by three independent permutations.
The three missing labels of each extra line transform in exactly the same
way, preserving all three contributions to its intersection counts. -/
private def relabelAll (g : GridData) (r c s : Equiv.Perm (Fin 5)) : GridData where
  pts := g.pts
  card := g.card
  row := r ∘ g.row
  col := c ∘ g.col
  sym := s ∘ g.sym
  rc := by
    intro x hx y hy h
    obtain ⟨hr, hc⟩ := Prod.mk.inj h
    exact g.rc hx hy (Prod.ext (r.injective hr) (c.injective hc))
  rs := by
    intro x hx y hy h
    obtain ⟨hr, hs⟩ := Prod.mk.inj h
    exact g.rs hx hy (Prod.ext (r.injective hr) (s.injective hs))
  cs := by
    intro x hx y hy h
    obtain ⟨hc, hs⟩ := Prod.mk.inj h
    exact g.cs hx hy (Prod.ext (c.injective hc) (s.injective hs))
  cells := g.cells
  mr := r ∘ g.mr
  mc := c ∘ g.mc
  ms := s ∘ g.ms
  sub := g.sub
  size := g.size
  injR i := r.injective.comp_injOn (g.injR i)
  injC i := c.injective.comp_injOn (g.injC i)
  injS i := s.injective.comp_injOn (g.injS i)
  missR i x hx := r.injective.ne (g.missR i x hx)
  missC i x hx := c.injective.ne (g.missC i x hx)
  missS i x hx := s.injective.ne (g.missS i x hx)
  meet := by
    intro i j h
    simpa only [Function.comp_apply, r.injective.eq_iff, c.injective.eq_iff,
      s.injective.eq_iff] using g.meet i j h

/-- Transfer the entire configuration, including all six extra lines,
to one of the two representatives. -/
private theorem representative (G : GridData) :
    ∃ (g : GridData) (T : Fin 5 → Fin 5 → Fin 5),
      (encSquare T = L0 ∨ encSquare T = L14) ∧
      ∀ x ∈ g.pts, T (g.row x) (g.col x) = g.sym x := by
  obtain ⟨g, L, hL, hs⟩ := G.normalized
  obtain ⟨r, c, s, T, hT, he⟩ := iso_cover L hL
  refine ⟨relabelAll g r c s, T, hT, ?_⟩
  intro x hx
  exact (he (g.row x) (g.col x)).trans (congrArg s (hs x hx))

/-- The six extra lines give a forbidden family on a representative. -/
theorem impossible (G : GridData) : False := by
  obtain ⟨g, T, hT, hs⟩ := representative G
  choose p hinj hm hp using g.perm_exists
  refine forbidden T hT g.mr p g.ms hinj (fun a => g.used_symbols a T hs _ (hp a)) ?_
  intro a b h
  rw [g.record_eq a _ (hm a) (hp a), g.record_eq b _ (hm b) (hp b)]
  exact g.record_inter a b h

end FortyTwo.GridData

end

/-! ## 17. Witness -/
section

/-!
# A packing of 30 blocks

Jordan Boisclair's construction, as listed in A. E. Brouwer's table at
https://aeb.win.tue.nl/codes/cwc/d12/a42.12.7.30.
Here coordinates run from 0 to 41, obtained by subtracting one from each
listed coordinate.
-/

namespace FortyTwo

def Valid (F : Fam P) : Prop :=
  (∀ b ∈ F, b.card = 7) ∧ (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)

def boisclair : Fam P :=
  { {1, 7, 9, 12, 17, 27, 29},
    {5, 6, 9, 20, 24, 28, 30},
    {7, 10, 14, 18, 30, 31, 32},
    {1, 8, 16, 18, 21, 24, 33},
    {3, 11, 15, 25, 27, 30, 33},
    {0, 2, 5, 13, 18, 27, 34},
    {0, 7, 15, 20, 23, 26, 35},
    {5, 8, 11, 12, 22, 31, 35},
    {6, 10, 17, 19, 33, 34, 35},
    {4, 21, 22, 29, 30, 34, 36},
    {3, 14, 17, 22, 24, 26, 37},
    {8, 10, 13, 15, 28, 29, 37},
    {2, 12, 16, 19, 23, 30, 37},
    {0, 6, 11, 14, 16, 29, 38},
    {13, 17, 20, 21, 25, 31, 38},
    {4, 8, 19, 26, 27, 32, 38},
    {1, 3, 5, 10, 23, 36, 38},
    {3, 4, 9, 13, 16, 35, 39},
    {6, 12, 18, 25, 26, 36, 39},
    {1, 11, 20, 32, 34, 37, 39},
    {2, 7, 22, 28, 33, 38, 39},
    {1, 2, 4, 6, 15, 31, 40},
    {0, 3, 12, 21, 28, 32, 40},
    {8, 9, 14, 23, 25, 34, 40},
    {7, 11, 13, 19, 24, 36, 40},
    {4, 11, 17, 18, 23, 28, 41},
    {2, 24, 25, 29, 32, 35, 41},
    {0, 9, 31, 33, 36, 37, 41},
    {5, 14, 15, 19, 21, 39, 41},
    {10, 16, 20, 22, 27, 40, 41} }

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem boisclair_valid : Valid boisclair ∧ boisclair.card = 30 := by
  unfold Valid
  decide +kernel

theorem attainable : ∃ F : Fam P, Valid F ∧ F.card = 30 :=
  ⟨boisclair, boisclair_valid⟩

end FortyTwo

end

/-! ## 18. Coding -/
section

/-!
# Translation to binary constant-weight codes

Count the coordinates of disagreement directly. They are exactly the union
of the supports with the common coordinates removed.
-/

namespace FortyTwo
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

end FortyTwo

end

/-! ## 19. Neighbors -/
section

/-!
# Point deletion for seven-set packings

Delete a point and the blocks through it. Renumber the remaining points,
then count how many times each block survives as the deleted point varies.
-/

namespace FortyTwo
open Finset

/-- The same packing condition at any length. -/
def ValidAt {n : ℕ} (F : Fam (Fin n)) : Prop :=
  (∀ b ∈ F, b.card = 7) ∧ (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)

def Bound (n c : ℕ) : Prop := ∀ F : Fam (Fin n), ValidAt F → F.card ≤ c

variable {n c : ℕ}

private def relabel (x : Fin (n + 1)) (b : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun i => x.succAbove i ∈ b

private theorem restore {x : Fin (n + 1)} {b : Finset (Fin (n + 1))} (hx : x ∉ b) :
    (relabel x b).image x.succAbove = b := by
  ext y
  constructor
  · intro hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hi).2
  · intro hy
    have hyx : y ≠ x := by rintro rfl; exact hx hy
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hyx
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩

/-- The surviving blocks give a packing on one fewer point. -/
theorem delete_one (upper : Bound n c) {F : Fam (Fin (n + 1))} (hF : ValidAt F)
    (x : Fin (n + 1)) : (F.filter fun b => x ∉ b).card ≤ c := by
  let S := F.filter fun b => x ∉ b
  have hinv : Set.LeftInvOn (fun b => b.image x.succAbove) (relabel x) ↑S := by
    intro b hb
    exact restore (mem_filter.mp hb).2
  change S.card ≤ c
  rw [← card_image_of_injOn hinv.injOn]
  apply upper
  constructor
  · intro b hb
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hb
    rw [← card_image_of_injective _ (Fin.succAbove_right_injective (p := x)),
      restore (mem_filter.mp hB).2]
    exact hF.1 B (mem_filter.mp hB).1
  · intro a ha b hb hab
    obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hb
    have hAB : A ≠ B := fun he => hab (congrArg (relabel x) he)
    rw [← card_image_of_injective _ (Fin.succAbove_right_injective (p := x))]
    apply le_trans (card_le_card (image_inter_subset x.succAbove _ _))
    rw [restore (mem_filter.mp hA).2, restore (mem_filter.mp hB).2]
    exact hF.2 A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hAB

/-- Every block survives exactly `n + 1 - 7` deletions. -/
theorem point_deletion (upper : Bound n c) {F : Fam (Fin (n + 1))} (hF : ValidAt F) :
    (n + 1 - 7) * F.card ≤ (n + 1) * c := by
  have hcount (b : Finset (Fin (n + 1))) (hb : b ∈ F) :
      (∑ x : Fin (n + 1), if x ∉ b then 1 else 0) = n + 1 - 7 := by
    rw [← sum_filter, ← card_eq_sum_ones, filter_notMem_eq_sdiff,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hF.1 b hb]
  calc
    (n + 1 - 7) * F.card = ∑ b ∈ F, ∑ x : Fin (n + 1), if x ∉ b then 1 else 0 :=
      (Nat.mul_comm _ _).trans (sum_const_nat hcount).symm
    _ = ∑ x : Fin (n + 1), (F.filter fun b => x ∉ b).card := by
      rw [sum_comm]
      simp only [card_eq_sum_ones, sum_filter]
    _ ≤ ∑ _x : Fin (n + 1), c := sum_le_sum fun x _ => delete_one upper hF x
    _ = (n + 1) * c := by simp

theorem bound_step (hn : 7 ≤ n) (upper : Bound n c) :
    Bound (n + 1) ((n + 1) * c / (n + 1 - 7)) := by
  intro F hF
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [Nat.mul_comm]
  exact point_deletion upper hF

theorem upper43 (upper : ∀ F : Fam P, Valid F → F.card ≤ 30) : Bound 43 35 :=
  bound_step (n := 42) (c := 30) (by decide) upper

theorem upper44 (upper : ∀ F : Fam P, Valid F → F.card ≤ 30) : Bound 44 41 :=
  bound_step (n := 43) (c := 35) (by decide) (upper43 upper)

end FortyTwo

end

/-! ## 20. Exact -/
section

/-!
# The maximum number of seven-subsets on 42 points is 30

A packing consists of seven-element blocks meeting pairwise in at most
one point. The main theorems below state optimality both as an extremal
set problem and as a problem about binary constant-weight codes.
-/

namespace FortyTwo
open Finset

/-- The three pencils in a pure configuration would force six
mutually compatible extra lines on a reduced Latin square. -/
theorem no_pure {G : Fam Q} {x y z : Q} (h : Pure G x y z) : False := by
  obtain ⟨grid⟩ := grid_exists h
  exact grid.impossible

/-- No family of exactly 31 blocks satisfies the packing conditions. -/
theorem no31 {F : Fam P} (h : Pack F) : False := by
  have hs := stats h
  obtain ⟨x, hx, y, hy, z, hz, ht⟩ := trio_exists h hs
  obtain ⟨G, hG⟩ := extend_pure h hs hx hy hz ht
  exact no_pure hG

/-- A larger example would contain a 31-block example. -/
theorem upper (F : Fam P) (hv : Valid F) : F.card ≤ 30 := by
  by_contra h
  have h31 : 31 ≤ F.card := by omega
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq h31
  exact no31 (F := T) ⟨ht, fun b hb => hv.1 b (hT hb),
    fun a ha b hb => hv.2 a (hT ha) b (hT hb)⟩

/-- The exact packing result, with no auxiliary hypotheses. -/
theorem packing42 :
    (∃ F : Finset (Finset (Fin 42)), F.card = 30 ∧
        (∀ b ∈ F, b.card = 7) ∧
        (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)) ∧
    (∀ F : Finset (Finset (Fin 42)), (∀ b ∈ F, b.card = 7) →
        (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) → F.card ≤ 30) := by
  obtain ⟨F,hv,hf⟩ := attainable
  exact ⟨⟨F, hf, hv⟩, fun G hs hi => upper G ⟨hs,hi⟩⟩

/-- The set of achievable binary-code sizes has greatest element 30. -/
theorem A_42_12_7 :
    IsGreatest {n : ℕ | ∃ C : Finset (Fin 42 → Bool), C.card = n ∧
      (∀ w ∈ C, (univ.filter (fun i => w i = true)).card = 7) ∧
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → 12 ≤ (univ.filter (fun i => u i ≠ v i)).card)} 30 := by
  constructor
  · obtain ⟨C,hC,hc⟩ := (binary_iff 30).mpr attainable
    exact ⟨C,hc,hC⟩
  · rintro n ⟨C,hc,hC⟩
    obtain ⟨F,hv,hf⟩ := (binary_iff n).mp ⟨C,hC,hc⟩
    exact hf ▸ upper F hv

/-- Unconditional consequences of the point-deletion inequality. -/
theorem adjacent_bounds : Bound 43 35 ∧ Bound 44 41 :=
  ⟨upper43 upper, upper44 upper⟩

end FortyTwo

end

#print axioms FortyTwo.packing42
#print axioms FortyTwo.A_42_12_7
#print axioms FortyTwo.adjacent_bounds
