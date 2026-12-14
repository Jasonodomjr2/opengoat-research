import CutInequality

/-! A statement directly for binary incidence matrices of symmetric configurations.
It assumes equal sizes, regularity, and no repeated pair of either kind.
No Gram or spectral hypotheses are needed. -/

namespace Packing46.Cut
open Finset

variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]

def swap (A : I → B → ℤ) (b : B) (i : I) : ℤ := A i b

/-- Adjacency matrix of the graph of uncovered pairs. -/
def missing (A : I → B → ℤ) (k : ℤ) (i j : I) : ℤ :=
  (if i = j then k-1 else 0) + 1 - gram A i j

omit [Fintype I] [DecidableEq B] in
lemma mis_sym (A : I → B → ℤ) (k : ℤ) (i j : I) :
    missing A k i j = missing A k j i := by
  unfold missing gram
  have e : (if i = j then k-1 else 0) = (if j = i then k-1 else 0) := by
    by_cases hij : i = j
    · subst j; rfl
    · simp [hij, Ne.symm hij]
  rw [e]
  congr 1
  exact sum_congr rfl fun b _ => mul_comm (A i b) (A j b)

omit [DecidableEq B] in
lemma mis_deg (A : I → B → ℤ) (k : ℤ)
    (hr : ∀ i, ∑ b, A i b = k) (hc : ∀ b, ∑ i, A i b = k) (i : I) :
    ∑ j, missing A k i j = (Fintype.card I : ℤ) - 1 - k*(k-1) := by
  have h : (∑ j, gram A i j) = k*k := by
    unfold gram
    rw [sum_comm]
    simp only [← mul_sum, hc, ← sum_mul, hr]
  unfold missing
  rw [sum_sub_distrib, sum_add_distrib, h]
  simp only [sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
  ring

omit [Fintype I] [DecidableEq B] in
lemma mis_sign (A : I → B → ℤ) (k : ℤ) (hb : ∀ i b, A i b = 0 ∨ A i b = 1)
    (hr : ∀ i, ∑ b, A i b = k) (hx : ∀ i j, i ≠ j → gram A i j ≤ 1) (i j : I) :
    0 ≤ missing A k i j := by
  unfold missing
  by_cases he : i = j
  · subst j
    have hdi : gram A i i = k := by
      rw [← hr i]
      exact sum_congr rfl fun b _ => by rcases hb i b with h|h <;> simp [h]
    rw [ite_eq_left rfl, hdi]
    omega
  · rw [ite_eq_right he]
    have := hx i j he
    omega

lemma intertwine (A : I → B → ℤ) (k : ℤ)
    (hr : ∀ i, ∑ b, A i b = k) (hc : ∀ b, ∑ i, A i b = k) (i : I) (b : B) :
    (∑ j, missing A k j i * A j b) = ∑ c, missing (swap A) k b c * A i c := by
  have h : (∑ j, gram A j i * A j b) = ∑ c, gram (swap A) b c * A i c := by
    unfold gram swap
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun j _ => by ring
  unfold missing
  simp only [sub_mul, add_mul, one_mul, sum_sub_distrib, sum_add_distrib]
  rw [h, hc, hr]
  simp only [ite_mul, zero_mul, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]

/-- The complete bound for a regular binary incidence matrix. The last two
hypotheses on intersections say no two distinct rows or columns overlap twice. -/
theorem config_cut (A : I → B → ℤ) (k : ℤ) (s : I → ℤ)
    (heq : Fintype.card B = Fintype.card I)
    (hb : ∀ i b, A i b = 0 ∨ A i b = 1)
    (hr : ∀ i, ∑ b, A i b = k) (hc : ∀ b, ∑ i, A i b = k)
    (hx : ∀ i j, i ≠ j → gram A i j ≤ 1) (hy : ∀ b c, b ≠ c → gram (swap A) b c ≤ 1)
    (hu : ∀ i, s i = 0 ∨ s i = 1) :
    let P := missing A k
    let d := ∑ i, out P s i
    let δ := (Fintype.card I : ℤ) - 1 - k*(k-1)
    (∑ i, ∑ j, P i j * s i * (1-s j) * (out P s i - 1) * (inn P s j - 1)) ≤ d*(d-δ) ∧
      (0 < d → δ ≤ d) := by
  have ha : ∀ i b, 0 ≤ A i b := fun i b => by rcases hb i b with h|h <;> omega
  have hg (i j : I) : gram A i j = (if i = j then k-1 else 0) + 1 - missing A k i j := by
    unfold missing
    ring
  have hp := mis_deg A k hr hc
  have hq := mis_deg (swap A) k hc hr
  rw [heq] at hq
  have hm := mis_sign A k hb hr hx
  have hn := mis_sign (swap A) k (fun b i => hb i b) hc hy
  have hi := intertwine A k hr hc
  exact ⟨cut_inequality _ _ _ _ _ _ ha hr hg hp (mis_sym A k) hm hq (mis_sym _ k) hn hi hu,
    cut_lower_bound _ _ _ _ _ _ ha hr hg hp (mis_sym A k) hm hq (mis_sym _ k) hn hi hu⟩

end Packing46.Cut
#print axioms Packing46.Cut.config_cut
