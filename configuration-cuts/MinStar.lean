import ConfigCut

/-! A crossing edge in a degree-sized cut of a configuration leave
must have an endpoint incident with no other crossing edge. -/

namespace Packing46.Cut
open Finset
variable {I B : Type} [Fintype I] [Fintype B]

lemma term_le (P : I → I → ℤ) (s : I → ℤ) (hs : ∀ i j, P i j = P j i)
    (hm : ∀ i j, 0 ≤ P i j) (hu : ∀ i, s i = 0 ∨ s i = 1)
    (i j : I) (he : 0 < P i j * s i * (1 - s j)) :
    1 ≤ out P s i ∧ 1 ≤ inn P s j := by
  have hn : ∀ i, 0 ≤ s i := fun t => by rcases hu t with h|h <;> omega
  have ht : ∀ i, 0 ≤ 1 - s i := fun t => by rcases hu t with h|h <;> omega
  have h1 : P i j * s i * (1 - s j) ≤ out P s i :=
    single_le_sum (f := fun t => P i t * s i * (1 - s t))
      (fun t _ => mul_nonneg (mul_nonneg (hm i t) (hn i)) (ht t)) (mem_univ j)
  have h2 : P i j * s i * (1 - s j) ≤ inn P s j := by
    rw [hs i j]
    refine single_le_sum (f := fun t => P j t * s t * (1 - s j)) ?_ (mem_univ i)
    exact fun t _ => mul_nonneg (mul_nonneg (hm j t) (hn t)) (ht j)
  omega

lemma star (P : I → I → ℤ) (s : I → ℤ) (hs : ∀ i j, P i j = P j i)
    (hm : ∀ i j, 0 ≤ P i j) (hu : ∀ i, s i = 0 ∨ s i = 1)
    (hz : (∑ i, ∑ j, P i j * s i * (1-s j) * (out P s i - 1) * (inn P s j - 1)) ≤ 0)
    (i j : I) (he : 0 < P i j * s i * (1 - s j)) :
    out P s i = 1 ∨ inn P s j = 1 := by
  let f a b := P a b * s a * (1 - s b) * (out P s a - 1) * (inn P s b - 1)
  have hf (a b : I) : 0 ≤ f a b := by
    have h1 : 0 ≤ s a := by rcases hu a with h|h <;> omega
    have h2 : 0 ≤ 1 - s b := by rcases hu b with h|h <;> omega
    have h := mul_nonneg (mul_nonneg (hm a b) h1) h2
    unfold f
    rcases h.eq_or_lt with h|h
    · rw [← h]
      simp
    have ht := term_le P s hs hm hu a b h
    exact mul_nonneg (mul_nonneg h.le (by omega)) (by omega)
  have hrow : f i j ≤ ∑ b, f i b := single_le_sum (f := f i) (fun b _ => hf i b) (mem_univ j)
  have hall : (∑ b, f i b) ≤ ∑ a, ∑ b, f a b := single_le_sum (f := fun a => ∑ b, f a b)
    (fun a _ => sum_nonneg (fun b _ => hf a b)) (mem_univ i)
  have h := (hrow.trans hall).trans hz
  have ht := term_le P s hs hm hu i j he
  by_contra hne
  exact (not_lt_of_ge h) (mul_pos (mul_pos he (by omega)) (by omega))

variable [DecidableEq I] [DecidableEq B]

theorem minimum_star (A : I → B → ℤ) (k : ℤ) (s : I → ℤ)
    (heq : Fintype.card B = Fintype.card I)
    (hb : ∀ i b, A i b = 0 ∨ A i b = 1)
    (hr : ∀ i, ∑ b, A i b = k) (hc : ∀ b, ∑ i, A i b = k)
    (hx : ∀ i j, i ≠ j → gram A i j ≤ 1) (hy : ∀ b c, b ≠ c → gram (swap A) b c ≤ 1)
    (hu : ∀ i, s i = 0 ∨ s i = 1)
    (hd : (∑ i, out (missing A k) s i) = (Fintype.card I : ℤ) - 1 - k*(k-1))
    (i j : I) (e : 0 < missing A k i j * s i * (1 - s j)) :
    out (missing A k) s i = 1 ∨ inn (missing A k) s j = 1 := by
  have h := (config_cut A k s heq hb hr hc hx hy hu).1
  rw [hd, sub_self, mul_zero] at h
  exact star (missing A k) s (mis_sym A k) (mis_sign A k hb hr hx) hu h i j e

end Packing46.Cut
#print axioms Packing46.Cut.minimum_star
