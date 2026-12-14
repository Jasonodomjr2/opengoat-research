import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Basic

/-! A general edge-cut obstruction for point and line leaves of symmetric
configurations. All weights are integers. The hypotheses of the main theorem
are the incidence row sums, regular leaves, the point Gram identity and
intertwining of the two leave matrices by the incidence matrix. -/

namespace Packing46.Cut
open Finset
variable {I B : Type} [Fintype I] [Fintype B]

def push (A : I → B → ℤ) (x : I → ℤ) (b : B) : ℤ := ∑ i, x i * A i b

def dot (x y : I → ℤ) : ℤ := ∑ i, x i * y i

def form (P : I → I → ℤ) (x y : I → ℤ) : ℤ :=
  ∑ i, ∑ j, P i j * x i * y j

def gram (A : I → B → ℤ) (i j : I) : ℤ := ∑ b, A i b * A j b

def lap (P : I → I → ℤ) (x : I → ℤ) (i : I) : ℤ :=
  ∑ j, P i j * (x i - x j)

lemma dot_push (A : I → B → ℤ) (x y : I → ℤ) :
    dot (push A x) (push A y) = form (gram A) x y := by
  unfold dot push form gram
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by ring

lemma mass_push (A : I → B → ℤ) (x : I → ℤ) (k : ℤ)
    (h : ∀ i, ∑ b, A i b = k) :
    ∑ b, push A x b = k * ∑ i, x i := by
  unfold push
  rw [sum_comm]
  simp only [← mul_sum, h, ← sum_mul, mul_comm k]

omit [Fintype B] in
lemma push_sub (A : I → B → ℤ) (x y : I → ℤ) (b : B) :
    push A (fun i => x i - y i) b = push A x b - push A y b := by
  simp only [push, sub_mul, sum_sub_distrib]

lemma lap_eq (P : I → I → ℤ) (x : I → ℤ) (δ : ℤ)
    (h : ∀ i, ∑ j, P i j = δ) (i : I) :
    lap P x i = δ * x i - ∑ j, P i j * x j := by
  simp only [lap, mul_sub, sum_sub_distrib, ← sum_mul, h]

lemma push_lap (A : I → B → ℤ) (P : I → I → ℤ) (Q : B → B → ℤ)
    (δ : ℤ) (hp : ∀ i, ∑ j, P i j = δ) (hq : ∀ b, ∑ c, Q b c = δ)
    (hc : ∀ i b, (∑ j, P j i * A j b) = ∑ c, Q b c * A i c)
    (s : I → ℤ) (b : B) :
    push A (lap P s) b = lap Q (push A s) b := by
  simp only [push, lap_eq P s δ hp, lap_eq Q _ δ hq, sub_mul, sum_sub_distrib]
  congr 1
  · simp only [mul_assoc, mul_sum]
  · simp only [sum_mul]
    rw [sum_comm]
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    calc
      _ = (∑ j, P j i * A j b) * s i := by
        rw [sum_mul]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by
        rw [hc, sum_mul]
        exact sum_congr rfl fun c _ => by ring

lemma int_bound (r s : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r + s - 2 * (r*s) ≤ |r-s| := by
  by_cases hz : s = 0
  · simp [hz, abs_of_nonneg hr]
  have h : 1 ≤ s := by omega
  have h1 := mul_le_mul_of_nonneg_left h hr
  have h2 := neg_le_abs (r-s)
  linarith

lemma energy_le (Q : B → B → ℤ) (w : B → ℤ) (hn : ∀ b c, 0 ≤ Q b c)
    (hs : ∀ b c, Q b c = Q c b) :
    (∑ b, |lap Q w b|) ≤ 2 * dot w (lap Q w) := by
  let f (b c : B) := (Q b c * (w b - w c)) * w b
  have hf : (∑ b, ∑ c, f b c) = dot w (lap Q w) := by
    simp only [f, dot, lap, ← sum_mul, mul_comm (w _)]
  calc
    _ ≤ ∑ b, ∑ c, (f b c + f c b) := by
      refine sum_le_sum fun b _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun c _ => ?_
      have h : |w b - w c| ≤ (w b - w c) * (w b - w c) := by
        rcases le_or_gt 0 (w b - w c) with h|h
        · rw [abs_of_nonneg h]
          by_cases he : w b - w c = 0
          · simp [he]
          have h1 : 1 ≤ w b - w c := by omega
          simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 h
        · rw [abs_of_neg h]
          have h1 : 1 ≤ -(w b - w c) := by omega
          have h2 := mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ -(w b - w c))
          linarith
      unfold f
      rw [hs c b]
      have hprod : |Q b c * (w b - w c)| = Q b c * |w b - w c| := by
        rcases le_total 0 (w b - w c) with h3|h3
        · rw [abs_of_nonneg h3, abs_of_nonneg (mul_nonneg (hn b c) h3)]
        · rw [abs_of_nonpos h3, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hn b c) h3), mul_neg]
      rw [hprod]
      exact (mul_le_mul_of_nonneg_left h (hn b c)).trans_eq (by ring)
    _ = _ := by
      simp only [sum_add_distrib]
      rw [hf, sum_comm, hf, two_mul]

variable [DecidableEq I]
lemma form_gram (A : I → B → ℤ) (P : I → I → ℤ) (k : ℤ)
    (hg : ∀ i j, gram A i j = (if i = j then k-1 else 0) + 1 - P i j)
    (x y : I → ℤ) :
    form (gram A) x y = (k-1) * dot x y + (∑ i, x i) * (∑ j, y j) - form P x y := by
  unfold form dot
  simp only [hg, sub_mul, add_mul, one_mul, sum_sub_distrib, sum_add_distrib,
    ite_mul, zero_mul]
  simp only [sum_ite_eq, mem_univ, ite_true, ← mul_sum, ← sum_mul]
  simp only [mul_assoc, mul_sum, sum_mul, sum_sub_distrib]

def out (P : I → I → ℤ) (s : I → ℤ) (i : I) : ℤ := ∑ j, P i j * s i * (1 - s j)
def inn (P : I → I → ℤ) (s : I → ℤ) (i : I) : ℤ := ∑ j, P i j * s j * (1 - s i)

omit [DecidableEq I] in
lemma dif (P : I → I → ℤ) (s : I → ℤ) (i : I) :
    lap P s i = out P s i - inn P s i := by
  unfold lap out inn
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

omit [DecidableEq I] in
lemma equal_mass (P : I → I → ℤ) (s : I → ℤ) (hs : ∀ i j, P i j = P j i) :
    ∑ i, inn P s i = ∑ i, out P s i := by
  unfold inn out
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs i j]

omit [DecidableEq I] in
lemma out_zero (P : I → I → ℤ) (s : I → ℤ) (i : I) (h : s i = 0) :
    out P s i = 0 := by simp [out, h]

omit [DecidableEq I] in
lemma inn_zero (P : I → I → ℤ) (s : I → ℤ) (i : I) (h : s i = 1) :
    inn P s i = 0 := by simp [inn, h]

omit [DecidableEq I] in
lemma s_lap (P : I → I → ℤ) (s : I → ℤ) (hu : ∀ i, s i = 0 ∨ s i = 1) :
    dot s (lap P s) = ∑ i, out P s i := by
  refine sum_congr rfl fun i _ => ?_
  rw [dif]
  rcases hu i with hi|hi
  · simp [hi, out_zero P s i hi]
  · simp [hi, inn_zero P s i hi]

omit [DecidableEq I] in
lemma disj (P : I → I → ℤ) (s : I → ℤ) (hu : ∀ i, s i = 0 ∨ s i = 1) :
    dot (out P s) (inn P s) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rcases hu i with hi|hi
  · simp [out_zero P s i hi]
  · simp [inn_zero P s i hi]

omit [DecidableEq I] in
lemma lap_sq (P : I → I → ℤ) (s : I → ℤ) (hu : ∀ i, s i = 0 ∨ s i = 1) :
    dot (lap P s) (lap P s) = dot (out P s) (out P s) + dot (inn P s) (inn P s) := by
  unfold dot
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [dif]
  rcases hu i with hi|hi
  · simp [out_zero P s i hi]
  · simp [inn_zero P s i hi]

omit [DecidableEq I] in
lemma form_lap (P : I → I → ℤ) (s e : I → ℤ) (δ : ℤ)
    (hp : ∀ i, ∑ j, P i j = δ) (hs : ∀ i j, P i j = P j i) :
    form P s e = δ * dot s e - dot (lap P s) e := by
  unfold form dot
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [lap_eq P s δ hp]
  conv_lhs =>
    arg 2
    ext j
    rw [hs j i]
  rw [← sum_mul]
  ring

lemma lower (A : I → B → ℤ) (P : I → I → ℤ) (s : I → ℤ) (k : ℤ)
    (ha : ∀ i b, 0 ≤ A i b) (hr : ∀ i, ∑ b, A i b = k)
    (hg : ∀ i j, gram A i j = (if i = j then k-1 else 0) + 1 - P i j)
    (hp : ∀ i j, 0 ≤ P i j) (hs : ∀ i j, P i j = P j i)
    (hu : ∀ i, s i = 0 ∨ s i = 1) :
    2 * (k * (∑ i, out P s i) - (∑ i, out P s i)^2 +
      form P (out P s) (inn P s)) ≤ ∑ b, |push A (lap P s) b| := by
  have hn : ∀ i, 0 ≤ s i := fun i => by rcases hu i with h|h <;> omega
  have ht : ∀ i, 0 ≤ 1 - s i := fun i => by rcases hu i with h|h <;> omega
  have hx : ∀ i, 0 ≤ out P s i := fun i =>
    sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp i j) (hn i)) (ht j)
  have hy : ∀ i, 0 ≤ inn P s i := fun i =>
    sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp i j) (hn j)) (ht i)
  have hh (b : B) :
      push A (out P s) b + push A (inn P s) b -
        2 * (push A (out P s) b * push A (inn P s) b) ≤ |push A (lap P s) b| := by
    rw [show lap P s = fun i => out P s i - inn P s i from funext (dif P s), push_sub]
    exact int_bound _ _ (sum_nonneg fun i _ => mul_nonneg (hx i) (ha i b))
      (sum_nonneg fun i _ => mul_nonneg (hy i) (ha i b))
  have hl := sum_le_sum (s := univ) (fun b _ => hh b)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, mass_push A _ k hr, mass_push A _ k hr] at hl
  change _ + _ - 2 * dot (push A (out P s)) (push A (inn P s)) ≤ _ at hl
  rw [dot_push, form_gram A P k hg, disj P s hu, equal_mass P s hs] at hl
  exact le_trans (le_of_eq (by ring)) hl

lemma upper (A : I → B → ℤ) (P : I → I → ℤ) (Q : B → B → ℤ) (s : I → ℤ) (k δ : ℤ)
    (hg : ∀ i j, gram A i j = (if i = j then k-1 else 0) + 1 - P i j)
    (hp : ∀ i, ∑ j, P i j = δ) (hs : ∀ i j, P i j = P j i)
    (hq : ∀ b, ∑ c, Q b c = δ) (ht : ∀ b c, Q b c = Q c b)
    (hn : ∀ b c, 0 ≤ Q b c)
    (hc : ∀ i b, (∑ j, P j i * A j b) = ∑ c, Q b c * A i c)
    (hu : ∀ i, s i = 0 ∨ s i = 1) :
    (∑ b, |push A (lap P s) b|) ≤ 2 * ((k-1-δ) * (∑ i, out P s i) +
      dot (out P s) (out P s) + dot (inn P s) (inn P s)) := by
  have hh := funext (push_lap A P Q δ hp hq hc s)
  have hl := energy_le Q (push A s) hn ht
  have h0 : (∑ i, lap P s i) = 0 := by
    simp only [dif, sum_sub_distrib, equal_mass P s hs, sub_self]
  rw [← hh, dot_push, form_gram A P k hg, form_lap P s _ δ hp hs,
    h0, s_lap P s hu, lap_sq P s hu] at hl
  exact le_trans hl (le_of_eq (by ring))

omit [DecidableEq I] in
lemma correction (P : I → I → ℤ) (s : I → ℤ) (hs : ∀ i j, P i j = P j i)
    (hu : ∀ i, s i = 0 ∨ s i = 1) :
    (∑ i, ∑ j, P i j * s i * (1-s j) * (out P s i - 1) * (inn P s j - 1)) =
      form P (out P s) (inn P s) - dot (out P s) (out P s) -
      dot (inn P s) (inn P s) + ∑ i, out P s i := by
  let D := fun i j => P i j * s i * (1-s j)
  have hr (i : I) : ∑ j, D i j = out P s i := rfl
  have hc (j : I) : ∑ i, D i j = inn P s j := by
    unfold D inn
    exact sum_congr rfl fun i _ => by rw [hs i j]
  have hcross (i j : I) :
      D i j * (out P s i - 1) * (inn P s j - 1) =
      P i j * out P s i * inn P s j - D i j * out P s i - D i j * inn P s j + D i j := by
    unfold D
    rcases hu i with hi|hi
    · rw [hi, out_zero P s i hi]
      ring
    rcases hu j with hj|hj
    · rw [hi, hj]
      ring
    · rw [hi, hj, inn_zero P s j hj]
      ring
  have hcol : (∑ i, ∑ j, D i j * inn P s j) = dot (inn P s) (inn P s) := by
    rw [sum_comm]
    simp only [← sum_mul, hc, dot]
  have hrow : (∑ i, ∑ j, D i j * out P s i) = dot (out P s) (out P s) := by
    simp only [← sum_mul, hr, dot]
  change (∑ i, ∑ j, D i j * _ * _) = _
  simp only [hcross, sum_add_distrib, sum_sub_distrib, hcol, hrow, hr, form]

/-- An oriented crossing edge has tail in the shore s=1 and head outside.
Its two endpoint crossing degrees are out P s i and inn P s j. -/
theorem cut_inequality
    (A : I → B → ℤ) (P : I → I → ℤ) (Q : B → B → ℤ) (s : I → ℤ) (k δ : ℤ)
    (ha : ∀ i b, 0 ≤ A i b) (hr : ∀ i, ∑ b, A i b = k)
    (hg : ∀ i j, gram A i j = (if i = j then k-1 else 0) + 1 - P i j)
    (hp : ∀ i, ∑ j, P i j = δ) (hs : ∀ i j, P i j = P j i) (hm : ∀ i j, 0 ≤ P i j)
    (hq : ∀ b, ∑ c, Q b c = δ) (ht : ∀ b c, Q b c = Q c b) (hn : ∀ b c, 0 ≤ Q b c)
    (hc : ∀ i b, (∑ j, P j i * A j b) = ∑ c, Q b c * A i c)
    (hu : ∀ i, s i = 0 ∨ s i = 1) :
    (∑ i, ∑ j, P i j * s i * (1-s j) * (out P s i - 1) * (inn P s j - 1)) ≤
      (∑ i, out P s i) * ((∑ i, out P s i) - δ) := by
  rw [correction P s hs hu]
  have h := (lower A P s k ha hr hg hm hs hu).trans (upper A P Q s k δ hg hp hs hq ht hn hc hu)
  linarith only [h]

omit [DecidableEq I] in
lemma correction_nonneg (P : I → I → ℤ) (s : I → ℤ) (hs : ∀ i j, P i j = P j i)
    (hm : ∀ i j, 0 ≤ P i j) (hu : ∀ i, s i = 0 ∨ s i = 1) :
    0 ≤ (∑ i, ∑ j, P i j * s i * (1-s j) * (out P s i - 1) * (inn P s j - 1)) := by
  have hn : ∀ i, 0 ≤ s i := fun i => by rcases hu i with h|h <;> omega
  have ht : ∀ i, 0 ≤ 1 - s i := fun i => by rcases hu i with h|h <;> omega
  have hD (i j : I) : 0 ≤ P i j * s i * (1 - s j) :=
    mul_nonneg (mul_nonneg (hm i j) (hn i)) (ht j)
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  rcases (hD i j).eq_or_lt with he|he
  · rw [← he]
    simp
  have h1 : P i j * s i * (1 - s j) ≤ out P s i :=
    single_le_sum (f := fun t => P i t * s i * (1 - s t)) (fun t _ => hD i t) (mem_univ j)
  have h2 : P i j * s i * (1 - s j) ≤ inn P s j := by
    rw [hs i j]
    refine single_le_sum (f := fun t => P j t * s t * (1 - s j)) ?_ (mem_univ i)
    exact fun t _ => mul_nonneg (mul_nonneg (hm j t) (hn t)) (ht j)
  exact mul_nonneg (mul_nonneg he.le (by omega)) (by omega)

/-- Any positive cut in the leave has size at least its degree. -/
theorem cut_lower_bound
    (A : I → B → ℤ) (P : I → I → ℤ) (Q : B → B → ℤ) (s : I → ℤ) (k δ : ℤ)
    (ha : ∀ i b, 0 ≤ A i b) (hr : ∀ i, ∑ b, A i b = k)
    (hg : ∀ i j, gram A i j = (if i = j then k-1 else 0) + 1 - P i j)
    (hp : ∀ i, ∑ j, P i j = δ) (hs : ∀ i j, P i j = P j i) (hm : ∀ i j, 0 ≤ P i j)
    (hq : ∀ b, ∑ c, Q b c = δ) (ht : ∀ b c, Q b c = Q c b) (hn : ∀ b c, 0 ≤ Q b c)
    (hc : ∀ i b, (∑ j, P j i * A j b) = ∑ c, Q b c * A i c)
    (hu : ∀ i, s i = 0 ∨ s i = 1) (hd : 0 < ∑ i, out P s i) :
    δ ≤ ∑ i, out P s i := by
  have h := (correction_nonneg P s hs hm hu).trans
    (cut_inequality A P Q s k δ ha hr hg hp hs hm hq ht hn hc hu)
  by_contra hh
  exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg hd (by omega))

end Packing46.Cut
#print axioms Packing46.Cut.cut_inequality
#print axioms Packing46.Cut.cut_lower_bound
