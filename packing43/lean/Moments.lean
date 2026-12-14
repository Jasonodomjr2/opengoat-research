import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Jasonodomjr2 with ChatGPT.
   Shifted second moment for a family of 42 classes on n rows.
   a c i is 1 if row i belongs to class c and 0 otherwise. -/
namespace Packing43.Moments
open Finset

variable {n : ℕ}
abbrev Membership (n : ℕ) := Fin 42 → Fin n → ℤ

def leave (a : Membership n) (i j : Fin n) : ℤ :=
  1 + (if j = i then 6 else 0) - ∑ c, a c i * a c j

def deg (a : Membership n) (i : Fin n) : ℤ := ∑ j, leave a i j
def total (a : Membership n) : ℤ := ∑ i, deg a i
def weight (a : Membership n) (i : Fin n) : ℤ := deg a i + 2
def shifted (a : Membership n) (c : Fin 42) : ℤ :=
  (∑ i, a c i * weight a i) - 8

variable (a : Membership n)
  (binary : ∀ c i, a c i = 0 ∨ a c i = 1)
  (seven : ∀ i, ∑ c, a c i = 7)
  (sparse : ∀ i j, i ≠ j → ∑ c, a c i * a c j ≤ 1)

theorem symmetric (i j : Fin n) : leave a i j = leave a j i := by
  unfold leave
  simp only [eq_comm, mul_comm]

include binary seven sparse in
theorem nonnegative (i j : Fin n) : 0 ≤ leave a i j := by
  unfold leave
  by_cases hij : i = j
  · subst j
    have h : (∑ c, a c i * a c i) = ∑ c, a c i := by
      apply sum_congr rfl
      intro c _
      rcases binary c i with h|h <;> simp [h]
    rw [h,seven]
    norm_num
  · rw [ite_eq_right (Ne.symm hij)]
    have := sparse i j hij
    omega

include binary seven sparse in
theorem endpointBound (i j : Fin n) :
    leave a i j * (3 * deg a i + 3 * deg a j + 3) ≤
    leave a i j * (weight a i * weight a j) := by
  have pos := nonnegative a binary seven sparse
  by_cases h : leave a i j = 0
  · simp [h]
  have hp := pos i j
  have hi : leave a i j ≤ deg a i := single_le_sum
      (f := fun k => leave a i k) (fun k _ => pos i k) (mem_univ j)
  have hj : leave a j i ≤ deg a j := single_le_sum
      (f := fun k => leave a j k) (fun k _ => pos j k) (mem_univ i)
  rw [symmetric a j i] at hj
  apply mul_le_mul_of_nonneg_left _ hp
  unfold weight
  have h1 : 0 ≤ deg a i - 1 := by omega
  have h2 : 0 ≤ deg a j - 1 := by omega
  linarith [mul_nonneg h1 h2]

theorem linearTotal (f : Fin n → ℤ) :
    (∑ i, ∑ j, leave a i j * f i) = ∑ i, deg a i * f i := by
  simp only [deg, sum_mul]

theorem linearTotalRight (f : Fin n → ℤ) :
    (∑ i, ∑ j, leave a i j * f j) = ∑ i, deg a i * f i := by
  rw [sum_comm, ← linearTotal]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [symmetric a j i]

include binary seven sparse in
theorem leaveBound :
    6 * (∑ i, deg a i ^ 2) + 3 * total a ≤
    ∑ i, ∑ j, leave a i j * (weight a i * weight a j) := by
  have key : (∑ i, ∑ j, leave a i j * (3 * deg a i + 3 * deg a j + 3)) ≤
      ∑ i, ∑ j, leave a i j * (weight a i * weight a j) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => endpointBound a binary seven sparse i j
  simp only [mul_add, sum_add_distrib] at key
  rw [linearTotal, linearTotalRight, linearTotal a (fun _ => 3)] at key
  apply le_trans _ key
  unfold total
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => le_of_eq (by ring)


def raw (a : Membership n) (c : Fin 42) := ∑ i, a c i * weight a i

theorem weightsTotal : ∑ i, weight a i = total a + 2 * n := by
  simp [weight, total, sum_add_distrib, mul_comm]

include seven in
theorem rawTotal : (∑ c, raw a c) = 7 * (total a + 2 * n) := by
  unfold raw
  rw [sum_comm, ← weightsTotal a, mul_sum]
  exact sum_congr rfl fun i _ => by rw [← sum_mul, seven]

include seven in
theorem shiftedTotal : (∑ c, shifted a c) = 7 * total a + 14 * n - 336 := by
  change (∑ c, (raw a c - 8)) = _
  rw [sum_sub_distrib, rawTotal a seven]
  simp only [sum_const, card_fin, nsmul_eq_mul]
  ring

theorem rawSquares : (∑ c, raw a c ^ 2) =
    ∑ i, ∑ j, (∑ c, a c i * a c j) * (weight a i * weight a j) := by
  have step : ∀ c, raw a c ^ 2 =
      ∑ i, ∑ j, a c i * a c j * (weight a i * weight a j) := by
    intro c
    unfold raw
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [step]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [sum_mul]

theorem quadraticIdentity :
    (∑ c, raw a c ^ 2) + (∑ i, ∑ j, leave a i j * (weight a i * weight a j)) =
    (total a + 2 * n)^2 + 6 * ∑ i, weight a i ^ 2 := by
  rw [rawSquares, ← sum_add_distrib, ← weightsTotal, sq, sum_mul, mul_sum,
      ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [← sum_add_distrib, mul_sum]
  have step : ∀ j, (∑ c, a c i * a c j) * (weight a i * weight a j)
      + leave a i j * (weight a i * weight a j) =
        weight a i * weight a j + (if j = i then 6 * weight a i ^ 2 else 0) := by
    intro j
    unfold leave
    by_cases h : j = i
    · subst j
      simp only [ite_true]
      ring
    · simp only [h, ite_false]
      ring
  simp_rw [step]
  rw [sum_add_distrib]
  simp

theorem weightSquares :
    (∑ i, weight a i ^ 2) = (∑ i, deg a i ^ 2) + 4 * total a + 4 * n := by
  have expand (i : Fin n) : weight a i ^ 2 = deg a i ^ 2 + 4 * deg a i + 4 := by
    unfold weight
    ring
  simp_rw [expand]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  simp [total, mul_comm]

include binary seven sparse in
theorem shiftedSquares :
    (∑ c, shifted a c ^ 2) ≤ total a ^ 2 + (4 * (n : ℤ) - 91) * total a +
      4 * ((n : ℤ)^2 - 50 * n + 672) := by
  have expand (c : Fin 42) : shifted a c ^ 2 = raw a c ^ 2 - 16 * raw a c + 64 := by
    change (raw a c - 8)^2 = _
    ring
  simp_rw [expand]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, rawTotal a seven, sum_const,
      card_fin, nsmul_eq_mul]
  have h := quadraticIdentity a
  rw [weightSquares] at h
  norm_num
  linarith [leaveBound a binary seven sparse]

end Packing43.Moments
#print axioms Packing43.Moments.shiftedTotal
#print axioms Packing43.Moments.shiftedSquares

namespace Packing43.Moments
open Finset

/- On the 23-row range for Lemma A at most four shifted values can
be at least ten. The argument uses a centered square on all 42 classes. -/
theorem highClasses (a : Membership 23)
    (binary : ∀ c i, a c i = 0 ∨ a c i = 1)
    (seven : ∀ i, ∑ c, a c i = 7)
    (sparse : ∀ i j, i ≠ j → ∑ c, a c i * a c j ≤ 1)
    (small : total a ≤ 22) :
    (univ.filter fun c => 10 ≤ shifted a c).card ≤ 4 := by
  by_contra bad
  have hT : 5 ≤ (univ.filter fun c => 10 ≤ shifted a c).card := by omega
  obtain ⟨T, sub, sz⟩ := exists_subset_card_eq hT
  let b := 7 * total a - 64
  let cost (c : Fin 42) := (37 * shifted a c - b)^2
  have low : 5 * (370 - b)^2 ≤ ∑ c, cost c := by
    calc
      _ = ∑ _c ∈ T, (370 - b)^2 := by rw [sum_const, sz, nsmul_eq_mul]; norm_num
      _ ≤ ∑ c ∈ T, cost c := by
        refine sum_le_sum ?_
        intro c hc
        have h : 10 ≤ shifted a c := (mem_filter.mp (sub hc)).2
        unfold cost
        exact pow_le_pow_left₀ (by unfold b; omega) (by omega) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _ => sq_nonneg _)
  have expansion : ∑ c, cost c =
      1369 * (∑ c, shifted a c ^ 2) - 74*b * (∑ c, shifted a c) + 42*b^2 := by
    have e (c : Fin 42) : cost c = 1369 * shifted a c ^ 2 - 74*b * shifted a c + b^2 := by
      unfold cost
      ring
    simp_rw [e]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    norm_num
  rw [expansion, shiftedTotal a seven] at low
  have upper := shiftedSquares a binary seven sparse
  unfold b at low
  norm_num at low upper
  linarith [sq_nonneg (total a - 22)]

/- In the range on page 7 the integrality of the shifted values gives
a sharper obstruction than ordinary real-valued minimization. -/
theorem highClasses28 (a : Membership 23)
    (binary : ∀ c i, a c i = 0 ∨ a c i = 1)
    (seven : ∀ i, ∑ c, a c i = 7)
    (sparse : ∀ i j, i ≠ j → ∑ c, a c i * a c j ≤ 1)
    (lo : 24 ≤ total a) (hi : total a ≤ 28) :
    (univ.filter fun c => 10 ≤ shifted a c).card ≤ 5 := by
  let cost (c : Fin 42) := (shifted a c - 3) * (shifted a c - 4)
  have ps (c : Fin 42) : 0 ≤ cost c := by
    unfold cost
    by_cases h : shifted a c ≤ 3
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  by_contra bad
  have hT : 6 ≤ (univ.filter fun c => 10 ≤ shifted a c).card := by omega
  obtain ⟨T, sub, sz⟩ := exists_subset_card_eq hT
  have lower : 252 ≤ ∑ c, cost c := by
    calc
      _ = ∑ _c ∈ T, (42 : ℤ) := by rw [sum_const, sz, nsmul_eq_mul]; norm_num
      _ ≤ ∑ c ∈ T, cost c := by
        refine sum_le_sum ?_
        intro c hc
        have h : 10 ≤ shifted a c := (mem_filter.mp (sub hc)).2
        unfold cost
        nlinarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _ => ps i)
  have e (c : Fin 42) : cost c = shifted a c ^ 2 - 7 * shifted a c + 12 := by
    unfold cost
    ring
  simp_rw [e] at lower
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, shiftedTotal a seven] at lower
  have upper := shiftedSquares a binary seven sparse
  norm_num at lower upper
  linarith [mul_nonneg (show 0 ≤ total a - 24 by omega) (show 0 ≤ 28 - total a by omega)]

end Packing43.Moments
#print axioms Packing43.Moments.highClasses
#print axioms Packing43.Moments.highClasses28

namespace Packing43.Moments
open Finset

abbrev Table := Membership 23
def size {n : ℕ} (a : Membership n) (c : Fin 42) := ∑ i, a c i
def incidences {n : ℕ} (a : Membership n) (c : Fin 42) := ∑ i, a c i * deg a i
def deficit {n : ℕ} (a : Membership n) (c : Fin 42) := 4 - size a c
def five {n : ℕ} (a : Membership n) (c : Fin 42) : ℤ := if size a c = 5 then 1 else 0
def column (col : Fin 42 → Fin 7) (j : Fin 7) := univ.filter fun c => col c = j

variable (a : Table)
  (binary : ∀ c i, a c i = 0 ∨ a c i = 1)
  (seven : ∀ i, ∑ c, a c i = 7)
  (sparse : ∀ i j, i ≠ j → ∑ c, a c i * a c j ≤ 1)

theorem sumColumns (col : Fin 42 → Fin 7) (f : Fin 42 → ℤ) :
    (∑ j, ∑ c ∈ column col j, f c) = ∑ c, f c := by
  simp only [column,sum_filter]
  rw [sum_comm]
  simp

theorem sizeSquares : (∑ c, size a c ^ 2) = 667 - total a := by
  have t : ∀ i j, (∑ c, a c i * a c j) =
      1 + (if j = i then 6 else 0) - leave a i j := by
    intro i j
    unfold leave
    ring
  have e (c : Fin 42) : size a c ^ 2 = ∑ i, ∑ j, a c i * a c j := by
    unfold size
    rw [sq,sum_mul]
    simp only [mul_sum]
  have s (i : Fin 23) : (∑ c, ∑ j, a c i * a c j) = 29 - deg a i := by
    rw [sum_comm]
    simp_rw [t]
    rw [sum_sub_distrib,sum_add_distrib]
    norm_num [deg]
  simp_rw [e]
  rw [sum_comm]
  simp_rw [s]
  rw [sum_sub_distrib]
  norm_num [total]

include seven in
theorem deficitSquares : (∑ c, deficit a c ^ 2) = 51 - total a := by
  have count : ∑ c, size a c = 161 := by
    unfold size
    rw [sum_comm]
    norm_num [seven]
  have e (c : Fin 42) : deficit a c ^ 2 = 16 - 8 * size a c + size a c ^ 2 := by
    unfold deficit
    ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, count, sizeSquares]
  norm_num
  ring

section
theorem shiftedIdentity {n : ℕ} (a : Membership n) (c : Fin 42) :
    shifted a c = incidences a c - 2 * deficit a c := by
  unfold shifted weight incidences deficit size
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  ring

theorem incidenceNonneg {n : ℕ} (a : Membership n)
    (binary : ∀ c i, a c i = 0 ∨ a c i = 1)
    (seven : ∀ i, ∑ c, a c i = 7)
    (sparse : ∀ i j, i ≠ j → ∑ c, a c i * a c j ≤ 1) (c : Fin 42) : 0 ≤ incidences a c := by
  refine sum_nonneg fun i _ => mul_nonneg ?_ ?_
  · rcases binary c i with h|h <;> omega
  · exact sum_nonneg fun j _ => nonnegative a binary seven sparse i j

end

theorem nonnegativeSquares (C : Finset (Fin 42)) (v : Fin 42 → ℤ)
    (pos : ∀ c ∈ C, 0 ≤ v c) : (∑ c ∈ C, v c ^ 2) ≤ (∑ c ∈ C, v c)^2 := by
  rw [sq, sum_mul]
  refine sum_le_sum ?_
  intro c hc
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum pos hc) (pos c hc)

include binary seven sparse in
theorem columnBound
    (cap : ∀ c, size a c ≤ 5)
    (large : ∀ c, size a c = 5 → 8 ≤ incidences a c)
    (small : total a ≤ 22)
    (C : Finset (Fin 42)) (six : C.card = 6)
    (cover : ∀ i, ∑ c ∈ C, a c i = 1) :
    (∑ c ∈ C, deficit a c ^ 2) ≤ 1 + 5 * (∑ c ∈ C, five a c) := by
  have sd : (∑ c ∈ C, deficit a c) = 1 := by
    unfold deficit size
    rw [sum_sub_distrib,sum_comm (s:=C) (t:=univ)]
    norm_num [cover,six]
  have st : (∑ c ∈ C, incidences a c) = total a := by
    unfold incidences total
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← sum_mul,cover,one_mul]
  have f : 8 * (∑ c ∈ C, five a c) ≤ total a := by
    rw [mul_sum, ← st]
    refine sum_le_sum ?_
    intro c _
    unfold five
    split
    · rw [mul_one]
      exact large c (by assumption)
    · rw [mul_zero]
      exact incidenceNonneg a binary seven sparse c
  have upper : (∑ c ∈ C, five a c) ≤ 2 := by omega
  have lower : 0 ≤ ∑ c ∈ C, five a c := by
    refine sum_nonneg fun c _ => ?_
    unfold five
    split <;> omega
  let v := fun c => deficit a c + five a c
  have sqB := nonnegativeSquares C v (by
    intro c _
    have := cap c
    unfold v deficit five
    split <;> omega)
  have eq (c : Fin 42) : deficit a c ^ 2 = v c ^ 2 + five a c := by
    unfold v deficit five
    by_cases h : size a c = 5
    · norm_num [h]
    · simp [h]
  have vSum : (∑ c ∈ C, v c) = 1 + ∑ c ∈ C, five a c := by
    unfold v
    rw [sum_add_distrib,sd]
  rw [vSum] at sqB
  simp_rw [eq]
  rw [sum_add_distrib]
  nlinarith


/- Lemma A's reduction to the classes used as search roots.
For an actual array each column partitions the rows and has six symbols.
A class of size at least six has size exactly six, since its members
must use different symbols in every other column. -/
include binary seven sparse in
theorem classDichotomy
    (col : Fin 42 → Fin 7)
    (width : ∀ j, (column col j).card = 6)
    (cover : ∀ j i, ∑ c ∈ column col j, a c i = 1)
    (small : total a ≤ 22) :
    (∃ c, 6 ≤ size a c) ∨ (∃ c, size a c = 5 ∧ incidences a c ≤ 7) := by
  by_contra h
  have cap : ∀ c, size a c ≤ 5 := by
    intro c
    by_contra hc
    exact h (.inl ⟨c, by omega⟩)
  have large : ∀ c, size a c = 5 → 8 ≤ incidences a c := by
    intro c hc
    by_contra bad
    exact h (.inr ⟨c,hc,by omega⟩)
  have high := highClasses a binary seven sparse small
  have number : (∑ c, five a c) ≤ 4 := by
    let H := univ.filter (fun c => 10 ≤ shifted a c)
    have low : (∑ c, five a c) ≤ ∑ c : Fin 42, (if c ∈ H then (1 : ℤ) else 0) := by
      refine sum_le_sum ?_
      intro c _
      unfold five
      by_cases eq : size a c = 5
      · have big := large c eq
        have inside : c ∈ H := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [shiftedIdentity]
          unfold deficit
          omega
        simp [eq,inside]
      · simp only [eq,ite_false]
        split <;> omega
    rw [sum_ite_mem _ _ (fun _ => (1 : ℤ)), univ_inter, sum_const, nsmul_eq_mul, mul_one] at low
    change H.card ≤ 4 at high
    omega
  have bound : (∑ j, ∑ c ∈ column col j, deficit a c ^ 2) ≤
      ∑ j, (1 + 5 * (∑ c ∈ column col j, five a c)) :=
    sum_le_sum fun j _ => columnBound a binary seven sparse cap large small
      _ (width j) (cover j)
  rw [sumColumns col (fun c => deficit a c ^ 2), deficitSquares a seven, sum_add_distrib,
      ← mul_sum, sumColumns, sum_const, card_fin, nsmul_eq_mul, mul_one] at bound
  omega

end Packing43.Moments
#print axioms Packing43.Moments.classDichotomy

namespace Packing43.Moments
open Finset
variable (a : Membership 24)
  (binary : ∀ c i, a c i = 0 ∨ a c i = 1)
  (seven : ∀ i, ∑ c, a c i = 7)
  (sparse : ∀ i j, i ≠ j → ∑ c, a c i * a c j ≤ 1)

theorem sizeSquares24 : (∑ c, size a c ^ 2) = 720 - total a := by
  have t : ∀ i j, (∑ c, a c i * a c j) =
      1 + (if j = i then 6 else 0) - leave a i j := by
    intro i j
    unfold leave
    ring
  have e (c : Fin 42) : size a c ^ 2 = ∑ i, ∑ j, a c i * a c j := by
    unfold size
    rw [sq,sum_mul]
    simp only [mul_sum]
  have s (i : Fin 24) : (∑ c, ∑ j, a c i * a c j) = 30 - deg a i := by
    rw [sum_comm]
    simp_rw [t]
    rw [sum_sub_distrib,sum_add_distrib]
    norm_num [deg]
  simp_rw [e]
  rw [sum_comm]
  simp_rw [s]
  rw [sum_sub_distrib]
  norm_num [total]

include seven in
theorem deficitSquares24 : (∑ c, deficit a c ^ 2) = 48 - total a := by
  have count : ∑ c, size a c = 168 := by
    unfold size
    rw [sum_comm]
    norm_num [seven]
  have e (c : Fin 42) : deficit a c ^ 2 = 16 - 8 * size a c + size a c ^ 2 := by
    unfold deficit
    ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, count, sizeSquares24]
  norm_num
  ring

include binary seven sparse in
theorem column24
    (cap : ∀ c, size a c ≤ 5)
    (large : ∀ c, size a c = 5 → 8 ≤ incidences a c)
    (small : total a ≤ 30)
    (C : Finset (Fin 42)) (six : C.card = 6)
    (cover : ∀ i, ∑ c ∈ C, a c i = 1) :
    450 * (∑ c ∈ C, deficit a c ^ 2) ≤ 36 * (∑ c ∈ C, shifted a c ^ 2) - 6 * total a ^ 2 := by
  have sd : (∑ c ∈ C, deficit a c) = 0 := by
    unfold deficit size
    rw [sum_sub_distrib,sum_comm (s:=C) (t:=univ)]
    norm_num [cover,six]
  have st : (∑ c ∈ C, incidences a c) = total a := by
    unfold incidences total
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← sum_mul,cover,one_mul]
  have f : 8 * (∑ c ∈ C, five a c) ≤ total a := by
    rw [mul_sum, ← st]
    refine sum_le_sum ?_
    intro c _
    unfold five
    split
    · rw [mul_one]
      exact large c (by assumption)
    · rw [mul_zero]
      exact incidenceNonneg a binary seven sparse c
  have upper : (∑ c ∈ C, five a c) ≤ 3 := by omega
  have lower : 0 ≤ ∑ c ∈ C, five a c := by
    refine sum_nonneg fun c _ => ?_
    unfold five
    split <;> omega
  let v := fun c => deficit a c + five a c
  have sqB := nonnegativeSquares C v (by
    intro c _
    have := cap c
    unfold v deficit five
    split <;> omega)
  have eq (c : Fin 42) : deficit a c ^ 2 = v c ^ 2 + five a c := by
    unfold v deficit five
    by_cases h : size a c = 5
    · norm_num [h]
    · simp [h]
  have vSum : (∑ c ∈ C, v c) = 0 + ∑ c ∈ C, five a c := by
    unfold v
    rw [sum_add_distrib,sd]
  rw [vSum] at sqB
  simp_rw [eq]
  rw [sum_add_distrib]
  let b := ∑ c ∈ C, five a c
  have sz : (∑ c ∈ C, shifted a c) = total a := by
    simp_rw [shiftedIdentity]
    rw [sum_sub_distrib,← mul_sum,st,sd]
    ring
  have deviation (u : ℤ) (hu : 0 ≤ u) :
      b * (30+u)^2 ≤ 36 * (∑ c ∈ C, shifted a c ^ 2) - 6 * total a ^ 2 + 6 * u^2 := by
    have p : b * (30+u)^2 ≤ ∑ c ∈ C, (6 * shifted a c - total a + u)^2 := by
      unfold b
      rw [sum_mul]
      refine sum_le_sum ?_
      intro c _
      unfold five
      by_cases h : size a c = 5
      · rw [ite_eq_left h, one_mul, shiftedIdentity]
        have := large c h
        unfold deficit
        exact pow_le_pow_left₀ (by omega) (by omega) 2
      · rw [ite_eq_right h, zero_mul]
        exact sq_nonneg _
    have expand (c : Fin 42) :
        (6 * shifted a c - total a + u)^2 =
          36 * shifted a c ^ 2 + 12 * (u - total a) * shifted a c + (u - total a)^2 := by ring
    simp_rw [expand] at p
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sz,
        sum_const, six, nsmul_eq_mul] at p
    norm_num at p
    linarith
  change b ≤ 3 at upper
  change 0 ≤ b at lower
  change (∑ c ∈ C, v c ^ 2) ≤ (0+b)^2 at sqB
  change 450 * ((∑ c ∈ C, v c ^ 2) + b) ≤ _
  have cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases cases with h|h|h|h
  · have := deviation 0 (by decide)
    rw [h] at this sqB ⊢
    linarith
  · have := deviation 6 (by decide)
    rw [h] at this sqB ⊢
    linarith
  · have := deviation 15 (by decide)
    rw [h] at this sqB ⊢
    linarith
  · have := deviation 30 (by decide)
    rw [h] at this sqB ⊢
    linarith

/- This 24-row reduction does not use the 23-row computation. -/
include binary seven sparse in
theorem classDichotomy24
    (col : Fin 42 → Fin 7)
    (width : ∀ j, (column col j).card = 6)
    (cover : ∀ j i, ∑ c ∈ column col j, a c i = 1)
    (small : total a ≤ 30) :
    (∃ c, 6 ≤ size a c) ∨ (∃ c, size a c = 5 ∧ incidences a c ≤ 7) := by
  by_contra h
  have cap : ∀ c, size a c ≤ 5 := by
    intro c
    by_contra hc
    exact h (.inl ⟨c, by omega⟩)
  have large : ∀ c, size a c = 5 → 8 ≤ incidences a c := by
    intro c hc
    by_contra bad
    exact h (.inr ⟨c,hc,by omega⟩)
  have bound : (∑ j, 450 * (∑ c ∈ column col j, deficit a c ^ 2)) ≤
      ∑ j, (36 * (∑ c ∈ column col j, shifted a c ^ 2) - 6 * total a ^ 2) :=
    sum_le_sum fun j _ => column24 a binary seven sparse cap large small
      _ (width j) (cover j)
  rw [← mul_sum, sumColumns col (fun c => deficit a c ^ 2), deficitSquares24 a seven,
      sum_sub_distrib, ← mul_sum, sumColumns col (fun c => shifted a c ^ 2),
      sum_const, card_fin, nsmul_eq_mul] at bound
  have upper := shiftedSquares a binary seven sparse
  norm_num at upper bound
  linarith [sq_nonneg (total a - 30)]

end Packing43.Moments
#print axioms Packing43.Moments.classDichotomy24
