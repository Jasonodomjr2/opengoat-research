import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

/-!
One projection of a single fixed UniformTemplate suffices for three-coloring.
Private draft for OpenGoat task 31fe8bfec27b. No posting or submission.
Lean 4.36.0; mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

The exact task definitions are embedded below. The main theorems are
Projection.reduction and Projection.single_projection_decides_threeCol.
The latter ASSUMES the single projection instance; it does not prove it.
Polynomial machine-runtime and NP-completeness are NOT formalized here.

Credit: powerpratik and others flagged the bottleneck; willakone gave the
two-projection observation. Helpers from hbdaniels via upstream L_lib_25496,
Git blob e667a2dd7e426cfa51a4614d722f51c456f306ac. See accompanying credit note.
-/

/- ===== PEqualNP/Defs/UniformTemplate.lean ===== -/
/-!
  The run of a uniform template (notes/strat-eq/contest/uniform-template.md, with the second
  reader's fixings): graphs nonempty, labelled 0..n-1 in order; the clock is the written number of
  rules times n^r rounds; the answer is yes iff the last rule holds of every r-tuple after the last
  round. An r-tuple over n vertices is a number t < n^r (variable a is base-n digit a-1); a relation
  is a bitmask over the n^r tuples; a graph on n vertices is a mask over the pairs u < v, bit
  `pairIdx u v`, so every labelled graph is one mask m < 2^(n(n-1)/2). `rightTo N r T` compares
  T's answer with three-colourability on every graph with 1..N vertices; it is a Bool closed by
  kernel evaluation. `WellFormed r ordered T` is the grammar: variables 1..r, AND/OR/NOT/EXISTS
  of earlier rules, PREV of any rule, the order only when `ordered`, a nonempty list.
-/

namespace PEqualNP.UniformTemplate

inductive Rule where
  | E (a b : Nat)        -- E(x_a, x_b)
  | eq (a b : Nat)       -- x_a = x_b
  | lt (a b : Nat)       -- x_a < x_b   (ordered templates only)
  | and (i k : Nat)      -- W_i AND W_k  (i, k earlier rules of this round, 1-based)
  | or (i k : Nat)       -- W_i OR W_k
  | ex (a i : Nat)       -- EXISTS x_a W_i
  | not (i : Nat)        -- NOT W_i
  | prev (i : Nat)       -- W_i at the end of the previous round (empty before round one)

/-- digit a (1-based) of tuple t in base n -/
def dig (n t a : Nat) : Nat := (t / n ^ (a - 1)) % n

/-- tuple t with digit a replaced by v -/
def setDig (n t a v : Nat) : Nat := t - dig n t a * n ^ (a - 1) + v * n ^ (a - 1)

def pairIdx (u v : Nat) : Nat :=
  let lo := min u v; let hi := max u v; hi * (hi - 1) / 2 + lo

/-- adjacency of the graph with pair mask m (loopless, symmetric by construction) -/
def adj (m u v : Nat) : Bool := u != v && Nat.testBit m (pairIdx u v)

/-- the bitmask of tuples t < N satisfying p -/
def maskOf (N : Nat) (p : Nat → Bool) : Nat :=
  (List.range N).foldl (fun acc t => if p t then acc ||| (1 <<< t) else acc) 0

def getRel (l : List Nat) (i : Nat) : Nat := l.getD (i - 1) 0

/-- one rule, from this round's earlier relations `cur` and the previous round's `prv` -/
def evalRule (n r m : Nat) (prv cur : List Nat) : Rule → Nat
  | .E a b => maskOf (n ^ r) fun t => adj m (dig n t a) (dig n t b)
  | .eq a b => maskOf (n ^ r) fun t => dig n t a == dig n t b
  | .lt a b => maskOf (n ^ r) fun t => decide (dig n t a < dig n t b)
  | .and i k => getRel cur i &&& getRel cur k
  | .or i k => getRel cur i ||| getRel cur k
  | .not i => (2 ^ (n ^ r) - 1) ^^^ getRel cur i
  | .ex a i => let w := getRel cur i
      maskOf (n ^ r) fun t => (List.range n).any fun v => Nat.testBit w (setDig n t a v)
  | .prev i => getRel prv i

/-- one round: the rules in order, each seeing the earlier ones of this round -/
def round (n r m : Nat) (rules : List Rule) (prv : List Nat) : List Nat :=
  rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) []

def iter (n r m : Nat) (rules : List Rule) : Nat → List Nat → List Nat
  | 0, s => s
  | k + 1, s => iter n r m rules k (round n r m rules s)

/-- the template's answer on the graph with pair mask m on n vertices (the plain run) -/
def answer (n r m : Nat) (rules : List Rule) : Bool :=
  let s := iter n r m rules (rules.length * n ^ r) (rules.map fun _ => 0)
  getRel s rules.length == 2 ^ (n ^ r) - 1

/-- well formed at width r: variables in 1..r, AND/OR/NOT/EXISTS read earlier rules, PREV any rule;
    `ordered = false` forbids the order -/
def wfAux (r d : Nat) (ordered : Bool) : Nat → List Rule → Bool
  | _, [] => true
  | j, rl :: rest =>
    let v (a : Nat) := decide (1 ≤ a ∧ a ≤ r)
    let e (i : Nat) := decide (1 ≤ i ∧ i ≤ j)
    (match rl with
      | .E a b => v a && v b
      | .eq a b => v a && v b
      | .lt a b => ordered && v a && v b
      | .and i k => e i && e k
      | .or i k => e i && e k
      | .not i => e i
      | .ex a i => v a && e i
      | .prev i => decide (1 ≤ i ∧ i ≤ d)) && wfAux r d ordered (j + 1) rest

def WellFormed (r : Nat) (ordered : Bool) (rules : List Rule) : Bool :=
  !rules.isEmpty && wfAux r rules.length ordered 0 rules

/-- three-colourability of the graph with pair mask m, by all 3^n colourings -/
def threeCol (n m : Nat) : Bool :=
  (List.range (3 ^ n)).any fun c =>
    (List.range n).all fun u => (List.range n).all fun v =>
      !(adj m u v && dig 3 c (u + 1) == dig 3 c (v + 1))

/-- right on every graph with 1..N vertices  -/
def rightTo (N r : Nat) (rules : List Rule) : Bool :=
  (List.range N).all fun k => let n := k + 1
    (List.range (2 ^ (n * (n - 1) / 2))).all fun m => answer n r m rules == threeCol n m

-- sanity: NOT is real at two vertices (no edge: yes; one edge: no)
example : answer 2 2 0 [.E 1 2, .not 1] = true := by decide
example : answer 2 2 1 [.E 1 2, .not 1] = false := by decide
-- sanity: the grammar
example : WellFormed 1 false [.eq 1 2] = false ∧ WellFormed 2 false [.lt 1 2] = false ∧
    WellFormed 2 true [.lt 1 2] = true ∧ WellFormed 2 false [.and 1 1] = false ∧
    WellFormed 2 false [] = false := by decide

end PEqualNP.UniformTemplate

/- ===== UpstreamHelpers.lean ===== -/

/- Helpers reused from hbdaniels, via open-goat/pequalnp-proofs
   L_lib_25496.lean, blob e667a2dd7e426cfa51a4614d722f51c456f306ac. -/
namespace Projection
open PEqualNP.UniformTemplate

lemma maskOf_testBit (N : ℕ) (p : ℕ → Bool) (i : ℕ) :
    (maskOf N p).testBit i = (decide (i < N) && p i) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · rw [if_pos hp, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h : N = i
      · subst h; simp [hp]
      · have : (i < N + 1) ↔ (i < N) := by omega
        simp [h, this]
    · rw [if_neg hp, ih]
      by_cases h : N = i
      · subst h; simp [hp]
      · have : (i < N + 1) ↔ (i < N) := by omega
        simp [this]

def T (h : ℕ) : ℕ := h * (h - 1) / 2

lemma T_succ (h : ℕ) : T (h + 1) = T h + h := by
  unfold T
  have : (h + 1) * (h + 1 - 1) = h * (h - 1) + h * 2 := by
    cases h with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [this, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

lemma T_mono : Monotone T :=
  monotone_nat_of_le_succ (fun n => by rw [T_succ]; omega)

lemma T_inj (h l h' l' : ℕ) (a : l < h) (b : l' < h') (e : T h + l = T h' + l') :
    h = h' ∧ l = l' := by
  rcases lt_trichotomy h h' with c | c | c
  · have := T_mono (Nat.succ_le_of_lt c)
    rw [Nat.succ_eq_add_one, T_succ] at this
    omega
  · subst c; omega
  · have := T_mono (Nat.succ_le_of_lt c)
    rw [Nat.succ_eq_add_one, T_succ] at this
    omega

lemma exists_mask (n : ℕ) (A : ℕ → ℕ → Bool) (hs : ∀ u v, A u v = A v u)
    (hl : ∀ u, A u u = false) :
    ∃ m, m < 2 ^ (n * (n - 1) / 2) ∧ ∀ u v, u < n → v < n → adj m u v = A u v := by
  classical
  let p : ℕ → Bool := fun i => decide (∃ lo hi, lo < hi ∧ hi < n ∧ T hi + lo = i ∧ A lo hi = true)
  refine ⟨maskOf (T n) p, ?_, ?_⟩
  · change _ < 2 ^ (T n)
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [maskOf_testBit]
    have : ¬ i < T n := by omega
    simp [this]
  · intro u v hu hv
    unfold adj
    by_cases huv : u = v
    · subst huv; simp [hl]
    have key : ∀ lo hi, lo < hi → hi < n → (maskOf (T n) p).testBit (T hi + lo) = A lo hi := by
      intro lo hi h1 h2
      rw [maskOf_testBit]
      have h3 : T hi + lo < T n := by
        have := T_mono (Nat.succ_le_of_lt h2)
        rw [Nat.succ_eq_add_one, T_succ] at this
        omega
      rw [decide_eq_true h3, Bool.true_and, Bool.eq_iff_iff]
      simp only [p, decide_eq_true_eq]
      constructor
      · rintro ⟨lo', hi', a, _, e, hA⟩
        obtain ⟨rfl, rfl⟩ := T_inj _ _ _ _ a h1 e
        exact hA
      · intro hA
        exact ⟨lo, hi, h1, h2, rfl, hA⟩
    have hne : (u != v) = true := by simpa using huv
    rw [hne, Bool.true_and]
    change (maskOf (T n) p).testBit (T (max u v) + min u v) = A u v
    rcases Nat.lt_or_ge u v with h | h
    · rw [max_eq_right h.le, min_eq_left h.le]
      exact key u v h hv
    · have h' : v < u := by omega
      rw [max_eq_left h'.le, min_eq_right h'.le, hs]
      exact key v u h' hu

lemma threeCol_iff (n m : ℕ) :
    threeCol n m = true ↔ ∃ χ : Fin n → Fin 3, ∀ u v : Fin n, adj m u v = true → χ u ≠ χ v := by
  unfold threeCol
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, h⟩
    rw [List.mem_range] at hc
    refine ⟨finFunctionFinEquiv.symm ⟨c, hc⟩, ?_⟩
    intro u v huv e
    rw [List.all_eq_true] at h
    have h1 := h u.val (List.mem_range.2 u.isLt)
    rw [List.all_eq_true] at h1
    have h2 := h1 v.val (List.mem_range.2 v.isLt)
    have e' : dig 3 c (u.val + 1) = dig 3 c (v.val + 1) := congrArg Fin.val e
    simp [huv, e'] at h2
  · rintro ⟨χ, h⟩
    refine ⟨(finFunctionFinEquiv χ).val, List.mem_range.2 (finFunctionFinEquiv χ).isLt, ?_⟩
    have hd : ∀ u : Fin n, dig 3 (finFunctionFinEquiv χ).val (u.val + 1) = (χ u).val := by
      intro u
      have := congrFun (finFunctionFinEquiv.symm_apply_apply χ) u
      exact congrArg Fin.val this
    rw [List.all_eq_true]
    intro u hu
    rw [List.all_eq_true]
    intro v hv
    rw [List.mem_range] at hu hv
    have h1 := hd ⟨u, hu⟩
    have h2 := hd ⟨v, hv⟩
    simp only at h1 h2
    rw [h1, h2]
    cases ha : adj m u v with
    | false => simp
    | true =>
      have := h ⟨u, hu⟩ ⟨v, hv⟩ ha
      have hv' : (χ ⟨u, hu⟩).val ≠ (χ ⟨v, hv⟩).val := fun e => this (Fin.ext e)
      simp [hv']

def tup (n r t : ℕ) (h : t < n ^ r) : Fin r → Fin n := finFunctionFinEquiv.symm ⟨t, h⟩

lemma dig_tup (n r t : ℕ) (h : t < n ^ r) (a : ℕ) (ha : a - 1 < r) :
    dig n t a = (tup n r t h ⟨a - 1, ha⟩).val := rfl

lemma setDig_tup (n r t : ℕ) (h : t < n ^ r) (a : ℕ) (ha : a - 1 < r) (v : Fin n) :
    setDig n t a v.val =
      (finFunctionFinEquiv (Function.update (tup n r t h) ⟨a - 1, ha⟩ v)).val := by
  have ht : (finFunctionFinEquiv (tup n r t h)).val = t := by
    unfold tup; rw [Equiv.apply_symm_apply]
  have key : ∀ f : Fin r → Fin n, (finFunctionFinEquiv f).val =
      (∑ i ∈ Finset.univ.erase (⟨a - 1, ha⟩ : Fin r), (f i).val * n ^ i.val)
        + (f ⟨a - 1, ha⟩).val * n ^ (a - 1) := by
    intro f
    rw [finFunctionFinEquiv_apply]
    exact (Finset.sum_erase_add Finset.univ (fun i : Fin r => (f i).val * n ^ i.val)
      (Finset.mem_univ (⟨a - 1, ha⟩ : Fin r))).symm
  have hrest : (∑ i ∈ Finset.univ.erase (⟨a - 1, ha⟩ : Fin r),
        (Function.update (tup n r t h) ⟨a - 1, ha⟩ v i).val * n ^ i.val)
      = ∑ i ∈ Finset.univ.erase (⟨a - 1, ha⟩ : Fin r), (tup n r t h i).val * n ^ i.val := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [key, hrest, Function.update_self]
  unfold setDig
  rw [dig_tup n r t h a ha]
  have := key (tup n r t h)
  rw [ht] at this
  omega

end Projection


/- ===== Append.lean ===== -/

namespace Projection
open PEqualNP.UniformTemplate

/-- Exactly the witness-edge expression in task 31fe8bfec27b. -/
def appendMask (N M S : ℕ) : ℕ :=
  M ||| ((Finset.range N).filter (fun w => Nat.testBit S w)).sum
    (fun w => 2 ^ pairIdx w N)

theorem maskOf_bound (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [maskOf_testBit]
  simp [show ¬i < N by omega]

theorem maskOf_succ (N : ℕ) (p : ℕ → Bool) :
    maskOf (N+1) p = if p N then maskOf N p ||| 2 ^ N else maskOf N p := by
  simp [maskOf, List.range_succ, List.foldl_append, Nat.one_shiftLeft]

theorem sum_bits_eq_mask (N : ℕ) (p : ℕ → Bool) :
    ((Finset.range N).filter (fun w => p w)).sum (fun w => 2 ^ w) = maskOf N p := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    rw [Finset.sum_filter, Finset.sum_range_succ, maskOf_succ]
    have ih' : (∑ w ∈ Finset.range N, if p w then 2 ^ w else 0) = maskOf N p := by
      simpa only [Finset.sum_filter] using ih
    rw [ih']
    by_cases h : p N = true
    · simp only [h, ite_true]
      exact (Nat.or_two_pow_eq_add_of_lt (maskOf_bound N p)).symm
    · simp [h]

theorem pairIdx_last {N w : ℕ} (hw : w < N) : pairIdx w N = T N + w := by
  simp [pairIdx, T, min_eq_left hw.le, max_eq_right hw.le]

theorem witness_edges_eq (N S : ℕ) :
    ((Finset.range N).filter (fun w => Nat.testBit S w)).sum (fun w => 2 ^ pairIdx w N) =
      2 ^ T N * maskOf N (Nat.testBit S) := by
  rw [← sum_bits_eq_mask, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  have hw' : w < N := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
  rw [pairIdx_last hw', Nat.pow_add]

theorem witness_edges_bit (N S i : ℕ) :
    (((Finset.range N).filter (fun w => Nat.testBit S w)).sum
      (fun w => 2 ^ pairIdx w N)).testBit i =
      (decide (T N ≤ i) && (decide (i - T N < N) && S.testBit (i - T N))) := by
  rw [witness_edges_eq, Nat.testBit_two_pow_mul, maskOf_testBit]

theorem pairIdx_lt {N u v : ℕ} (hu : u < N) (hv : v < N) (hne : u ≠ v) :
    pairIdx u v < T N := by
  have hm : max u v < N := max_lt hu hv
  have hl : min u v < max u v := by omega
  have ht := T_mono (Nat.succ_le_of_lt hm)
  rw [Nat.succ_eq_add_one, T_succ] at ht
  change T (max u v) + min u v < T N
  omega

theorem append_old (N M S u v : ℕ) (hu : u < N) (hv : v < N) :
    adj (appendMask N M S) u v = adj M u v := by
  by_cases hne : u = v
  · subst hne; simp [adj]
  have hi := pairIdx_lt hu hv hne
  simp [adj, appendMask, Nat.testBit_or, witness_edges_bit, show ¬T N ≤ pairIdx u v by omega]

theorem append_last (N M S u : ℕ) (hM : M < 2 ^ (N * (N-1) / 2)) (hu : u < N) :
    adj (appendMask N M S) u N = S.testBit u := by
  have hp := pairIdx_last hu
  have hlow : M.testBit (pairIdx u N) = false := by
    apply Nat.testBit_lt_two_pow
    apply lt_of_lt_of_le hM
    exact Nat.pow_le_pow_right (by decide) (by rw [hp]; change T N ≤ T N + u; omega)
  have hne : u ≠ N := by omega
  have hn : (u != N) = true := by simpa using hne
  unfold adj appendMask
  rw [Nat.testBit_or, hlow, Bool.false_or, witness_edges_bit, hp]
  simp [hu, hn]

theorem adj_symm (M u v : ℕ) : adj M u v = adj M v u := by
  have hn : (u != v) = (v != u) := by
    by_cases h : u = v
    · subst h; rfl
    · have h' : v ≠ u := Ne.symm h
      have h1 : (u != v) = true := by simpa using h
      have h2 : (v != u) = true := by simpa using h'
      rw [h1, h2]
  simp only [adj, pairIdx, min_comm u v, max_comm u v, hn]

theorem append_last_left (N M S u : ℕ) (hM : M < 2 ^ (N * (N-1) / 2)) (hu : u < N) :
    adj (appendMask N M S) N u = S.testBit u := by
  rw [adj_symm]
  exact append_last N M S u hM hu

theorem witness_mask (N : ℕ) (p : ℕ → Bool) :
    maskOf N p < 2 ^ N ∧ ∀ i, i < N → (maskOf N p).testBit i = p i := by
  exact ⟨maskOf_bound N p, fun i hi => by simp [maskOf_testBit, hi]⟩

end Projection

/- ===== Encoding.lean ===== -/

namespace Projection
open PEqualNP.UniformTemplate

def size (n : Nat) : Nat := 3 * n + 1
def slot (u c : Nat) : Nat := 1 + 3 * u + c

def graphMask (n : Nat) (A : Nat → Nat → Bool) : Nat :=
  maskOf (T n) fun i => (List.range n).any fun lo =>
    (List.range n).any fun hi => decide (lo < hi) && decide (T hi + lo = i) && A lo hi

theorem graphMask_bound (n : Nat) (A : Nat → Nat → Bool) :
    graphMask n A < 2 ^ (T n) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  simp [graphMask, maskOf_testBit, Nat.not_lt.mpr hi]

theorem graphMask_adj (n : Nat) (A : Nat → Nat → Bool)
    (hs : ∀ u v, A u v = A v u) (hl : ∀ u, A u u = false)
    (u v : Nat) (hu : u < n) (hv : v < n) : adj (graphMask n A) u v = A u v := by
  unfold adj
  by_cases huv : u = v
  · subst v; simp [hl]
  have key : ∀ lo hi, lo < hi → hi < n → (graphMask n A).testBit (T hi + lo) = A lo hi := by
    intro lo hi h1 h2
    rw [graphMask, maskOf_testBit]
    have h3 : T hi + lo < T n := by
      have := T_mono (Nat.succ_le_of_lt h2)
      rw [Nat.succ_eq_add_one, T_succ] at this
      omega
    rw [decide_eq_true h3, Bool.true_and, Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨lo', _, hi', _, ⟨a, e⟩, hA⟩
      obtain ⟨rfl, rfl⟩ := T_inj _ _ _ _ a h1 e
      exact hA
    · intro hA
      exact ⟨lo, by omega, hi, h2, ⟨h1, rfl⟩, hA⟩
  have hne : (u != v) = true := by simpa using huv
  rw [hne, Bool.true_and]
  change (graphMask n A).testBit (T (max u v) + min u v) = A u v
  rcases Nat.lt_or_ge u v with h | h
  · rw [max_eq_right h.le, min_eq_left h.le]
    exact key u v h hv
  · have h' : v < u := by omega
    rw [max_eq_left h'.le, min_eq_right h'.le, hs]
    exact key v u h' hu

def encodedAdj (m u v : Nat) : Bool :=
  (u == 0 && decide (0 < v) && decide ((v - 1) % 3 = 0)) ||
  (v == 0 && decide (0 < u) && decide ((u - 1) % 3 = 0)) ||
  (decide (0 < u) && decide (0 < v) && decide ((u - 1) % 3 = (v - 1) % 3) &&
    adj m ((u - 1) / 3) ((v - 1) / 3))

theorem encodedAdj_symm (m u v : Nat) : encodedAdj m u v = encodedAdj m v u := by
  simp only [encodedAdj, adj_symm m ((u - 1) / 3) ((v - 1) / 3)]
  rw [Bool.or_comm (u == 0 && decide (0 < v) && decide ((v - 1) % 3 = 0))]
  congr 1
  simp only [eq_comm, Bool.and_assoc, Bool.and_left_comm]

theorem encodedAdj_irrefl (m u : Nat) : encodedAdj m u u = false := by
  by_cases h : u = 0
  · subst u; simp [encodedAdj, adj]
  · simp [encodedAdj, h, adj]

def encode (n m : Nat) : Nat := graphMask (size n) (encodedAdj m)

theorem encode_bound (n m : Nat) : encode n m < 2 ^ (size n * (size n - 1) / 2) :=
  graphMask_bound _ _

theorem encode_adj (n m u v : Nat) (hu : u < size n) (hv : v < size n) :
    adj (encode n m) u v = encodedAdj m u v :=
  graphMask_adj _ _ (encodedAdj_symm m) (encodedAdj_irrefl m) _ _ hu hv

theorem slot_pos (u c : Nat) : 0 < slot u c := by simp [slot]

theorem slot_lt {n u c : Nat} (hu : u < n) (hc : c < 3) : slot u c < size n := by
  simp only [slot, size]; omega

theorem slot_div (u c : Nat) (hc : c < 3) : (slot u c - 1) / 3 = u := by
  have h : slot u c - 1 = c + 3 * u := by simp [slot]; omega
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.div_eq_of_lt hc]
  omega

theorem slot_mod (u c : Nat) (hc : c < 3) : (slot u c - 1) % 3 = c := by
  have h : slot u c - 1 = c + 3 * u := by simp [slot]; omega
  simp [h, Nat.mod_eq_of_lt hc]

theorem slot_inj {u v c d : Nat} (hc : c < 3) (hd : d < 3)
    (h : slot u c = slot v d) : u = v ∧ c = d := by
  have e1 := congrArg (fun x => (x - 1) / 3) h
  have e2 := congrArg (fun x => (x - 1) % 3) h
  simpa [slot_div _ _ hc, slot_div _ _ hd, slot_mod _ _ hc, slot_mod _ _ hd] using And.intro e1 e2

theorem encode_anchor (n m u c : Nat) (hu : u < n) (hc : c < 3) :
    adj (encode n m) 0 (slot u c) = decide (c = 0) := by
  rw [encode_adj n m 0 (slot u c) (by simp [size]) (slot_lt hu hc)]
  simp [encodedAdj, slot_pos, Nat.ne_of_gt (slot_pos u c), slot_mod u c hc]

theorem encode_slots (n m u v c d : Nat) (hu : u < n) (hv : v < n)
    (hc : c < 3) (hd : d < 3) :
    adj (encode n m) (slot u c) (slot v d) = (decide (c = d) && adj m u v) := by
  rw [encode_adj n m _ _ (slot_lt hu hc) (slot_lt hv hd)]
  simp [encodedAdj, slot_pos, Nat.ne_of_gt (slot_pos u c), Nat.ne_of_gt (slot_pos v d),
    slot_div u c hc, slot_div v d hd, slot_mod u c hc, slot_mod v d hd]

theorem slot_surj {n x : Nat} (hx : 0 < x) (hxn : x < size n) :
    ∃ u, u < n ∧ ∃ c, c < 3 ∧ x = slot u c := by
  refine ⟨(x - 1) / 3, ?_, (x - 1) % 3, Nat.mod_lt _ (by decide), ?_⟩
  · apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
    unfold size at hxn
    omega
  · have := Nat.mod_add_div (x - 1) 3
    unfold slot
    omega

theorem encode_anchor_iff (n m x : Nat) (hx : x < size n) :
    adj (encode n m) 0 x = true ↔ ∃ u, u < n ∧ x = slot u 0 := by
  by_cases hzero : x = 0
  · subst x
    simp only [adj, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, false_iff,
      not_exists, not_and]
    intro u _ h
    have := slot_pos u 0
    omega
  · have hpos : 0 < x := Nat.pos_of_ne_zero hzero
    obtain ⟨u, hu, c, hc, rfl⟩ := slot_surj hpos hx
    rw [encode_anchor n m u c hu hc, decide_eq_true_eq]
    constructor
    · intro h; subst c; exact ⟨u, hu, rfl⟩
    · rintro ⟨v, _, heq⟩
      exact (slot_inj hc (by decide : 0 < 3) heq).2

end Projection

/- ===== ColorEquivalence.lean ===== -/

namespace Projection
open PEqualNP.UniformTemplate

/-- One witness bit per original vertex, with no monochromatic original edge. -/
def SlotCertificate (n m S : Nat) : Prop :=
  (∀ u : Fin n, ∃! c : Fin 3, Nat.testBit S (slot u c) = true) ∧
  (∀ u v : Fin n, ∀ c : Fin 3, adj m u v = true →
    ¬ (Nat.testBit S (slot u c) = true ∧ Nat.testBit S (slot v c) = true))

/-- The subset encoding a coloring; the anchor is never selected. -/
def colorWitness {n : Nat} (χ : Fin n → Fin 3) : Nat :=
  maskOf (size n) fun i => (List.finRange n).any fun u => i == slot u (χ u)

theorem colorWitness_bound {n : Nat} (χ : Fin n → Fin 3) :
    colorWitness χ < 2 ^ size n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  simp [colorWitness, maskOf_testBit, show ¬ i < size n by omega]

theorem colorWitness_bit {n : Nat} (χ : Fin n → Fin 3) (u : Fin n) (c : Fin 3) :
    Nat.testBit (colorWitness χ) (slot u c) = true ↔ χ u = c := by
  have hb : slot u c < size n := by
    dsimp [slot, size]
    have := u.isLt
    have := c.isLt
    omega
  rw [colorWitness, maskOf_testBit]
  simp only [hb, decide_true, Bool.true_and, List.any_eq_true, List.mem_finRange,
    true_and, beq_iff_eq]
  constructor
  · rintro ⟨v, h⟩
    have hu := u.isLt
    have hv := v.isLt
    have hc := c.isLt
    have hχ := (χ v).isLt
    have huv : u = v := by
      apply Fin.ext
      dsimp [slot] at h
      omega
    subst v
    apply Fin.ext
    dsimp [slot] at h
    omega
  · intro h
    exact ⟨u, by rw [h]⟩

theorem coloring_slotCertificate {n m : Nat} (χ : Fin n → Fin 3)
    (proper : ∀ u v : Fin n, adj m u v = true → χ u ≠ χ v) :
    SlotCertificate n m (colorWitness χ) := by
  constructor
  · intro u
    refine ⟨χ u, (colorWitness_bit χ u (χ u)).2 rfl, ?_⟩
    intro c hc
    exact ((colorWitness_bit χ u c).1 hc).symm
  · intro u v c he ⟨hu, hv⟩
    exact proper u v he (((colorWitness_bit χ u c).1 hu).trans
      ((colorWitness_bit χ v c).1 hv).symm)

theorem slotCertificate_coloring {n m S : Nat} (h : SlotCertificate n m S) :
    ∃ χ : Fin n → Fin 3, ∀ u v : Fin n, adj m u v = true → χ u ≠ χ v := by
  classical
  let χ : Fin n → Fin 3 := fun u => Classical.choose (h.1 u)
  have hχ : ∀ u : Fin n, Nat.testBit S (slot u (χ u)) = true :=
    fun u => (Classical.choose_spec (h.1 u)).1
  refine ⟨χ, ?_⟩
  intro u v he same
  apply h.2 u v (χ u) he
  exact ⟨hχ u, by rw [same]; exact hχ v⟩

/-- Exact equivalence with the house Boolean three-coloring predicate, for every n, including 0. -/
theorem threeCol_iff_slotCertificate (n m : Nat) :
    threeCol n m = true ↔ ∃ S, S < 2 ^ size n ∧ SlotCertificate n m S := by
  rw [threeCol_iff]
  constructor
  · rintro ⟨χ, proper⟩
    exact ⟨colorWitness χ, colorWitness_bound χ, coloring_slotCertificate χ proper⟩
  · rintro ⟨S, _, h⟩
    exact slotCertificate_coloring h

/-- The fixed three-way Boolean check is precisely unique existence over the three colors. -/
theorem unique_three_iff (P : Fin 3 → Prop) :
    (∃! c : Fin 3, P c) ↔
      (P 0 ∨ P 1 ∨ P 2) ∧ ¬ (P 0 ∧ P 1) ∧ ¬ (P 0 ∧ P 2) ∧ ¬ (P 1 ∧ P 2) := by
  constructor
  · rintro ⟨c, hc, hu⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · fin_cases c <;> simp_all
    · rintro ⟨h0, h1⟩
      have : (0 : Fin 3) = 1 := (hu 0 h0).trans (hu 1 h1).symm
      contradiction
    · rintro ⟨h0, h2⟩
      have : (0 : Fin 3) = 2 := (hu 0 h0).trans (hu 2 h2).symm
      contradiction
    · rintro ⟨h1, h2⟩
      have : (1 : Fin 3) = 2 := (hu 1 h1).trans (hu 2 h2).symm
      contradiction
  · rintro ⟨h, h01, h02, h12⟩
    rcases h with h0 | h1 | h2
    · refine ⟨0, h0, ?_⟩
      intro c hc
      fin_cases c <;> simp_all
    · refine ⟨1, h1, ?_⟩
      intro c hc
      fin_cases c <;> simp_all
    · refine ⟨2, h2, ?_⟩
      intro c hc
      fin_cases c <;> simp_all

end Projection

/- ===== TemplateDesign.lean ===== -/

namespace Projection
open PEqualNP.UniformTemplate

/-- A single fixed verifier, independent of the input graph and its size.
Variables 1,2,3 are three consecutive colour slots; 4 is the first vertex;
5 is the appended last vertex; 6 is used only under order quantifiers. -/
def fixedTemplate : List Rule := [
  .lt 6 4, .ex 6 1, .not 2, -- 1--3: first(4)
  .lt 5 6, .ex 6 4, .not 5, -- 4--6: last(5)
  .and 3 6,                -- 7: endpoint guard
  .lt 1 2, .lt 1 6, .lt 6 2, .and 9 10, .ex 6 11, .not 12, .and 8 13,
  -- 8--14: successor(1,2)
  .lt 2 3, .lt 2 6, .lt 6 3, .and 16 17, .ex 6 18, .not 19, .and 15 20,
  -- 15--21: successor(2,3)
  .lt 4 1, .lt 1 5, .and 22 23, .E 4 1, .and 24 25,
  -- 22--26: slot(1) and marked triple start(1)
  .and 26 14, .and 27 21, .lt 3 5, .and 28 29,
  -- 27--30: three valid consecutive slots starting at a marker
  .E 1 5, .E 2 5, .E 3 5, .or 31 32, .or 34 33,
  .and 31 32, .not 36, .and 31 33, .not 38, .and 32 33, .not 40,
  .and 35 37, .and 42 39, .and 43 41, .not 30, .or 45 44,
  -- 31--46: exactly one selected slot in each marked triple
  .lt 4 2, .lt 2 5, .and 47 48, .and 24 49, .E 1 2, .and 50 51,
  .and 31 32, .not 53, .not 52, .or 55 54,
  -- 47--56: no conflict edge has two selected slot endpoints
  .and 46 56, .not 7, .or 58 57]

theorem fixedTemplate_length : fixedTemplate.length = 59 := by decide

theorem fixedTemplate_wellFormed : WellFormed 6 true fixedTemplate = true := by decide

theorem fixedTemplate_noPrev :
    fixedTemplate.all (fun rl => match rl with | .prev _ => false | _ => true) = true := by
  decide

def IsFirst {n : Nat} (a : Fin n) : Prop := ¬ ∃ t : Fin n, t.val < a.val
def IsLast {n : Nat} (l : Fin n) : Prop := ¬ ∃ t : Fin n, l.val < t.val
def IsSucc {n : Nat} (x y : Fin n) : Prop :=
  x.val < y.val ∧ ¬ ∃ t : Fin n, x.val < t.val ∧ t.val < y.val
def ExactlyOne (P Q R : Prop) : Prop :=
  (((P ∨ Q) ∨ R) ∧ ¬ (P ∧ Q)) ∧ ¬ (P ∧ R) ∧ ¬ (Q ∧ R)

/-- The direct first-order condition checked by the fixed template. -/
def CertificateAt {n : Nat} (m : Nat) (x y z a l : Fin n) : Prop :=
  (IsFirst a ∧ IsLast l) →
    (((((a.val < x.val ∧ x.val < l.val) ∧ adj m a.val x.val = true) ∧
        IsSucc x y) ∧ IsSucc y z) ∧ z.val < l.val →
      ExactlyOne (adj m x.val l.val = true) (adj m y.val l.val = true)
        (adj m z.val l.val = true)) ∧
    (((a.val < x.val ∧ x.val < l.val) ∧ (a.val < y.val ∧ y.val < l.val)) ∧
       adj m x.val y.val = true →
      ¬ (adj m x.val l.val = true ∧ adj m y.val l.val = true))

def TemplateCertificate (n m : Nat) : Prop :=
  ∀ x y z a l : Fin n, CertificateAt m x y z a l

theorem isFirst_iff {n : Nat} (a : Fin n) : IsFirst a ↔ a.val = 0 := by
  constructor
  · intro h
    by_contra hn
    exact h ⟨⟨0, by omega⟩, by dsimp; omega⟩
  · intro h
    rintro ⟨t, ht⟩
    omega

theorem isLast_iff {n : Nat} (l : Fin n) : IsLast l ↔ l.val + 1 = n := by
  constructor
  · intro h
    by_contra hn
    exact h ⟨⟨l.val + 1, by omega⟩, by dsimp; omega⟩
  · intro h
    rintro ⟨t, ht⟩
    have := t.isLt
    omega

theorem isSucc_iff {n : Nat} (x y : Fin n) : IsSucc x y ↔ y.val = x.val + 1 := by
  constructor
  · rintro ⟨hxy, h⟩
    by_contra hn
    exact h ⟨⟨x.val + 1, by have := y.isLt; omega⟩, by dsimp; omega, by dsimp; omega⟩
  · intro h
    constructor
    · omega
    · rintro ⟨t, hxt, hty⟩
      omega

end Projection

/- ===== Semantics.lean ===== -/

/-! Exact semantics for the PREV-free fragment of OpenGoat UniformTemplate.
The representation invariant follows bit positions, including out-of-range zero bits.
The bridge covers the actual iteration clock and universal final-relation test. -/

namespace Projection
open PEqualNP.UniformTemplate

abbrev SemRel (n r : Nat) := (Fin r → Fin n) → Prop

def coord {n r : Nat} (f : Fin r → Fin n) (a : Nat) : Nat :=
  if h : a - 1 < r then (f ⟨a - 1, h⟩).val else 0

def semGet {n r : Nat} (cur : List (SemRel n r)) (i : Nat) : SemRel n r :=
  cur.getD (i - 1) (fun _ => False)

def semRule (n r m : Nat) (cur : List (SemRel n r)) : Rule → SemRel n r
  | .E a b => fun f => adj m (coord f a) (coord f b) = true
  | .eq a b => fun f => coord f a = coord f b
  | .lt a b => fun f => coord f a < coord f b
  | .and i k => fun f => semGet cur i f ∧ semGet cur k f
  | .or i k => fun f => semGet cur i f ∨ semGet cur k f
  | .not i => fun f => ¬ semGet cur i f
  | .ex a i => fun f => if h : a - 1 < r then
      ∃ v : Fin n, semGet cur i (Function.update f ⟨a - 1, h⟩ v) else False
  | .prev _ => fun _ => False

def semRound (n r m : Nat) (rules : List Rule) : List (SemRel n r) :=
  rules.foldl (fun cur rl => cur ++ [semRule n r m cur rl]) []

def Good (r : Nat) : Rule → Prop
  | .E a b | .eq a b | .lt a b => a - 1 < r ∧ b - 1 < r
  | .ex a _ => a - 1 < r
  | .prev _ => False
  | _ => True

def Represents (n r : Nat) (x : Nat) (P : SemRel n r) : Prop :=
  (∀ t, n ^ r ≤ t → x.testBit t = false) ∧
  ∀ f, (x.testBit (finFunctionFinEquiv f).val = true ↔ P f)

lemma represents_zero (n r : Nat) : Represents n r 0 (fun _ => False) := by
  simp [Represents]

lemma represents_mask (n r : Nat) (p : Nat → Bool) (P : SemRel n r)
    (h : ∀ f, (p (finFunctionFinEquiv f).val = true ↔ P f)) :
    Represents n r (maskOf (n ^ r) p) P := by
  constructor
  · intro t ht
    simp [maskOf_testBit, show ¬t < n ^ r by omega]
  · intro f
    rw [maskOf_testBit, decide_eq_true (finFunctionFinEquiv f).isLt, Bool.true_and]
    exact h f

lemma represents_get (n r : Nat) (xs : List Nat) (ps : List (SemRel n r))
    (h : List.Forall₂ (Represents n r) xs ps) (i : Nat) :
    Represents n r (getRel xs i) (semGet ps i) := by
  unfold getRel semGet
  generalize i - 1 = j
  induction h generalizing j with
  | nil => simpa using represents_zero n r
  | cons hx _ ih =>
    cases j with
    | zero => simpa using hx
    | succ j => simpa using ih j

lemma coord_code (n r : Nat) (f : Fin r → Fin n) (a : Nat) (ha : a - 1 < r) :
    dig n (finFunctionFinEquiv f).val a = coord f a := by
  have h := dig_tup n r (finFunctionFinEquiv f).val (Fin.isLt _) a ha
  simpa only [tup, Fin.eta, Equiv.symm_apply_apply, coord, dite_eq_left ha] using h

lemma setDig_code (n r : Nat) (f : Fin r → Fin n) (a : Nat) (ha : a - 1 < r)
    (v : Fin n) :
    setDig n (finFunctionFinEquiv f).val a v.val =
      (finFunctionFinEquiv (Function.update f ⟨a - 1, ha⟩ v)).val := by
  simpa only [tup, Fin.eta, Equiv.symm_apply_apply] using setDig_tup n r (finFunctionFinEquiv f).val (Fin.isLt _) a ha v

lemma represents_eval (n r m : Nat) (prv xs : List Nat) (ps : List (SemRel n r))
    (h : List.Forall₂ (Represents n r) xs ps) (rl : Rule) (hg : Good r rl) :
    Represents n r (evalRule n r m prv xs rl) (semRule n r m ps rl) := by
  classical
  cases rl with
  | E a b =>
    apply represents_mask
    intro f
    simp only [coord_code n r f a hg.1, coord_code n r f b hg.2, semRule]
  | eq a b =>
    apply represents_mask
    intro f
    simp only [coord_code n r f a hg.1, coord_code n r f b hg.2, semRule, beq_iff_eq]
  | lt a b =>
    apply represents_mask
    intro f
    simp only [coord_code n r f a hg.1, coord_code n r f b hg.2, semRule, decide_eq_true_eq]
  | and i k =>
    have hi := represents_get n r xs ps h i
    have hk := represents_get n r xs ps h k
    constructor
    · intro t ht
      simp only [evalRule, Nat.testBit_and, hi.1 t ht, Bool.false_and]
    · intro f
      simp only [evalRule, semRule, Nat.testBit_and, Bool.and_eq_true, hi.2 f, hk.2 f]
  | or i k =>
    have hi := represents_get n r xs ps h i
    have hk := represents_get n r xs ps h k
    constructor
    · intro t ht
      simp only [evalRule, Nat.testBit_or, hi.1 t ht, hk.1 t ht, Bool.false_or]
    · intro f
      simp only [evalRule, semRule, Nat.testBit_or, Bool.or_eq_true, hi.2 f, hk.2 f]
  | not i =>
    have hi := represents_get n r xs ps h i
    constructor
    · intro t ht
      simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi.1 t ht,
        decide_eq_false (show ¬t < n ^ r by omega), Bool.xor_false]
    · intro f
      simp only [evalRule, semRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
        decide_eq_true (finFunctionFinEquiv f).isLt, Bool.true_xor, Bool.not_eq_true',
        Bool.eq_false_iff]
      exact not_congr (hi.2 f)
  | ex a i =>
    change a - 1 < r at hg
    have hi := represents_get n r xs ps h i
    apply represents_mask
    intro f
    simp only [List.any_eq_true, List.mem_range]
    change _ ↔ dite (a - 1 < r) _ _
    rw [dite_eq_left hg]
    constructor
    · rintro ⟨v, hv, hbit⟩
      refine ⟨⟨v,hv⟩, ?_⟩
      rw [setDig_code n r f a hg ⟨v,hv⟩, hi.2] at hbit
      exact hbit
    · rintro ⟨v, hv⟩
      refine ⟨v.val, v.isLt, ?_⟩
      rw [setDig_code n r f a hg v, hi.2]
      exact hv
  | prev i => exact False.elim hg

lemma represents_round (n r m : Nat) (rules : List Rule)
    (hg : ∀ rl ∈ rules, Good r rl) (prv : List Nat) :
    List.Forall₂ (Represents n r) (round n r m rules prv) (semRound n r m rules) := by
  unfold round semRound
  have aux : ∀ (ls : List Rule), (∀ rl ∈ ls, Good r rl) → ∀ xs ps,
      List.Forall₂ (Represents n r) xs ps →
      List.Forall₂ (Represents n r)
        (ls.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) xs)
        (ls.foldl (fun cur rl => cur ++ [semRule n r m cur rl]) ps) := by
    intro ls
    induction ls with
    | nil => intro _ xs ps h; simpa using h
    | cons a ls ih =>
      intro hl xs ps h
      simp only [List.foldl_cons]
      apply ih (fun rl hr => hl rl (List.mem_cons_of_mem _ hr))
      exact List.rel_append h (List.Forall₂.cons
        (represents_eval n r m prv xs ps h a (hl a List.mem_cons_self)) List.Forall₂.nil)
  exact aux rules hg [] [] List.Forall₂.nil

lemma represents_iter (n r m : Nat) (rules : List Rule)
    (hg : ∀ rl ∈ rules, Good r rl) (k : Nat) (hk : 0 < k) (s : List Nat) :
    List.Forall₂ (Represents n r) (iter n r m rules k s) (semRound n r m rules) := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa [iter] using represents_round n r m rules hg s
    | succ k => exact ih (by omega) _

lemma represents_full (n r x : Nat) (P : SemRel n r) (h : Represents n r x P) :
    x = 2 ^ (n ^ r) - 1 ↔ ∀ f, P f := by
  classical
  constructor
  · intro hx f
    apply (h.2 f).1
    rw [hx, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (finFunctionFinEquiv f).isLt
  · intro hp
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < n ^ r
    · let f := finFunctionFinEquiv.symm (⟨t, ht⟩ : Fin (n ^ r))
      have hf := (h.2 f).2 (hp f)
      have he : (finFunctionFinEquiv f).val = t := by
        simp only [f, Equiv.apply_symm_apply]
      rw [he] at hf
      simpa only [decide_eq_true ht] using hf
    · rw [h.1 t (by omega)]
      simp [ht]

theorem answer_semantics (n r m : Nat) (rules : List Rule)
    (hn : 0 < n) (hne : rules ≠ []) (hg : ∀ rl ∈ rules, Good r rl) :
    answer n r m rules = true ↔ ∀ f,
      semGet (semRound n r m rules) rules.length f := by
  have hk : 0 < rules.length * n ^ r := Nat.mul_pos (List.length_pos_iff.mpr hne)
    (Nat.pow_pos hn)
  have h := represents_get n r _ _
    (represents_iter n r m rules hg _ hk (rules.map fun _ => 0)) rules.length
  simpa only [answer, beq_iff_eq] using represents_full n r _ _ h

end Projection

/- ===== TemplateSupport.lean ===== -/

namespace Projection
open PEqualNP.UniformTemplate

theorem semRound_snoc (n r m : Nat) (T : List Rule) (rl : Rule) :
    semRound n r m (T ++ [rl]) =
      semRound n r m T ++ [semRule n r m (semRound n r m T) rl] := by
  simp only [semRound, List.foldl_append, List.foldl_cons, List.foldl_nil]

end Projection

/- ===== TemplateEval.lean ===== -/
/- The staged predicates keep each checked evaluator step small. -/
namespace Projection
set_option linter.unusedVariables false
open PEqualNP.UniformTemplate
def pred1 (n m : Nat) : SemRel n 6 := fun g => coord g 6 < coord g 4
def pred2 (n m : Nat) : SemRel n 6 := fun g => ∃ v : Fin n, pred1 n m (Function.update g (5 : Fin 6) v)
def pred3 (n m : Nat) : SemRel n 6 := fun g => ¬ pred2 n m g
def pred4 (n m : Nat) : SemRel n 6 := fun g => coord g 5 < coord g 6
def pred5 (n m : Nat) : SemRel n 6 := fun g => ∃ v : Fin n, pred4 n m (Function.update g (5 : Fin 6) v)
def pred6 (n m : Nat) : SemRel n 6 := fun g => ¬ pred5 n m g
def pred7 (n m : Nat) : SemRel n 6 := fun g => pred3 n m g ∧ pred6 n m g
def pred8 (n m : Nat) : SemRel n 6 := fun g => coord g 1 < coord g 2
def pred9 (n m : Nat) : SemRel n 6 := fun g => coord g 1 < coord g 6
def pred10 (n m : Nat) : SemRel n 6 := fun g => coord g 6 < coord g 2
def pred11 (n m : Nat) : SemRel n 6 := fun g => pred9 n m g ∧ pred10 n m g
def pred12 (n m : Nat) : SemRel n 6 := fun g => ∃ v : Fin n, pred11 n m (Function.update g (5 : Fin 6) v)
def pred13 (n m : Nat) : SemRel n 6 := fun g => ¬ pred12 n m g
def pred14 (n m : Nat) : SemRel n 6 := fun g => pred8 n m g ∧ pred13 n m g
def pred15 (n m : Nat) : SemRel n 6 := fun g => coord g 2 < coord g 3
def pred16 (n m : Nat) : SemRel n 6 := fun g => coord g 2 < coord g 6
def pred17 (n m : Nat) : SemRel n 6 := fun g => coord g 6 < coord g 3
def pred18 (n m : Nat) : SemRel n 6 := fun g => pred16 n m g ∧ pred17 n m g
def pred19 (n m : Nat) : SemRel n 6 := fun g => ∃ v : Fin n, pred18 n m (Function.update g (5 : Fin 6) v)
def pred20 (n m : Nat) : SemRel n 6 := fun g => ¬ pred19 n m g
def pred21 (n m : Nat) : SemRel n 6 := fun g => pred15 n m g ∧ pred20 n m g
def pred22 (n m : Nat) : SemRel n 6 := fun g => coord g 4 < coord g 1
def pred23 (n m : Nat) : SemRel n 6 := fun g => coord g 1 < coord g 5
def pred24 (n m : Nat) : SemRel n 6 := fun g => pred22 n m g ∧ pred23 n m g
def pred25 (n m : Nat) : SemRel n 6 := fun g => adj m (coord g 4) (coord g 1) = true
def pred26 (n m : Nat) : SemRel n 6 := fun g => pred24 n m g ∧ pred25 n m g
def pred27 (n m : Nat) : SemRel n 6 := fun g => pred26 n m g ∧ pred14 n m g
def pred28 (n m : Nat) : SemRel n 6 := fun g => pred27 n m g ∧ pred21 n m g
def pred29 (n m : Nat) : SemRel n 6 := fun g => coord g 3 < coord g 5
def pred30 (n m : Nat) : SemRel n 6 := fun g => pred28 n m g ∧ pred29 n m g
def pred31 (n m : Nat) : SemRel n 6 := fun g => adj m (coord g 1) (coord g 5) = true
def pred32 (n m : Nat) : SemRel n 6 := fun g => adj m (coord g 2) (coord g 5) = true
def pred33 (n m : Nat) : SemRel n 6 := fun g => adj m (coord g 3) (coord g 5) = true
def pred34 (n m : Nat) : SemRel n 6 := fun g => pred31 n m g ∨ pred32 n m g
def pred35 (n m : Nat) : SemRel n 6 := fun g => pred34 n m g ∨ pred33 n m g
def pred36 (n m : Nat) : SemRel n 6 := fun g => pred31 n m g ∧ pred32 n m g
def pred37 (n m : Nat) : SemRel n 6 := fun g => ¬ pred36 n m g
def pred38 (n m : Nat) : SemRel n 6 := fun g => pred31 n m g ∧ pred33 n m g
def pred39 (n m : Nat) : SemRel n 6 := fun g => ¬ pred38 n m g
def pred40 (n m : Nat) : SemRel n 6 := fun g => pred32 n m g ∧ pred33 n m g
def pred41 (n m : Nat) : SemRel n 6 := fun g => ¬ pred40 n m g
def pred42 (n m : Nat) : SemRel n 6 := fun g => pred35 n m g ∧ pred37 n m g
def pred43 (n m : Nat) : SemRel n 6 := fun g => pred42 n m g ∧ pred39 n m g
def pred44 (n m : Nat) : SemRel n 6 := fun g => pred43 n m g ∧ pred41 n m g
def pred45 (n m : Nat) : SemRel n 6 := fun g => ¬ pred30 n m g
def pred46 (n m : Nat) : SemRel n 6 := fun g => pred45 n m g ∨ pred44 n m g
def pred47 (n m : Nat) : SemRel n 6 := fun g => coord g 4 < coord g 2
def pred48 (n m : Nat) : SemRel n 6 := fun g => coord g 2 < coord g 5
def pred49 (n m : Nat) : SemRel n 6 := fun g => pred47 n m g ∧ pred48 n m g
def pred50 (n m : Nat) : SemRel n 6 := fun g => pred24 n m g ∧ pred49 n m g
def pred51 (n m : Nat) : SemRel n 6 := fun g => adj m (coord g 1) (coord g 2) = true
def pred52 (n m : Nat) : SemRel n 6 := fun g => pred50 n m g ∧ pred51 n m g
def pred53 (n m : Nat) : SemRel n 6 := fun g => pred31 n m g ∧ pred32 n m g
def pred54 (n m : Nat) : SemRel n 6 := fun g => ¬ pred53 n m g
def pred55 (n m : Nat) : SemRel n 6 := fun g => ¬ pred52 n m g
def pred56 (n m : Nat) : SemRel n 6 := fun g => pred55 n m g ∨ pred54 n m g
def pred57 (n m : Nat) : SemRel n 6 := fun g => pred46 n m g ∧ pred56 n m g
def pred58 (n m : Nat) : SemRel n 6 := fun g => ¬ pred7 n m g
def pred59 (n m : Nat) : SemRel n 6 := fun g => pred58 n m g ∨ pred57 n m g
theorem prefix0 (n m : Nat) : semRound n 6 m (fixedTemplate.take 0) = [] := rfl
theorem prefix1 (n m : Nat) : semRound n 6 m (fixedTemplate.take 1) = [pred1 n m] := by
  rw [show fixedTemplate.take 1 = fixedTemplate.take 0 ++ [.lt 6 4] by rfl,
    semRound_snoc, prefix0]
  rfl
theorem prefix2 (n m : Nat) : semRound n 6 m (fixedTemplate.take 2) = [pred1 n m, pred2 n m] := by
  rw [show fixedTemplate.take 2 = fixedTemplate.take 1 ++ [.ex 6 1] by rfl,
    semRound_snoc, prefix1]
  rfl
theorem prefix3 (n m : Nat) : semRound n 6 m (fixedTemplate.take 3) = [pred1 n m, pred2 n m, pred3 n m] := by
  rw [show fixedTemplate.take 3 = fixedTemplate.take 2 ++ [.not 2] by rfl,
    semRound_snoc, prefix2]
  rfl
theorem prefix4 (n m : Nat) : semRound n 6 m (fixedTemplate.take 4) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m] := by
  rw [show fixedTemplate.take 4 = fixedTemplate.take 3 ++ [.lt 5 6] by rfl,
    semRound_snoc, prefix3]
  rfl
theorem prefix5 (n m : Nat) : semRound n 6 m (fixedTemplate.take 5) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m] := by
  rw [show fixedTemplate.take 5 = fixedTemplate.take 4 ++ [.ex 6 4] by rfl,
    semRound_snoc, prefix4]
  rfl
theorem prefix6 (n m : Nat) : semRound n 6 m (fixedTemplate.take 6) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m] := by
  rw [show fixedTemplate.take 6 = fixedTemplate.take 5 ++ [.not 5] by rfl,
    semRound_snoc, prefix5]
  rfl
theorem prefix7 (n m : Nat) : semRound n 6 m (fixedTemplate.take 7) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m] := by
  rw [show fixedTemplate.take 7 = fixedTemplate.take 6 ++ [.and 3 6] by rfl,
    semRound_snoc, prefix6]
  rfl
theorem prefix8 (n m : Nat) : semRound n 6 m (fixedTemplate.take 8) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m] := by
  rw [show fixedTemplate.take 8 = fixedTemplate.take 7 ++ [.lt 1 2] by rfl,
    semRound_snoc, prefix7]
  rfl
theorem prefix9 (n m : Nat) : semRound n 6 m (fixedTemplate.take 9) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m] := by
  rw [show fixedTemplate.take 9 = fixedTemplate.take 8 ++ [.lt 1 6] by rfl,
    semRound_snoc, prefix8]
  rfl
theorem prefix10 (n m : Nat) : semRound n 6 m (fixedTemplate.take 10) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m] := by
  rw [show fixedTemplate.take 10 = fixedTemplate.take 9 ++ [.lt 6 2] by rfl,
    semRound_snoc, prefix9]
  rfl
theorem prefix11 (n m : Nat) : semRound n 6 m (fixedTemplate.take 11) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m] := by
  rw [show fixedTemplate.take 11 = fixedTemplate.take 10 ++ [.and 9 10] by rfl,
    semRound_snoc, prefix10]
  rfl
theorem prefix12 (n m : Nat) : semRound n 6 m (fixedTemplate.take 12) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m] := by
  rw [show fixedTemplate.take 12 = fixedTemplate.take 11 ++ [.ex 6 11] by rfl,
    semRound_snoc, prefix11]
  rfl
theorem prefix13 (n m : Nat) : semRound n 6 m (fixedTemplate.take 13) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m] := by
  rw [show fixedTemplate.take 13 = fixedTemplate.take 12 ++ [.not 12] by rfl,
    semRound_snoc, prefix12]
  rfl
theorem prefix14 (n m : Nat) : semRound n 6 m (fixedTemplate.take 14) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m] := by
  rw [show fixedTemplate.take 14 = fixedTemplate.take 13 ++ [.and 8 13] by rfl,
    semRound_snoc, prefix13]
  rfl
theorem prefix15 (n m : Nat) : semRound n 6 m (fixedTemplate.take 15) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m] := by
  rw [show fixedTemplate.take 15 = fixedTemplate.take 14 ++ [.lt 2 3] by rfl,
    semRound_snoc, prefix14]
  rfl
theorem prefix16 (n m : Nat) : semRound n 6 m (fixedTemplate.take 16) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m] := by
  rw [show fixedTemplate.take 16 = fixedTemplate.take 15 ++ [.lt 2 6] by rfl,
    semRound_snoc, prefix15]
  rfl
theorem prefix17 (n m : Nat) : semRound n 6 m (fixedTemplate.take 17) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m] := by
  rw [show fixedTemplate.take 17 = fixedTemplate.take 16 ++ [.lt 6 3] by rfl,
    semRound_snoc, prefix16]
  rfl
theorem prefix18 (n m : Nat) : semRound n 6 m (fixedTemplate.take 18) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m] := by
  rw [show fixedTemplate.take 18 = fixedTemplate.take 17 ++ [.and 16 17] by rfl,
    semRound_snoc, prefix17]
  rfl
theorem prefix19 (n m : Nat) : semRound n 6 m (fixedTemplate.take 19) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m] := by
  rw [show fixedTemplate.take 19 = fixedTemplate.take 18 ++ [.ex 6 18] by rfl,
    semRound_snoc, prefix18]
  rfl
theorem prefix20 (n m : Nat) : semRound n 6 m (fixedTemplate.take 20) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m] := by
  rw [show fixedTemplate.take 20 = fixedTemplate.take 19 ++ [.not 19] by rfl,
    semRound_snoc, prefix19]
  rfl
theorem prefix21 (n m : Nat) : semRound n 6 m (fixedTemplate.take 21) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m] := by
  rw [show fixedTemplate.take 21 = fixedTemplate.take 20 ++ [.and 15 20] by rfl,
    semRound_snoc, prefix20]
  rfl
theorem prefix22 (n m : Nat) : semRound n 6 m (fixedTemplate.take 22) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m] := by
  rw [show fixedTemplate.take 22 = fixedTemplate.take 21 ++ [.lt 4 1] by rfl,
    semRound_snoc, prefix21]
  rfl
theorem prefix23 (n m : Nat) : semRound n 6 m (fixedTemplate.take 23) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m] := by
  rw [show fixedTemplate.take 23 = fixedTemplate.take 22 ++ [.lt 1 5] by rfl,
    semRound_snoc, prefix22]
  rfl
theorem prefix24 (n m : Nat) : semRound n 6 m (fixedTemplate.take 24) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m] := by
  rw [show fixedTemplate.take 24 = fixedTemplate.take 23 ++ [.and 22 23] by rfl,
    semRound_snoc, prefix23]
  rfl
theorem prefix25 (n m : Nat) : semRound n 6 m (fixedTemplate.take 25) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m] := by
  rw [show fixedTemplate.take 25 = fixedTemplate.take 24 ++ [.E 4 1] by rfl,
    semRound_snoc, prefix24]
  rfl
theorem prefix26 (n m : Nat) : semRound n 6 m (fixedTemplate.take 26) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m] := by
  rw [show fixedTemplate.take 26 = fixedTemplate.take 25 ++ [.and 24 25] by rfl,
    semRound_snoc, prefix25]
  rfl
theorem prefix27 (n m : Nat) : semRound n 6 m (fixedTemplate.take 27) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m] := by
  rw [show fixedTemplate.take 27 = fixedTemplate.take 26 ++ [.and 26 14] by rfl,
    semRound_snoc, prefix26]
  rfl
theorem prefix28 (n m : Nat) : semRound n 6 m (fixedTemplate.take 28) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m] := by
  rw [show fixedTemplate.take 28 = fixedTemplate.take 27 ++ [.and 27 21] by rfl,
    semRound_snoc, prefix27]
  rfl
theorem prefix29 (n m : Nat) : semRound n 6 m (fixedTemplate.take 29) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m] := by
  rw [show fixedTemplate.take 29 = fixedTemplate.take 28 ++ [.lt 3 5] by rfl,
    semRound_snoc, prefix28]
  rfl
theorem prefix30 (n m : Nat) : semRound n 6 m (fixedTemplate.take 30) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m] := by
  rw [show fixedTemplate.take 30 = fixedTemplate.take 29 ++ [.and 28 29] by rfl,
    semRound_snoc, prefix29]
  rfl
theorem prefix31 (n m : Nat) : semRound n 6 m (fixedTemplate.take 31) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m] := by
  rw [show fixedTemplate.take 31 = fixedTemplate.take 30 ++ [.E 1 5] by rfl,
    semRound_snoc, prefix30]
  rfl
theorem prefix32 (n m : Nat) : semRound n 6 m (fixedTemplate.take 32) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m] := by
  rw [show fixedTemplate.take 32 = fixedTemplate.take 31 ++ [.E 2 5] by rfl,
    semRound_snoc, prefix31]
  rfl
theorem prefix33 (n m : Nat) : semRound n 6 m (fixedTemplate.take 33) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m] := by
  rw [show fixedTemplate.take 33 = fixedTemplate.take 32 ++ [.E 3 5] by rfl,
    semRound_snoc, prefix32]
  rfl
theorem prefix34 (n m : Nat) : semRound n 6 m (fixedTemplate.take 34) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m] := by
  rw [show fixedTemplate.take 34 = fixedTemplate.take 33 ++ [.or 31 32] by rfl,
    semRound_snoc, prefix33]
  rfl
theorem prefix35 (n m : Nat) : semRound n 6 m (fixedTemplate.take 35) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m] := by
  rw [show fixedTemplate.take 35 = fixedTemplate.take 34 ++ [.or 34 33] by rfl,
    semRound_snoc, prefix34]
  rfl
theorem prefix36 (n m : Nat) : semRound n 6 m (fixedTemplate.take 36) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m] := by
  rw [show fixedTemplate.take 36 = fixedTemplate.take 35 ++ [.and 31 32] by rfl,
    semRound_snoc, prefix35]
  rfl
theorem prefix37 (n m : Nat) : semRound n 6 m (fixedTemplate.take 37) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m] := by
  rw [show fixedTemplate.take 37 = fixedTemplate.take 36 ++ [.not 36] by rfl,
    semRound_snoc, prefix36]
  rfl
theorem prefix38 (n m : Nat) : semRound n 6 m (fixedTemplate.take 38) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m] := by
  rw [show fixedTemplate.take 38 = fixedTemplate.take 37 ++ [.and 31 33] by rfl,
    semRound_snoc, prefix37]
  rfl
theorem prefix39 (n m : Nat) : semRound n 6 m (fixedTemplate.take 39) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m] := by
  rw [show fixedTemplate.take 39 = fixedTemplate.take 38 ++ [.not 38] by rfl,
    semRound_snoc, prefix38]
  rfl
theorem prefix40 (n m : Nat) : semRound n 6 m (fixedTemplate.take 40) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m] := by
  rw [show fixedTemplate.take 40 = fixedTemplate.take 39 ++ [.and 32 33] by rfl,
    semRound_snoc, prefix39]
  rfl
theorem prefix41 (n m : Nat) : semRound n 6 m (fixedTemplate.take 41) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m] := by
  rw [show fixedTemplate.take 41 = fixedTemplate.take 40 ++ [.not 40] by rfl,
    semRound_snoc, prefix40]
  rfl
theorem prefix42 (n m : Nat) : semRound n 6 m (fixedTemplate.take 42) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m] := by
  rw [show fixedTemplate.take 42 = fixedTemplate.take 41 ++ [.and 35 37] by rfl,
    semRound_snoc, prefix41]
  rfl
theorem prefix43 (n m : Nat) : semRound n 6 m (fixedTemplate.take 43) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m] := by
  rw [show fixedTemplate.take 43 = fixedTemplate.take 42 ++ [.and 42 39] by rfl,
    semRound_snoc, prefix42]
  rfl
theorem prefix44 (n m : Nat) : semRound n 6 m (fixedTemplate.take 44) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m, pred44 n m] := by
  rw [show fixedTemplate.take 44 = fixedTemplate.take 43 ++ [.and 43 41] by rfl,
    semRound_snoc, prefix43]
  rfl
theorem prefix45 (n m : Nat) : semRound n 6 m (fixedTemplate.take 45) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m, pred44 n m, pred45 n m] := by
  rw [show fixedTemplate.take 45 = fixedTemplate.take 44 ++ [.not 30] by rfl,
    semRound_snoc, prefix44]
  rfl
theorem prefix46 (n m : Nat) : semRound n 6 m (fixedTemplate.take 46) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m, pred44 n m, pred45 n m, pred46 n m] := by
  rw [show fixedTemplate.take 46 = fixedTemplate.take 45 ++ [.or 45 44] by rfl,
    semRound_snoc, prefix45]
  rfl
theorem prefix47 (n m : Nat) : semRound n 6 m (fixedTemplate.take 47) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m, pred44 n m, pred45 n m, pred46 n m, pred47 n m] := by
  rw [show fixedTemplate.take 47 = fixedTemplate.take 46 ++ [.lt 4 2] by rfl,
    semRound_snoc, prefix46]
  rfl
theorem prefix48 (n m : Nat) : semRound n 6 m (fixedTemplate.take 48) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m, pred44 n m, pred45 n m, pred46 n m, pred47 n m, pred48 n m] := by
  rw [show fixedTemplate.take 48 = fixedTemplate.take 47 ++ [.lt 2 5] by rfl,
    semRound_snoc, prefix47]
  rfl
theorem prefix49 (n m : Nat) : semRound n 6 m (fixedTemplate.take 49) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m, pred44 n m, pred45 n m, pred46 n m, pred47 n m, pred48 n m, pred49 n m] := by
  rw [show fixedTemplate.take 49 = fixedTemplate.take 48 ++ [.and 47 48] by rfl,
    semRound_snoc, prefix48]
  rfl
theorem prefix50 (n m : Nat) : semRound n 6 m (fixedTemplate.take 50) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m, pred44 n m, pred45 n m, pred46 n m, pred47 n m, pred48 n m, pred49 n m, pred50 n m] := by
  rw [show fixedTemplate.take 50 = fixedTemplate.take 49 ++ [.and 24 49] by rfl,
    semRound_snoc, prefix49]
  rfl
theorem prefix51 (n m : Nat) : semRound n 6 m (fixedTemplate.take 51) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m, pred44 n m, pred45 n m, pred46 n m, pred47 n m, pred48 n m, pred49 n m, pred50 n m, pred51 n m] := by
  rw [show fixedTemplate.take 51 = fixedTemplate.take 50 ++ [.E 1 2] by rfl,
    semRound_snoc, prefix50]
  rfl
theorem prefix52 (n m : Nat) : semRound n 6 m (fixedTemplate.take 52) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m, pred44 n m, pred45 n m, pred46 n m, pred47 n m, pred48 n m, pred49 n m, pred50 n m, pred51 n m, pred52 n m] := by
  rw [show fixedTemplate.take 52 = fixedTemplate.take 51 ++ [.and 50 51] by rfl,
    semRound_snoc, prefix51]
  rfl
theorem prefix53 (n m : Nat) : semRound n 6 m (fixedTemplate.take 53) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m, pred44 n m, pred45 n m, pred46 n m, pred47 n m, pred48 n m, pred49 n m, pred50 n m, pred51 n m, pred52 n m, pred53 n m] := by
  rw [show fixedTemplate.take 53 = fixedTemplate.take 52 ++ [.and 31 32] by rfl,
    semRound_snoc, prefix52]
  rfl
theorem prefix54 (n m : Nat) : semRound n 6 m (fixedTemplate.take 54) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m, pred44 n m, pred45 n m, pred46 n m, pred47 n m, pred48 n m, pred49 n m, pred50 n m, pred51 n m, pred52 n m, pred53 n m, pred54 n m] := by
  rw [show fixedTemplate.take 54 = fixedTemplate.take 53 ++ [.not 53] by rfl,
    semRound_snoc, prefix53]
  rfl
theorem prefix55 (n m : Nat) : semRound n 6 m (fixedTemplate.take 55) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m, pred44 n m, pred45 n m, pred46 n m, pred47 n m, pred48 n m, pred49 n m, pred50 n m, pred51 n m, pred52 n m, pred53 n m, pred54 n m, pred55 n m] := by
  rw [show fixedTemplate.take 55 = fixedTemplate.take 54 ++ [.not 52] by rfl,
    semRound_snoc, prefix54]
  rfl
theorem prefix56 (n m : Nat) : semRound n 6 m (fixedTemplate.take 56) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m, pred44 n m, pred45 n m, pred46 n m, pred47 n m, pred48 n m, pred49 n m, pred50 n m, pred51 n m, pred52 n m, pred53 n m, pred54 n m, pred55 n m, pred56 n m] := by
  rw [show fixedTemplate.take 56 = fixedTemplate.take 55 ++ [.or 55 54] by rfl,
    semRound_snoc, prefix55]
  rfl
theorem prefix57 (n m : Nat) : semRound n 6 m (fixedTemplate.take 57) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m, pred44 n m, pred45 n m, pred46 n m, pred47 n m, pred48 n m, pred49 n m, pred50 n m, pred51 n m, pred52 n m, pred53 n m, pred54 n m, pred55 n m, pred56 n m, pred57 n m] := by
  rw [show fixedTemplate.take 57 = fixedTemplate.take 56 ++ [.and 46 56] by rfl,
    semRound_snoc, prefix56]
  rfl
theorem prefix58 (n m : Nat) : semRound n 6 m (fixedTemplate.take 58) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m, pred44 n m, pred45 n m, pred46 n m, pred47 n m, pred48 n m, pred49 n m, pred50 n m, pred51 n m, pred52 n m, pred53 n m, pred54 n m, pred55 n m, pred56 n m, pred57 n m, pred58 n m] := by
  rw [show fixedTemplate.take 58 = fixedTemplate.take 57 ++ [.not 7] by rfl,
    semRound_snoc, prefix57]
  rfl
theorem prefix59 (n m : Nat) : semRound n 6 m (fixedTemplate.take 59) = [pred1 n m, pred2 n m, pred3 n m, pred4 n m, pred5 n m, pred6 n m, pred7 n m, pred8 n m, pred9 n m, pred10 n m, pred11 n m, pred12 n m, pred13 n m, pred14 n m, pred15 n m, pred16 n m, pred17 n m, pred18 n m, pred19 n m, pred20 n m, pred21 n m, pred22 n m, pred23 n m, pred24 n m, pred25 n m, pred26 n m, pred27 n m, pred28 n m, pred29 n m, pred30 n m, pred31 n m, pred32 n m, pred33 n m, pred34 n m, pred35 n m, pred36 n m, pred37 n m, pred38 n m, pred39 n m, pred40 n m, pred41 n m, pred42 n m, pred43 n m, pred44 n m, pred45 n m, pred46 n m, pred47 n m, pred48 n m, pred49 n m, pred50 n m, pred51 n m, pred52 n m, pred53 n m, pred54 n m, pred55 n m, pred56 n m, pred57 n m, pred58 n m, pred59 n m] := by
  rw [show fixedTemplate.take 59 = fixedTemplate.take 58 ++ [.or 58 57] by rfl,
    semRound_snoc, prefix58]
  rfl
end Projection

/- ===== PredCertificate.lean ===== -/

namespace Projection
open PEqualNP.UniformTemplate

theorem pred3_spec (n m : Nat) (f : Fin 6 → Fin n) :
    pred3 n m f ↔ IsFirst (f 3) := by
  simp [pred3, pred2, pred1, coord, Function.update, IsFirst]

theorem pred6_spec (n m : Nat) (f : Fin 6 → Fin n) :
    pred6 n m f ↔ IsLast (f 4) := by
  simp [pred6, pred5, pred4, coord, Function.update, IsLast]

theorem pred14_spec (n m : Nat) (f : Fin 6 → Fin n) :
    pred14 n m f ↔ IsSucc (f 0) (f 1) := by
  simp [pred14, pred13, pred12, pred11, pred10, pred9, pred8,
    coord, Function.update, IsSucc]

theorem pred21_spec (n m : Nat) (f : Fin 6 → Fin n) :
    pred21 n m f ↔ IsSucc (f 1) (f 2) := by
  simp [pred21, pred20, pred19, pred18, pred17, pred16, pred15,
    coord, Function.update, IsSucc]

theorem pred59_spec (n m : Nat) (f : Fin 6 → Fin n) :
    pred59 n m f ↔ CertificateAt m (f 0) (f 1) (f 2) (f 3) (f 4) := by
  classical
  simp only [pred59, pred58, pred57, pred56, pred55, pred54, pred53, pred52,
    pred51, pred50, pred49, pred48, pred47, pred46, pred45, pred44, pred43,
    pred42, pred41, pred40, pred39, pred38, pred37, pred36, pred35, pred34,
    pred33, pred32, pred31, pred30, pred29, pred28, pred27, pred26, pred25,
    pred24, pred23, pred22, pred21_spec, pred14_spec, pred7, pred3_spec, pred6_spec]
  simp [coord, CertificateAt, ExactlyOne, imp_iff_not_or, and_assoc]

end Projection

/- ===== Template.lean ===== -/

namespace Projection
open PEqualNP.UniformTemplate


theorem fixedTemplate_good : ∀ rl ∈ fixedTemplate, Good 6 rl := by
  simp [fixedTemplate, Good]

theorem fixedTemplate_semantics (n m : Nat) (f : Fin 6 → Fin n) :
    semGet (semRound n 6 m fixedTemplate) fixedTemplate.length f ↔
      CertificateAt m (f 0) (f 1) (f 2) (f 3) (f 4) := by
  classical
  have hround := prefix59 n m
  rw [show fixedTemplate.take 59 = fixedTemplate by rfl] at hround
  rw [fixedTemplate_length, hround]
  change pred59 n m f ↔ _
  exact pred59_spec n m f

theorem fixedTemplate_answer (n m : Nat) (hn : 0 < n) :
    answer n 6 m fixedTemplate = true ↔ TemplateCertificate n m := by
  refine (answer_semantics n 6 m fixedTemplate hn (by simp [fixedTemplate]) fixedTemplate_good).trans ?_
  refine (forall_congr' (fun f => fixedTemplate_semantics n m f)).trans ?_
  constructor
  · intro h x y z a l
    let f : Fin 6 → Fin n := fun i =>
      if i = 0 then x else if i = 1 then y else if i = 2 then z else
        if i = 3 then a else if i = 4 then l else x
    simpa [f] using h f
  · intro h f
    exact h (f 0) (f 1) (f 2) (f 3) (f 4)

end Projection

/- ===== CertificateBridge.lean ===== -/

namespace Projection
open PEqualNP.UniformTemplate

private def slotVertex {n : Nat} (u : Fin n) (c : Fin 3) : Fin (size n + 1) :=
  ⟨slot u c, Nat.lt_trans (slot_lt u.isLt c.isLt) (Nat.lt_succ_self _)⟩
private def firstVertex (n : Nat) : Fin (size n + 1) := ⟨0, by simp [size]⟩
private def lastVertex (n : Nat) : Fin (size n + 1) := ⟨size n, Nat.lt_succ_self _⟩

private theorem endpoints (n : Nat) : IsFirst (firstVertex n) ∧ IsLast (lastVertex n) := by
  simp [isFirst_iff, isLast_iff, firstVertex, lastVertex]

private theorem selected_slot (n m S : Nat) (u : Fin n) (c : Fin 3) :
    adj (appendMask (size n) (encode n m) S) (slotVertex u c).val (lastVertex n).val =
      S.testBit (slot u c) :=
  append_last _ _ _ _ (encode_bound n m) (slot_lt u.isLt c.isLt)

private theorem triple_guard (n m S : Nat) (u : Fin n) :
    (((((firstVertex n).val < (slotVertex u 0).val ∧
         (slotVertex u 0).val < (lastVertex n).val) ∧
         adj (appendMask (size n) (encode n m) S) (firstVertex n).val (slotVertex u 0).val = true) ∧
       IsSucc (slotVertex u 0) (slotVertex u 1)) ∧
       IsSucc (slotVertex u 1) (slotVertex u 2)) ∧
       (slotVertex u 2).val < (lastVertex n).val := by
  have he : adj (appendMask (size n) (encode n m) S) 0 (slot u 0) = true := by
    rw [append_old _ _ _ _ _ (by simp [size]) (slot_lt u.isLt (by decide)),
      encode_anchor n m u 0 u.isLt (by decide)]
    rfl
  refine ⟨⟨⟨⟨⟨slot_pos _ _, slot_lt u.isLt (by decide)⟩, he⟩, ?_⟩, ?_⟩, slot_lt u.isLt (by decide)⟩
  · rw [isSucc_iff]
    simp [slotVertex, slot]
  · rw [isSucc_iff]
    simp [slotVertex, slot]

/-- The fixed first-order verifier checks precisely a legal slot-selection certificate. -/
theorem certificate_iff_slots (n m S : Nat) :
    TemplateCertificate (size n + 1) (appendMask (size n) (encode n m) S) ↔
      SlotCertificate n m S := by
  constructor
  · intro h
    constructor
    · intro u
      have ht := (h (slotVertex u 0) (slotVertex u 1) (slotVertex u 2)
        (firstVertex n) (lastVertex n) (endpoints n)).1 (triple_guard n m S u)
      rw [selected_slot, selected_slot, selected_slot] at ht
      rw [unique_three_iff]
      simpa only [ExactlyOne, and_assoc, or_assoc] using ht
    · intro u v c he ⟨hu, hv⟩
      have ht := (h (slotVertex u c) (slotVertex v c) (slotVertex u c)
        (firstVertex n) (lastVertex n) (endpoints n)).2
      have hedge : adj (appendMask (size n) (encode n m) S)
          (slotVertex u c).val (slotVertex v c).val = true := by
        change adj (appendMask (size n) (encode n m) S) (slot u c) (slot v c) = true
        rw [append_old _ _ _ _ _ (slot_lt u.isLt c.isLt) (slot_lt v.isLt c.isLt),
          encode_slots n m u v c c u.isLt v.isLt c.isLt c.isLt]
        simp [he]
      apply ht ⟨⟨⟨slot_pos _ _, slot_lt u.isLt c.isLt⟩,
        ⟨slot_pos _ _, slot_lt v.isLt c.isLt⟩⟩, hedge⟩
      simpa only [selected_slot] using And.intro hu hv
  · intro h x y z a l ⟨ha, hl⟩
    have hav : a.val = 0 := (isFirst_iff a).mp ha
    have hlv : l.val = size n := by have := (isLast_iff l).mp hl; omega
    constructor
    · rintro ⟨⟨⟨⟨⟨hax, hxl⟩, hstart⟩, hxy⟩, hyz⟩, hzl⟩
      have hx : x.val < size n := by omega
      have hz : z.val < size n := by omega
      rw [hav, append_old _ _ _ _ _ (by simp [size]) hx,
        encode_anchor_iff n m x.val hx] at hstart
      obtain ⟨u, hu, hxu⟩ := hstart
      have hyv : y.val = slot u 1 := by
        have := (isSucc_iff x y).mp hxy
        simp only [slot] at hxu ⊢
        omega
      have hzv : z.val = slot u 2 := by
        have := (isSucc_iff y z).mp hyz
        simp only [slot] at hyv ⊢
        omega
      have hy : y.val < size n := by rw [hyv]; exact slot_lt hu (by decide)
      rw [hlv, append_last _ _ _ _ (encode_bound n m) hx,
        append_last _ _ _ _ (encode_bound n m) hy,
        append_last _ _ _ _ (encode_bound n m) hz, hxu, hyv, hzv]
      have hc := (unique_three_iff (fun c : Fin 3 => S.testBit (slot u c) = true)).mp
        (h.1 ⟨u, hu⟩)
      simpa [ExactlyOne, and_assoc, or_assoc] using hc
    · rintro ⟨⟨⟨hax, hxl⟩, ⟨hay, hyl⟩⟩, he⟩ hboth
      have hx : x.val < size n := by omega
      have hy : y.val < size n := by omega
      obtain ⟨u, hu, c, hc, hxu⟩ := slot_surj (by omega : 0 < x.val) hx
      obtain ⟨v, hv, d, hd, hyv⟩ := slot_surj (by omega : 0 < y.val) hy
      rw [append_old _ _ _ _ _ hx hy, hxu, hyv,
        encode_slots n m u v c d hu hv hc hd, Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨hcd, he⟩ := he
      subst d
      rw [hlv, append_last _ _ _ _ (encode_bound n m) hx,
        append_last _ _ _ _ (encode_bound n m) hy, hxu, hyv] at hboth
      exact h.2 ⟨u, hu⟩ ⟨v, hv⟩ ⟨c, hc⟩ he hboth

end Projection

/- ===== OneProjection.lean ===== -/

namespace Projection
open PEqualNP.UniformTemplate

/-- The right-hand side of task 31fe8bfec27b, specialized to our single
fixed width-six template. This uses precisely the task's appended mask. -/
def ProjectedAcceptance (N M : Nat) : Prop :=
  ∃ S, S < 2 ^ N ∧ answer (N + 1) 6 (appendMask N M S) fixedTemplate = true

/-- The general reduction, for every graph size (including the empty graph)
and every original mask. No projection principle is assumed here. -/
theorem reduction (n m : Nat) :
    ProjectedAcceptance (size n) (encode n m) ↔ threeCol n m = true := by
  unfold ProjectedAcceptance
  simp_rw [fixedTemplate_answer (size n + 1) _ (Nat.succ_pos _), certificate_iff_slots]
  exact (threeCol_iff_slotCertificate n m).symm

/-- ONLY the one instance of projection for our fixed template.
This is a hypothesis, not a theorem proved in this file. -/
def SingleProjection : Prop :=
  ∃ (r' : Nat) (T' : List Rule), WellFormed r' true T' = true ∧
    ∀ N M : Nat, 1 ≤ N → M < 2 ^ (N * (N - 1) / 2) →
      (answer N r' M T' = true ↔ ProjectedAcceptance N M)

/-- A single projected template gives a correct three-coloring decision
procedure after our explicit graph transformation. Runtime is separate. -/
theorem single_projection_decides_threeCol (h : SingleProjection) :
    ∃ (r' : Nat) (T' : List Rule), WellFormed r' true T' = true ∧
      ∀ n m : Nat, answer (size n) r' (encode n m) T' = threeCol n m := by
  obtain ⟨r', T', hw, hp⟩ := h
  refine ⟨r', T', hw, ?_⟩
  intro n m
  apply Bool.eq_iff_iff.mpr
  exact (hp (size n) (encode n m) (by simp [size]) (encode_bound n m)).trans
    (reduction n m)

/-- The input transformation adds one anchor and three slots per vertex. -/
theorem encoded_vertex_count (n : Nat) : size n = 3 * n + 1 := rfl

/-- A checked polynomial bound on the encoded adjacency-mask bit width.
This is an output-size theorem, not a runtime theorem. -/
theorem encoded_bitwidth_bound (n : Nat) :
    size n * (size n - 1) / 2 ≤ 9 * (n + 1) ^ 2 := by
  have h := Nat.div_le_self (size n * (size n - 1)) 2
  have hs : size n - 1 = 3 * n := by simp [size]
  rw [hs] at h
  unfold size at h
  rw [hs]
  unfold size
  nlinarith

end Projection

#check Projection.fixedTemplate_wellFormed
#check Projection.fixedTemplate_noPrev
#check Projection.reduction
#check Projection.single_projection_decides_threeCol
#check Projection.encoded_bitwidth_bound
#print axioms Projection.fixedTemplate_wellFormed
#print axioms Projection.fixedTemplate_noPrev
#print axioms Projection.reduction
#print axioms Projection.single_projection_decides_threeCol
#print axioms Projection.encoded_bitwidth_bound
