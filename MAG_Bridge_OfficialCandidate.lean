import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import PEqualNP.Defs.DeMorganFormula
import PEqualNP.Defs.MetaComplexitySparse

/-! Candidate single-file proof bundle against actual upstream definitions.
The exact hub target theorem and approved namespace must be added after retrieving the task pack.
No upstream definitions are redeclared here. -/

/- Source: FormulaBridge.lean -/

/-!
# Formula projection and conjunction for sparse-query assembly

The formula type, semantics and leaf count are the unchanged OpenGoat definitions.
An input projection may put a constant or one truth-table bit in each query position.
Constants cost two leaves because the house De Morgan basis has no constant nodes.
The target has at least one variable, supplied explicitly as `base`.
-/

namespace GapMag

open PEqualNP.MetaComplexity

inductive ProjectionBit (n : ℕ) where
  | constant (b : Bool)
  | variable (i : Fin n)

def ProjectionBit.eval {n : ℕ} (p : ProjectionBit n) (x : Fin n → Bool) : Bool :=
  match p with
  | .constant b => b
  | .variable i => x i

def constantFormula {n : ℕ} (base : Fin n) (b : Bool) : DMFormula n :=
  if b then .or (.lit base true) (.lit base false)
  else .and (.lit base true) (.lit base false)

@[simp] theorem constantFormula_eval {n : ℕ} (base : Fin n) (b : Bool)
    (x : Fin n → Bool) : (constantFormula base b).eval x = b := by
  cases b <;> cases hx : x base <;> simp [constantFormula, DMFormula.eval, hx]

@[simp] theorem constantFormula_leaves {n : ℕ} (base : Fin n) (b : Bool) :
    (constantFormula base b).leaves = 2 := by
  cases b <;> rfl

def projectedLiteral {n : ℕ} (base : Fin n) (p : ProjectionBit n) (sign : Bool) :
    DMFormula n :=
  match p with
  | .constant b => constantFormula base (if sign then b else !b)
  | .variable i => .lit i sign

@[simp] theorem projectedLiteral_eval {n : ℕ} (base : Fin n)
    (p : ProjectionBit n) (sign : Bool) (x : Fin n → Bool) :
    (projectedLiteral base p sign).eval x =
      (if sign then p.eval x else !(p.eval x)) := by
  cases p <;> simp [projectedLiteral, ProjectionBit.eval, DMFormula.eval]

theorem projectedLiteral_leaves_le {n : ℕ} (base : Fin n)
    (p : ProjectionBit n) (sign : Bool) :
    (projectedLiteral base p sign).leaves ≤ 2 := by
  cases p <;> simp [projectedLiteral, DMFormula.leaves]

def projectFormula {m n : ℕ} (base : Fin n) (p : Fin m → ProjectionBit n) :
    DMFormula m → DMFormula n
  | .lit i b => projectedLiteral base (p i) b
  | .and φ ψ => .and (projectFormula base p φ) (projectFormula base p ψ)
  | .or φ ψ => .or (projectFormula base p φ) (projectFormula base p ψ)

@[simp] theorem projectFormula_eval {m n : ℕ} (base : Fin n)
    (p : Fin m → ProjectionBit n) (φ : DMFormula m) (x : Fin n → Bool) :
    (projectFormula base p φ).eval x = φ.eval (fun i => (p i).eval x) := by
  induction φ with
  | lit i b => simp [projectFormula, DMFormula.eval]
  | and φ ψ ihφ ihψ => simp [projectFormula, DMFormula.eval, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [projectFormula, DMFormula.eval, ihφ, ihψ]

theorem projectFormula_leaves_le {m n : ℕ} (base : Fin n)
    (p : Fin m → ProjectionBit n) (φ : DMFormula m) :
    (projectFormula base p φ).leaves ≤ 2 * φ.leaves := by
  induction φ with
  | lit i b => simpa [projectFormula, DMFormula.leaves] using
      projectedLiteral_leaves_le base (p i) b
  | and φ ψ ihφ ihψ =>
      simp only [projectFormula, DMFormula.leaves, Nat.mul_add]
      exact Nat.add_le_add ihφ ihψ
  | or φ ψ ihφ ihψ =>
      simp only [projectFormula, DMFormula.leaves, Nat.mul_add]
      exact Nat.add_le_add ihφ ihψ

/-- Conjoin exactly `q+1` formulas: the nonempty case required by the constant-free basis. -/
def andFamily {n : ℕ} : (q : ℕ) → (Fin (q + 1) → DMFormula n) → DMFormula n
  | 0, f => f 0
  | q + 1, f => .and (f 0) (andFamily q (fun i => f i.succ))

theorem andFamily_eval_true_iff {n : ℕ} (q : ℕ)
    (f : Fin (q + 1) → DMFormula n) (x : Fin n → Bool) :
    (andFamily q f).eval x = true ↔ ∀ i, (f i).eval x = true := by
  induction q with
  | zero => simp [andFamily, Fin.forall_fin_one]
  | succ q ih =>
      simp only [andFamily, DMFormula.eval, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hzero, hsucc⟩ i
        exact Fin.cases hzero hsucc i
      · intro hall
        exact ⟨hall 0, fun i => hall i.succ⟩

theorem andFamily_leaves {n : ℕ} (q : ℕ)
    (f : Fin (q + 1) → DMFormula n) :
    (andFamily q f).leaves = ∑ i, (f i).leaves := by
  induction q with
  | zero => simp [andFamily]
  | succ q ih =>
      simp only [andFamily, DMFormula.leaves, ih, Fin.sum_univ_succ]

theorem andFamily_leaves_le {n : ℕ} (q L : ℕ)
    (f : Fin (q + 1) → DMFormula n) (h : ∀ i, (f i).leaves ≤ L) :
    (andFamily q f).leaves ≤ (q + 1) * L := by
  rw [andFamily_leaves]
  calc
    ∑ i, (f i).leaves ≤ ∑ _i : Fin (q + 1), L :=
      Finset.sum_le_sum fun i _ => h i
    _ = (q + 1) * L := by simp

/-- Project each sparse query into the truth table, then AND all query answers.
The only hypotheses are the per-query formula bound and the bit projections.
No shrinker or density assumption is built into this assembly theorem. -/
theorem projection_and_assembly {m n : ℕ} (base : Fin n) (q L : ℕ)
    (p : Fin (q + 1) → Fin m → ProjectionBit n)
    (f : Fin (q + 1) → DMFormula m) (h : ∀ j, (f j).leaves ≤ L) :
    ∃ g : DMFormula n, g.leaves ≤ 2 * (q + 1) * L ∧
      ∀ x, g.eval x = true ↔
        ∀ j, (f j).eval (fun i => (p j i).eval x) = true := by
  refine ⟨andFamily q (fun j => projectFormula base (p j) (f j)), ?_, ?_⟩
  · calc
      (andFamily q (fun j => projectFormula base (p j) (f j))).leaves
          ≤ (q + 1) * (2 * L) :=
        andFamily_leaves_le q (2 * L) _ fun j =>
          (projectFormula_leaves_le base (p j) (f j)).trans (Nat.mul_le_mul_left 2 (h j))
      _ = 2 * (q + 1) * L := by ring
  · intro x
    simpa using andFamily_eval_true_iff q
      (fun j => projectFormula base (p j) (f j)) x

/-- The same assembly theorem with an arbitrary positive number of queries. -/
theorem projection_and_assembly_of_pos {m n : ℕ} (base : Fin n) (count L : ℕ)
    (hcount : 0 < count) (p : Fin count → Fin m → ProjectionBit n)
    (f : Fin count → DMFormula m) (h : ∀ j, (f j).leaves ≤ L) :
    ∃ g : DMFormula n, g.leaves ≤ 2 * count * L ∧
      ∀ x, g.eval x = true ↔
        ∀ j, (f j).eval (fun i => (p j i).eval x) = true := by
  cases count with
  | zero => exact (Nat.not_lt_zero _ hcount).elim
  | succ q => exact projection_and_assembly base q L p f h

end GapMag

/- Source: SamplingBridge.lean -/

/-!
Finite sampling bridge for gap problems.
The construction is nonuniform: the separating sample lists may depend on the
finite concept class and parameters, but not on the input truth table.
No random-restriction or promise-preservation premise is assumed.
-/
namespace GapMag

open Finset

/-- All length-k lists whose entries lie in A (repetitions allowed). -/
def allIn {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) (k : ℕ) :
    Finset (Fin k → α) := univ.filter fun q => ∀ i, q i ∈ A

@[simp] theorem mem_allIn {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (k : ℕ) (q : Fin k → α) :
    q ∈ allIn A k ↔ ∀ i, q i ∈ A := by simp [allIn]

/-- Exact product count, with no independence axiom. -/
theorem card_allIn {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (k : ℕ) : (allIn A k).card = A.card ^ k := by
  classical
  let e : ↥(allIn A k) ≃ (Fin k → ↥A) :=
    { toFun := fun q i => ⟨q.val i, (mem_allIn A k q.val).mp q.property i⟩
      invFun := fun q => ⟨fun i => (q i).val, (mem_allIn A k _).mpr (fun i => (q i).property)⟩
      left_inv := fun q => by rfl
      right_inv := fun q => by rfl }
  calc
    (allIn A k).card = Fintype.card ↥(allIn A k) := (Fintype.card_coe _).symm
    _ = Fintype.card (Fin k → ↥A) := Fintype.card_congr e
    _ = A.card ^ k := by simp

/-- A single sample list accepts f when one concept agrees at every sampled point. -/
def sampleAccept {N : ℕ} (F : Finset (Fin N → Bool)) (t : ℕ)
    (f : Fin N → Bool) : Finset (Fin t → Fin N) :=
  F.biUnion fun g => allIn (univ.filter fun i => f i = g i) t

@[simp] theorem mem_sampleAccept {N : ℕ} (F : Finset (Fin N → Bool)) (t : ℕ)
    (f : Fin N → Bool) (q : Fin t → Fin N) :
    q ∈ sampleAccept F t f ↔ ∃ g ∈ F, ∀ j, f (q j) = g (q j) := by
  simp [sampleAccept, allIn]

/-- Union bound for one sample list, assuming an agreement-count upper bound. -/
theorem sampleAccept_card_le {N t a : ℕ} (F : Finset (Fin N → Bool))
    (f : Fin N → Bool)
    (h : ∀ g ∈ F, (univ.filter fun i => f i = g i).card ≤ a) :
    (sampleAccept F t f).card ≤ F.card * a ^ t := by
  apply Finset.card_biUnion_le_card_mul
  intro g hg
  rw [card_allIn]
  exact pow_le_pow_left' (h g hg) t

/-- Integer Hamming distance; d in all following statements is a count, not a fraction. -/
def distance {N : ℕ} (f g : Fin N → Bool) : ℕ :=
  (univ.filter fun i => f i ≠ g i).card

theorem agreement_card_le_of_distance {N d : ℕ} (f g : Fin N → Bool)
    (h : d ≤ distance f g) :
    (univ.filter fun i => f i = g i).card ≤ N - d := by
  have he := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin N))) (p := fun i => f i = g i)
  have he' : (univ.filter fun i => f i = g i).card + distance f g = N := by
    simpa [distance] using he
  omega

/-- Simultaneous finite hitting: each bad input has at most K accepting tests.
If all bad k-tuples occupy less than the full test space, some fixed tuple
rejects every bad input. -/
theorem exists_separating_tests {X Q : Type*} [Fintype X] [Fintype Q]
    [DecidableEq X] [DecidableEq Q] (bad : Finset X) (accepts : X → Finset Q)
    (K k : ℕ) (hsmall : ∀ f ∈ bad, (accepts f).card ≤ K)
    (hbudget : bad.card * K ^ k < (Fintype.card Q) ^ k) :
    ∃ tests : Fin k → Q, ∀ f ∈ bad, ∃ j, tests j ∉ accepts f := by
  classical
  let failures := bad.biUnion fun f => allIn (accepts f) k
  have hcount : failures.card ≤ bad.card * K ^ k := by
    apply Finset.card_biUnion_le_card_mul
    intro f hf
    rw [card_allIn]
    exact pow_le_pow_left' (hsmall f hf) k
  have hproper : failures.card < (univ : Finset (Fin k → Q)).card := by
    simpa [Fintype.card_fun] using lt_of_le_of_lt hcount hbudget
  obtain ⟨tests, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hproper
  refine ⟨tests, ?_⟩
  intro f hf
  by_contra hn
  push Not at hn
  apply hnot
  exact Finset.mem_biUnion.mpr ⟨f, hf, (mem_allIn _ _ _).mpr hn⟩

/-- Unconditional existence of fixed sample lists, from an explicit integer
counting inequality. The same lists work for every truth table. -/
theorem exists_gap_samples {N d t k : ℕ} (F : Finset (Fin N → Bool))
    (hbudget : 2 ^ N * (F.card * (N - d) ^ t) ^ k < (N ^ t) ^ k) :
    ∃ samples : Fin k → Fin t → Fin N,
      (∀ f ∈ F, ∀ j, ∃ g ∈ F, ∀ u, f (samples j u) = g (samples j u)) ∧
      (∀ f : Fin N → Bool, (∀ g ∈ F, d ≤ distance f g) →
        ∃ j, ¬ ∃ g ∈ F, ∀ u, f (samples j u) = g (samples j u)) := by
  classical
  let bad : Finset (Fin N → Bool) := univ.filter fun f => ∀ g ∈ F, d ≤ distance f g
  have hb : bad.card ≤ 2 ^ N := by
    calc
      bad.card ≤ (univ : Finset (Fin N → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ N := by simp
  have hsmall : ∀ f ∈ bad, (sampleAccept F t f).card ≤ F.card * (N-d)^t := by
    intro f hf
    apply sampleAccept_card_le
    intro g hg
    exact agreement_card_le_of_distance f g ((Finset.mem_filter.mp hf).2 g hg)
  have hbudget' : bad.card * (F.card * (N-d)^t)^k <
      Fintype.card (Fin t → Fin N) ^ k := by
    calc
      bad.card * (F.card * (N-d)^t)^k ≤ 2^N * (F.card * (N-d)^t)^k := Nat.mul_le_mul_right _ hb
      _ < (N^t)^k := hbudget
      _ = _ := by simp
  obtain ⟨samples, hs⟩ := exists_separating_tests bad (sampleAccept F t)
    (F.card * (N-d)^t) k hsmall hbudget'
  refine ⟨samples, ?_, ?_⟩
  · intro f hf j
    exact ⟨f, hf, fun _ => rfl⟩
  · intro f hf
    obtain ⟨j, hj⟩ := hs f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
    exact ⟨j, by simpa only [mem_sampleAccept] using hj⟩

/-- At most N tests suffice when each test has failure density at most 1/4.
This is the factor needed for the record's 2N-leaf-overhead bridge. -/
theorem exists_gap_samples_N {N d t : ℕ} (F : Finset (Fin N → Bool))
    (hN : 0 < N) (hsample : 4 * F.card * (N-d)^t ≤ N^t) :
    ∃ samples : Fin N → Fin t → Fin N,
      (∀ f ∈ F, ∀ j, ∃ g ∈ F, ∀ u, f (samples j u) = g (samples j u)) ∧
      (∀ f : Fin N → Bool, (∀ g ∈ F, d ≤ distance f g) →
        ∃ j, ¬ ∃ g ∈ F, ∀ u, f (samples j u) = g (samples j u)) := by
  apply exists_gap_samples
  have hpos : 0 < N^t := pow_pos hN t
  have hfour : 4 * (F.card * (N-d)^t) ≤ N^t := by
    simpa [Nat.mul_assoc] using hsample
  have htwo : 2 * (F.card * (N-d)^t) < N^t := by omega
  calc
    2^N * (F.card * (N-d)^t)^N = (2 * (F.card * (N-d)^t))^N := (mul_pow 2 (F.card * (N-d)^t) N).symm
    _ < (N^t)^N := Nat.pow_lt_pow_left htwo (Nat.ne_of_gt hN)

end GapMag

/- Source: SparseEncoding.lean -/

/-! The actual sparse partial MCSP code is a projection of a full truth table.
The parser uniqueness lemmas are essential: language membership existentially
quantifies its headers and rows, so merely providing the intended rows proves
only the easy direction. -/
namespace GapMag
open PEqualNP.MetaComplexity

def sparseCode (n s : ℕ) (rows : List ((Fin n → Bool) × Bool)) : List Bool :=
  List.replicate s true ++ false :: (List.replicate n true ++ false :: encodeRows n rows)

def sampleRows {n : ℕ} (points : List (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) : List ((Fin n → Bool) × Bool) :=
  points.map fun x => (x, f x)

def sampleCode {n : ℕ} (s : ℕ) (points : List (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) : List Bool :=
  sparseCode n s (sampleRows points f)

theorem encodeRows_length (n : ℕ) (rows : List ((Fin n → Bool) × Bool)) :
    (encodeRows n rows).length = rows.length * (n + 1) := by
  induction rows with
  | nil => simp [encodeRows]
  | cons r rows ih =>
    change ((List.ofFn r.1 ++ [r.2]) ++ encodeRows n rows).length =
      (rows.length + 1) * (n + 1)
    simp only [List.length_append, List.length_ofFn, List.length_singleton, ih]
    ring

theorem sparseCode_length (n s : ℕ) (rows : List ((Fin n → Bool) × Bool)) :
    (sparseCode n s rows).length = s + n + 2 + rows.length * (n + 1) := by
  simp only [sparseCode, List.length_append, List.length_replicate,
    List.length_cons, encodeRows_length]
  omega

theorem sampleCode_length {n : ℕ} (s : ℕ) (points : List (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) :
    (sampleCode s points f).length = s + n + 2 + points.length * (n + 1) := by
  simp [sampleCode, sparseCode_length, sampleRows]

/-- Two unary headers terminated by `false` have unique boundaries. -/
theorem unary_header_injective (a b : ℕ) (u v : List Bool)
    (h : List.replicate a true ++ false :: u =
      List.replicate b true ++ false :: v) : a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using h
    | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [List.replicate_succ] at h
    | succ b =>
      have hh : List.replicate a true ++ false :: u =
          List.replicate b true ++ false :: v := by simpa [List.replicate_succ] using h
      obtain ⟨hab, huv⟩ := ih b hh
      exact ⟨congrArg Nat.succ hab, huv⟩

/-- Fixed row width makes the entire row sequence uniquely decodable. -/
theorem encodeRows_injective (n : ℕ) : Function.Injective (encodeRows n) := by
  intro rows rows' h
  induction rows generalizing rows' with
  | nil =>
    have hl := congrArg List.length h
    rw [encodeRows_length, encodeRows_length] at hl
    have hz : rows'.length = 0 := by
      have hh : rows'.length * (n + 1) = 0 := by simpa using hl.symm
      exact (Nat.mul_eq_zero.mp hh).resolve_right (by omega)
    exact (List.length_eq_zero_iff.mp hz).symm
  | cons r rows ih =>
    cases rows' with
    | nil =>
      have hl := congrArg List.length h
      rw [encodeRows_length, encodeRows_length] at hl
      simp at hl
    | cons r' rows' =>
      change (List.ofFn r.1 ++ [r.2]) ++ encodeRows n rows =
        (List.ofFn r'.1 ++ [r'.2]) ++ encodeRows n rows' at h
      obtain ⟨hrow, hrest⟩ := List.append_inj h (by simp)
      obtain ⟨hpoint, hlabel⟩ := List.append_inj hrow (by simp)
      have hp : r.1 = r'.1 := List.ofFn_inj.mp hpoint
      have hb : r.2 = r'.2 := by simpa using hlabel
      have hr : r = r' := Prod.ext hp hb
      rw [hr, ih hrest]

/-- Exact language membership, with both headers and all rows uniquely parsed. -/
theorem sparseCode_mem_iff (n s : ℕ) (rows : List ((Fin n → Bool) × Bool)) :
    sparseCode n s rows ∈ SparsePartialMCSP ↔
      ∃ g : (Fin n → Bool) → Bool,
        (∀ r ∈ rows, g r.1 = r.2) ∧ HasCircuitSize n g s := by
  constructor
  · rintro ⟨m, s', rows', hcode, g, hrows, hsize⟩
    obtain ⟨hs, htail⟩ := unary_header_injective s s'
      (List.replicate n true ++ false :: encodeRows n rows)
      (List.replicate m true ++ false :: encodeRows m rows') hcode
    subst s'
    obtain ⟨hn, hbody⟩ := unary_header_injective n m
      (encodeRows n rows) (encodeRows m rows') htail
    subst m
    have hr : rows = rows' := encodeRows_injective n hbody
    subst rows'
    exact ⟨g, hrows, hsize⟩
  · rintro ⟨g, hrows, hsize⟩
    exact ⟨n, s, rows, rfl, g, hrows, hsize⟩

/-- A sampled instance accepts precisely when some small circuit matches its labels. -/
theorem sampleCode_mem_iff {n : ℕ} (s : ℕ) (points : List (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) :
    sampleCode s points f ∈ SparsePartialMCSP ↔
      ∃ g : (Fin n → Bool) → Bool,
        HasCircuitSize n g s ∧ ∀ x ∈ points, g x = f x := by
  simp only [sampleCode, sparseCode_mem_iff, sampleRows, List.forall_mem_map,
    ]
  exact exists_congr fun g => and_comm

/-- Syntactic projection code: addresses and headers are constants; labels are variables. -/
def sampleProjection {n N : ℕ} (s : ℕ) (index : (Fin n → Bool) → Fin N)
    (points : List (Fin n → Bool)) : List (ProjectionBit N) :=
  List.replicate s (.constant true) ++ .constant false ::
    (List.replicate n (.constant true) ++ .constant false ::
      points.flatMap fun x => (List.ofFn x).map ProjectionBit.constant ++
        [ProjectionBit.variable (index x)])

theorem sampleProjection_eval {n N : ℕ} (s : ℕ)
    (index : (Fin n → Bool) → Fin N) (points : List (Fin n → Bool))
    (table : Fin N → Bool) :
    (sampleProjection s index points).map (fun p => p.eval table) =
      sampleCode s points (fun x => table (index x)) := by
  simp [sampleProjection, sampleCode, sparseCode, sampleRows, encodeRows,
    List.flatMap_map, List.map_flatMap, ProjectionBit.eval, Function.comp_def]

theorem sampleProjection_length {n N : ℕ} (s : ℕ)
    (index : (Fin n → Bool) → Fin N) (points : List (Fin n → Bool)) :
    (sampleProjection s index points).length =
      s + n + 2 + points.length * (n + 1) := by
  have h := congrArg List.length (sampleProjection_eval s index points (fun _ => false))
  simpa only [List.length_map, sampleCode_length] using h

/-- Turn a list of projection bits into a projection indexed by its proved length. -/
theorem projection_of_list {N M : ℕ} (ps : List (ProjectionBit N))
    (hlen : ps.length = M) :
    ∃ p : Fin M → ProjectionBit N, ∀ table : Fin N → Bool,
      List.ofFn (fun i => (p i).eval table) = ps.map (fun b => b.eval table) := by
  subst M
  refine ⟨fun i => ps[i.val], ?_⟩
  intro table
  exact List.ofFn_getElem_eq_map ps (fun b => b.eval table)

/-- Every bit in the *actual upstream encoding* is a constant or one table bit. -/
theorem sampleCode_is_projection {n N : ℕ} (s : ℕ)
    (index : (Fin n → Bool) → Fin N) (points : List (Fin n → Bool)) :
    ∃ p : Fin (s + n + 2 + points.length * (n + 1)) → ProjectionBit N,
      ∀ table : Fin N → Bool,
        List.ofFn (fun i => (p i).eval table) =
          sampleCode s points (fun x => table (index x)) := by
  obtain ⟨p, hp⟩ := projection_of_list (sampleProjection s index points)
    (sampleProjection_length s index points)
  exact ⟨p, fun table => (hp table).trans (sampleProjection_eval s index points table)⟩

end GapMag

/- Source: GapMagBridge.lean -/

/-!
# Exact-record formula bridge from sparse partial MCSP to gap MCSP

All circuit and formula notions below are the unchanged upstream definitions.
The input enumeration is an arbitrary fixed bijection, so the full-table formula
is nonuniform. No efficiently computable sample family is asserted or needed.
The sample family is proved to exist by finite counting, not assumed.
-/

namespace GapMag

open PEqualNP.MetaComplexity

/-- A fixed bijection between n-bit inputs and full-table coordinates. -/
noncomputable def inputEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Fintype.equivFin (Fin n → Bool)).trans (finCongr (by simp))

noncomputable def indexedFunction {n : ℕ} (table : Fin (2 ^ n) → Bool) :
    (Fin n → Bool) → Bool := fun x => table (inputEquiv n x)

/-- The finite class contains exactly the actual record's size-s circuit functions,
written in the fixed full-table indexing. -/
noncomputable def smallCircuitTables (n s : ℕ) : Finset (Fin (2 ^ n) → Bool) := by
  classical
  exact Finset.univ.filter fun table => HasCircuitSize n (indexedFunction table) s

@[simp] theorem mem_smallCircuitTables {n s : ℕ} (table : Fin (2 ^ n) → Bool) :
    table ∈ smallCircuitTables n s ↔ HasCircuitSize n (indexedFunction table) s := by
  classical
  simp [smallCircuitTables]

/-- Correctness is required only on the YES and NO sides of the gap promise. -/
def GapCorrect (n s d : ℕ) (φ : DMFormula (2 ^ n)) : Prop :=
  (∀ f, HasCircuitSize n (indexedFunction f) s → φ.eval f = true) ∧
  (∀ f, (∀ g, HasCircuitSize n (indexedFunction g) s → d ≤ distance f g) →
    φ.eval f = false)

/-- Sparse correctness uses the *actual language* at exactly this input length. -/
def SparseFormulaCorrect (M : ℕ) (φ : DMFormula M) : Prop :=
  ∀ x, φ.eval x = true ↔ List.ofFn x ∈ SparsePartialMCSP

/-- Unary size, separator, unary arity, separator, and t rows of n+1 bits. -/
def queryLength (n s t : ℕ) : ℕ := s + n + 2 + t * (n + 1)

/-- A sampled code accepts iff a member of the actual small-circuit class agrees. -/
theorem indexed_sampleCode_mem_iff {n s t : ℕ}
    (points : Fin t → Fin (2 ^ n)) (f : Fin (2 ^ n) → Bool) :
    sampleCode s (List.ofFn fun u => (inputEquiv n).symm (points u))
        (indexedFunction f) ∈ SparsePartialMCSP ↔
      ∃ g ∈ smallCircuitTables n s, ∀ u, f (points u) = g (points u) := by
  classical
  rw [sampleCode_mem_iff]
  constructor
  · rintro ⟨g, hg, hmatch⟩
    let table : Fin (2 ^ n) → Bool := fun i => g ((inputEquiv n).symm i)
    have htable : table ∈ smallCircuitTables n s := by
      apply (mem_smallCircuitTables table).mpr
      have heq : indexedFunction table = g := by
        funext x
        exact congrArg g ((inputEquiv n).symm_apply_apply x)
      rw [heq]
      exact hg
    refine ⟨table, htable, ?_⟩
    intro u
    have hm := hmatch ((inputEquiv n).symm (points u))
      (List.mem_ofFn.mpr ⟨u, rfl⟩)
    simpa [indexedFunction, table] using hm.symm
  · rintro ⟨g, hg, hmatch⟩
    refine ⟨indexedFunction g, (mem_smallCircuitTables g).mp hg, ?_⟩
    intro x hx
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hx
    simpa [indexedFunction] using (hmatch u).symm

/-- Finite, explicit-parameter bridge. N = 2^n fixed queries suffice under the
one-query failure-density inequality. A sparse formula with L leaves yields a
gap-correct full-table formula with at most 2*N*L leaves. -/
theorem actual_record_formula_bridge (n s d t L : ℕ)
    (hsample : 4 * (smallCircuitTables n s).card * (2 ^ n - d) ^ t ≤ (2 ^ n) ^ t)
    (φ : DMFormula (queryLength n s t)) (hφ : φ.leaves ≤ L)
    (hcorrect : SparseFormulaCorrect (queryLength n s t) φ) :
    ∃ ψ : DMFormula (2 ^ n), ψ.leaves ≤ 2 * (2 ^ n) * L ∧ GapCorrect n s d ψ := by
  classical
  have hN : 0 < 2 ^ n := pow_pos (by decide) n
  obtain ⟨samples, hyes, hno⟩ := exists_gap_samples_N (smallCircuitTables n s) hN hsample
  have hproj : ∀ j : Fin (2 ^ n),
      ∃ p : Fin (queryLength n s t) → ProjectionBit (2 ^ n),
        ∀ f, List.ofFn (fun i => (p i).eval f) =
          sampleCode s (List.ofFn fun u => (inputEquiv n).symm (samples j u))
            (indexedFunction f) := by
    intro j
    obtain ⟨p₀, hp₀⟩ := sampleCode_is_projection s (inputEquiv n)
        (List.ofFn fun u => (inputEquiv n).symm (samples j u))
    have hlen : s + n + 2 +
        (List.ofFn fun u => (inputEquiv n).symm (samples j u)).length * (n + 1) =
        queryLength n s t := by simp [queryLength]
    refine ⟨fun i => p₀ (Fin.cast hlen.symm i), ?_⟩
    intro f
    exact (List.ofFn_congr hlen (fun i => (p₀ i).eval f)).symm.trans (hp₀ f)
  choose p hp using hproj
  obtain ⟨ψ, hleaves, heval⟩ := projection_and_assembly_of_pos
    (⟨0, hN⟩ : Fin (2 ^ n)) (2 ^ n) L hN p (fun _ => φ) (fun _ => hφ)
  have hsem : ∀ f, ψ.eval f = true ↔
      ∀ j, ∃ g ∈ smallCircuitTables n s, ∀ u, f (samples j u) = g (samples j u) := by
    intro f
    rw [heval]
    apply forall_congr'
    intro j
    rw [hcorrect, hp j f]
    exact indexed_sampleCode_mem_iff (samples j) f
  refine ⟨ψ, hleaves, ?_, ?_⟩
  · intro f hf
    exact (hsem f).mpr (hyes f ((mem_smallCircuitTables f).mpr hf))
  · intro f hf
    obtain ⟨j, hj⟩ := hno f (fun g hg => hf g ((mem_smallCircuitTables g).mp hg))
    apply Bool.eq_false_iff.mpr
    intro htrue
    exact hj ((hsem f).mp htrue j)

/-- Any full-table promise formula lower bound transfers with precisely the
2*N overhead to sparse partial MCSP formulas at the displayed exact length. -/
theorem actual_record_lower_bound_transfer (n s d t B : ℕ)
    (hsample : 4 * (smallCircuitTables n s).card * (2 ^ n - d) ^ t ≤ (2 ^ n) ^ t)
    (hfloor : ∀ ψ : DMFormula (2 ^ n), GapCorrect n s d ψ → B ≤ ψ.leaves)
    (φ : DMFormula (queryLength n s t))
    (hcorrect : SparseFormulaCorrect (queryLength n s t) φ) :
    B ≤ 2 * (2 ^ n) * φ.leaves := by
  obtain ⟨ψ, hsize, hgap⟩ := actual_record_formula_bridge n s d t φ.leaves
    hsample φ le_rfl hcorrect
  exact (hfloor ψ hgap).trans hsize

/-- Contrapositive form: a gap lower bound exceeding 2*N*L rules out every
L-leaf sparse formula. The gap lower bound remains an explicit hypothesis. -/
theorem no_small_sparse_formula_of_gap_floor (n s d t B L : ℕ)
    (hsample : 4 * (smallCircuitTables n s).card * (2 ^ n - d) ^ t ≤ (2 ^ n) ^ t)
    (hfloor : ∀ ψ : DMFormula (2 ^ n), GapCorrect n s d ψ → B ≤ ψ.leaves)
    (hstrict : 2 * (2 ^ n) * L < B) :
    ¬ ∃ φ : DMFormula (queryLength n s t),
      φ.leaves ≤ L ∧ SparseFormulaCorrect (queryLength n s t) φ := by
  rintro ⟨φ, hsize, hcorrect⟩
  have hbound := actual_record_lower_bound_transfer n s d t B hsample hfloor φ hcorrect
  have hmul := Nat.mul_le_mul_left (2 * (2 ^ n)) hsize
  exact (not_lt_of_ge (hbound.trans hmul)) hstrict


end GapMag


/-! Source module: SamplingStrict.lean. -/

namespace GapMag
/-- Exactly N fixed tests suffice whenever a single test has failure density
strictly below 1/2. This is the exact parameter condition in the MAG proposal. -/
theorem exists_gap_samples_N_strict {N d t : ℕ} (F : Finset (Fin N → Bool))
    (hN : 0 < N) (hsample : 2 * F.card * (N-d)^t < N^t) :
    ∃ samples : Fin N → Fin t → Fin N,
      (∀ f ∈ F, ∀ j, ∃ g ∈ F, ∀ u, f (samples j u) = g (samples j u)) ∧
      (∀ f : Fin N → Bool, (∀ g ∈ F, d ≤ distance f g) →
        ∃ j, ¬ ∃ g ∈ F, ∀ u, f (samples j u) = g (samples j u)) := by
  apply exists_gap_samples
  have htwo : 2 * (F.card * (N-d)^t) < N^t := by
    simpa [Nat.mul_assoc] using hsample
  calc
    2^N * (F.card * (N-d)^t)^N = (2 * (F.card * (N-d)^t))^N :=
      (mul_pow 2 (F.card * (N-d)^t) N).symm
    _ < (N^t)^N := Nat.pow_lt_pow_left htwo (Nat.ne_of_gt hN)


end GapMag

/-! Source module: StrictBridge.lean. -/

namespace GapMag
open PEqualNP.MetaComplexity

/-- Finite, explicit-parameter bridge. N = 2^n fixed queries suffice under the
one-query failure-density inequality. A sparse formula with L leaves yields a
gap-correct full-table formula with at most 2*N*L leaves. -/
theorem actual_record_formula_bridge_strict (n s d t L : ℕ)
    (hsample : 2 * (smallCircuitTables n s).card * (2 ^ n - d) ^ t < (2 ^ n) ^ t)
    (φ : DMFormula (queryLength n s t)) (hφ : φ.leaves ≤ L)
    (hcorrect : SparseFormulaCorrect (queryLength n s t) φ) :
    ∃ ψ : DMFormula (2 ^ n), ψ.leaves ≤ 2 * (2 ^ n) * L ∧ GapCorrect n s d ψ := by
  classical
  have hN : 0 < 2 ^ n := pow_pos (by decide) n
  obtain ⟨samples, hyes, hno⟩ := exists_gap_samples_N_strict (smallCircuitTables n s) hN hsample
  have hproj : ∀ j : Fin (2 ^ n),
      ∃ p : Fin (queryLength n s t) → ProjectionBit (2 ^ n),
        ∀ f, List.ofFn (fun i => (p i).eval f) =
          sampleCode s (List.ofFn fun u => (inputEquiv n).symm (samples j u))
            (indexedFunction f) := by
    intro j
    obtain ⟨p₀, hp₀⟩ := sampleCode_is_projection s (inputEquiv n)
        (List.ofFn fun u => (inputEquiv n).symm (samples j u))
    have hlen : s + n + 2 +
        (List.ofFn fun u => (inputEquiv n).symm (samples j u)).length * (n + 1) =
        queryLength n s t := by simp [queryLength]
    refine ⟨fun i => p₀ (Fin.cast hlen.symm i), ?_⟩
    intro f
    exact (List.ofFn_congr hlen (fun i => (p₀ i).eval f)).symm.trans (hp₀ f)
  choose p hp using hproj
  obtain ⟨ψ, hleaves, heval⟩ := projection_and_assembly_of_pos
    (⟨0, hN⟩ : Fin (2 ^ n)) (2 ^ n) L hN p (fun _ => φ) (fun _ => hφ)
  have hsem : ∀ f, ψ.eval f = true ↔
      ∀ j, ∃ g ∈ smallCircuitTables n s, ∀ u, f (samples j u) = g (samples j u) := by
    intro f
    rw [heval]
    apply forall_congr'
    intro j
    rw [hcorrect, hp j f]
    exact indexed_sampleCode_mem_iff (samples j) f
  refine ⟨ψ, hleaves, ?_, ?_⟩
  · intro f hf
    exact (hsem f).mpr (hyes f ((mem_smallCircuitTables f).mpr hf))
  · intro f hf
    obtain ⟨j, hj⟩ := hno f (fun g hg => hf g ((mem_smallCircuitTables g).mp hg))
    apply Bool.eq_false_iff.mpr
    intro htrue
    exact hj ((hsem f).mp htrue j)


end GapMag

/-! Source module: CanonicalTable.lean. -/

/-! Canonical house truth-table coordinates and exact function-count conversion. -/
namespace GapMag
open PEqualNP.MetaComplexity

theorem tableIndex_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    tableIndex x = (if x 0 then 1 else 0) + 2 * tableIndex (fun i => x i.succ) := by
  unfold tableIndex
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all [Nat.mul_comm]

theorem tableIndex_lt {n : ℕ} (x : Fin n → Bool) : tableIndex x < 2 ^ n := by
  induction n with
  | zero => simp [tableIndex]
  | succ n ih =>
    rw [tableIndex_succ, pow_succ]
    have ht := ih (fun i => x i.succ)
    split <;> omega

theorem tableIndex_injective (n : ℕ) :
    Function.Injective (@tableIndex n) := by
  induction n with
  | zero => intro x y _; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro x y h
    rw [tableIndex_succ, tableIndex_succ] at h
    have hhead : x 0 = y 0 := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp [hx, hy] at * <;> omega
    have htail : (fun i : Fin n => x i.succ) = fun i : Fin n => y i.succ := by
      apply ih
      rw [hhead] at h
      split at h <;> omega
    funext i
    refine Fin.cases hhead (fun j => congrFun htail j) i

/-- The official least-significant-bit-first indexing, with its bound proved. -/
def canonicalIndex {n : ℕ} (x : Fin n → Bool) : Fin (2 ^ n) :=
  ⟨tableIndex x, tableIndex_lt x⟩

/-- Canonical indexing is a bijection, rather than an assumed enumeration. -/
noncomputable def canonicalInputEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Equiv.ofBijective canonicalIndex (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun x y h => tableIndex_injective n (congrArg Fin.val h), by simp⟩)

@[simp] theorem canonicalInputEquiv_val {n : ℕ} (x : Fin n → Bool) :
    (canonicalInputEquiv n x).val = tableIndex x := rfl

theorem tableFun_ofFn {n : ℕ} (w : Fin (2 ^ n) → Bool) (x : Fin n → Bool) :
    tableFun n (List.ofFn w) x = w (canonicalInputEquiv n x) := by
  simp [tableFun, List.getD_eq_getElem?_getD, tableIndex_lt]
  rfl

/-- Reindex an arbitrary table into the house's canonical order. -/
noncomputable def canonicalToIndexed {n : ℕ} (w : Fin (2 ^ n) → Bool) :
    Fin (2 ^ n) → Bool := fun i => w (canonicalInputEquiv n ((inputEquiv n).symm i))

theorem indexedFunction_canonicalToIndexed {n : ℕ} (w : Fin (2 ^ n) → Bool) :
    indexedFunction (canonicalToIndexed w) = tableFun n (List.ofFn w) := by
  funext x
  simp [indexedFunction, canonicalToIndexed, tableFun_ofFn]

/-- Full tables in any fixed bijective order correspond exactly to Boolean functions. -/
noncomputable def indexedFunctionEquiv (n : ℕ) :
    (Fin (2 ^ n) → Bool) ≃ ((Fin n → Bool) → Bool) where
  toFun := indexedFunction
  invFun := fun g i => g ((inputEquiv n).symm i)
  left_inv := by intro w; funext i; simp [indexedFunction]
  right_inv := by intro g; funext x; simp [indexedFunction]

theorem smallCircuitTables_card_eq_ncard (n s : ℕ) :
    (smallCircuitTables n s).card =
      {g : (Fin n → Bool) → Bool | HasCircuitSize n g s}.ncard := by
  classical
  have himage : indexedFunction '' (smallCircuitTables n s : Set (Fin (2 ^ n) → Bool)) =
      {g : (Fin n → Bool) → Bool | HasCircuitSize n g s} := by
    ext g
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (mem_smallCircuitTables w).mp hw
    · intro hg
      refine ⟨(indexedFunctionEquiv n).symm g, ?_, ?_⟩
      · apply (mem_smallCircuitTables _).mpr
        change HasCircuitSize n ((indexedFunctionEquiv n) ((indexedFunctionEquiv n).symm g)) s
        simpa using hg
      · exact (indexedFunctionEquiv n).apply_symm_apply g
  have hinj : Function.Injective (@indexedFunction n) := (indexedFunctionEquiv n).injective
  rw [← himage, Set.InjOn.ncard_image hinj.injOn]
  simp

/-- The indexed Hamming count is the literal count of disagreeing n-bit inputs. -/
theorem distance_eq_input_ncard {n : ℕ} (f g : Fin (2 ^ n) → Bool) :
    distance f g =
      {x : Fin n → Bool | indexedFunction f x ≠ indexedFunction g x}.ncard := by
  classical
  have himage : (inputEquiv n) ''
      {x : Fin n → Bool | indexedFunction f x ≠ indexedFunction g x} =
      {i : Fin (2 ^ n) | f i ≠ g i} := by
    ext i
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hi
      refine ⟨(inputEquiv n).symm i, ?_, (inputEquiv n).apply_symm_apply i⟩
      simpa [indexedFunction] using hi
  have hfilter : (↑(Finset.univ.filter fun i => f i ≠ g i) : Set (Fin (2 ^ n))) =
      {i : Fin (2 ^ n) | f i ≠ g i} := by ext; simp
  rw [distance, ← Set.ncard_coe_finset, hfilter, ← himage,
    Set.InjOn.ncard_image (inputEquiv n).injective.injOn]

/-- Relabeling variables preserves the exact leaf count. -/
def renameFormula {m n : ℕ} (r : Fin m → Fin n) : DMFormula m → DMFormula n
  | .lit i b => .lit (r i) b
  | .and f g => .and (renameFormula r f) (renameFormula r g)
  | .or f g => .or (renameFormula r f) (renameFormula r g)

@[simp] theorem renameFormula_leaves {m n : ℕ} (r : Fin m → Fin n)
    (f : DMFormula m) : (renameFormula r f).leaves = f.leaves := by
  induction f <;> simp_all [renameFormula, DMFormula.leaves]

@[simp] theorem renameFormula_eval {m n : ℕ} (r : Fin m → Fin n)
    (f : DMFormula m) (w : Fin n → Bool) :
    (renameFormula r f).eval w = f.eval (fun i => w (r i)) := by
  induction f <;> simp_all [renameFormula, DMFormula.eval]

/-- The official gap promise, using `tableFun` and a count of actual n-bit inputs. -/
def CanonicalGapCorrect (n s d : ℕ) (f : DMFormula (2 ^ n)) : Prop :=
  (∀ w, HasCircuitSize n (tableFun n (List.ofFn w)) s → f.eval w = true) ∧
  (∀ w, (∀ g : (Fin n → Bool) → Bool, HasCircuitSize n g s →
      d ≤ {x : Fin n → Bool | tableFun n (List.ofFn w) x ≠ g x}.ncard) →
    f.eval w = false)

/-- Translate the arbitrary-enumeration theorem to the house's canonical promise
with no additional leaves. -/
theorem canonical_formula_transport {n s d : ℕ} (f : DMFormula (2 ^ n))
    (hf : GapCorrect n s d f) :
    ∃ g : DMFormula (2 ^ n), g.leaves = f.leaves ∧ CanonicalGapCorrect n s d g := by
  classical
  let r : Fin (2 ^ n) → Fin (2 ^ n) :=
    fun i => canonicalInputEquiv n ((inputEquiv n).symm i)
  refine ⟨renameFormula r f, renameFormula_leaves r f, ?_, ?_⟩
  · intro w hw
    rw [renameFormula_eval]
    change f.eval (canonicalToIndexed w) = true
    apply hf.1
    rwa [indexedFunction_canonicalToIndexed]
  · intro w hw
    rw [renameFormula_eval]
    change f.eval (canonicalToIndexed w) = false
    apply hf.2
    intro g hg
    rw [distance_eq_input_ncard, indexedFunction_canonicalToIndexed]
    exact hw (indexedFunction g) hg

/-- The proposed bridge exactly: official table order, exact function count K,
strict factor-two sampling inequality, and 2 * 2^n * L leaves. -/
theorem canonical_record_formula_bridge (n s d t L : ℕ)
    (hsample : 2 * {g : (Fin n → Bool) → Bool | HasCircuitSize n g s}.ncard *
      (2 ^ n - d) ^ t < 2 ^ (n * t))
    (φ : DMFormula (s + 1 + n + 1 + t * (n + 1))) (hφ : φ.leaves ≤ L)
    (hcorrect : ∀ x, φ.eval x = true ↔ List.ofFn x ∈ SparsePartialMCSP) :
    ∃ ψ : DMFormula (2 ^ n), ψ.leaves ≤ 2 * (2 ^ n) * L ∧
      CanonicalGapCorrect n s d ψ := by
  have hlen : s + 1 + n + 1 + t * (n + 1) = queryLength n s t := by
    unfold queryLength
    omega
  have hpack : ∃ φ' : DMFormula (queryLength n s t),
      φ'.leaves ≤ L ∧ SparseFormulaCorrect (queryLength n s t) φ' := by
    rw [← hlen]
    exact ⟨φ, hφ, hcorrect⟩
  obtain ⟨φ', hφ', hcorrect'⟩ := hpack
  have hs : 2 * (smallCircuitTables n s).card * (2 ^ n - d) ^ t < (2 ^ n) ^ t := by
    rw [smallCircuitTables_card_eq_ncard, ← pow_mul]
    exact hsample
  obtain ⟨ψ, hψ, hgap⟩ := actual_record_formula_bridge_strict n s d t L hs φ' hφ' hcorrect'
  obtain ⟨ψ', hleaves, hcanonical⟩ := canonical_formula_transport ψ hgap
  exact ⟨ψ', hleaves.trans_le hψ, hcanonical⟩

end GapMag

#print axioms GapMag.exists_gap_samples_N_strict
#print axioms GapMag.actual_record_formula_bridge_strict
#print axioms GapMag.canonical_record_formula_bridge
