/-
Flattened replay of the MAG-BRIDGE project. Upstream declarations from
open-goat/pequalnp-proofs 4db4bf951404b36631eab8311508cfb712268273.
Apache-2.0. See GAP_SHRINK_MAG_BRIDGE.md and bundled LICENSE for attribution.
Imports adapted to Lean 4.24 / pinned Mathlib; theorem bodies unchanged.
-/
import Mathlib.Computability.Language
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.TMComputable
import Mathlib.Data.Set.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset

/-! Source module: PEqualNP/Defs/CircuitLowerBounds.lean -/
-- Compatibility change for this standalone Lean 4.24 replay only:
-- upstream imports Mathlib.Computability.TuringMachine.Computable.
-- Its older module name is TMComputable; all declarations below are unchanged.

/-!
# Boolean circuits and nonuniform classes

The ruling behind this file is `CircuitLowerBounds/README.md`. The pinned Mathlib has no
Boolean circuits, so they are defined here, as straight-line programs.

A circuit on an input string `x` has wires numbered from `0`. Wires `0` to `x.length - 1`
carry the input bits. Each gate, in order, adds one wire: its operation applied to the values
of the wires it names. A gate can only see wires that exist when it is evaluated (inputs and
earlier gates), so a circuit is acyclic by construction. A wire index that does not exist
yet reads `false`. The value of the circuit is the value of its output wire.

Gates have unbounded fan-in. A class that wants fan-in two says so (`SIZE`).
-/

namespace PEqualNP.CircuitLowerBounds

/-- The operation of a gate. -/
inductive GateOp where
  /-- AND of all inputs (`true` on no inputs). -/
  | and
  /-- OR of all inputs (`false` on no inputs). -/
  | or
  /-- NOT of the first input. Further inputs are ignored; on no inputs it is `true`. -/
  | not
  /-- MOD `m`: `true` exactly when the number of true inputs is divisible by `m`. -/
  | mod (m : ℕ)
  /-- MAJORITY: `true` exactly when at least half of the inputs are true. -/
  | maj

/-- The value of a gate operation on the list of its input values. -/
def GateOp.eval : GateOp → List Bool → Bool
  | GateOp.and, l => l.all id
  | GateOp.or, l => l.any id
  | GateOp.not, l => !(l.headD false)
  | GateOp.mod m, l => decide (l.count true % m = 0)
  | GateOp.maj, l => decide (l.length ≤ 2 * l.count true)

/-- A gate: an operation and the wires it reads, in order, repetitions allowed. -/
structure Gate where
  /-- The operation. -/
  op : GateOp
  /-- The indices of the wires it reads. -/
  inputs : List ℕ

/-- A circuit: its gates in evaluation order and the index of its output wire. -/
structure Circuit where
  /-- The gates. Gate number `j` (from `0`) produces wire `(input length) + j`. -/
  gates : List Gate
  /-- The index of the output wire. -/
  output : ℕ

/-- The values of all wires of `C` on input `x`: the bits of `x`, then one value per gate. -/
def Circuit.wires (C : Circuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

/-- The value of `C` on input `x`: the value of its output wire (`false` if there is none). -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.wires x).getD C.output false

/-- The size of a circuit: its number of gates. Input wires are not counted. -/
def Circuit.size (C : Circuit) : ℕ :=
  C.gates.length

/-- The depth of every wire of `C` on `n` inputs: an input wire has depth `0`, and a gate has
depth one more than the largest depth among the wires it reads (a wire that does not exist
counts as depth `0`). Every gate counts, NOT gates included. -/
def Circuit.depths (C : Circuit) (n : ℕ) : List ℕ :=
  C.gates.foldl (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1])
    (List.replicate n 0)

/-- The depth of `C` on `n` inputs: the depth of its output wire. -/
def Circuit.depth (C : Circuit) (n : ℕ) : ℕ :=
  (C.depths n).getD C.output 0

/-- `C` decides `L` on inputs of length `n`. -/
def Circuit.Decides (C : Circuit) (L : Language Bool) (n : ℕ) : Prop :=
  ∀ x : List Bool, x.length = n → (C.eval x = true ↔ x ∈ L)

/-- SIZE(s): the languages decided, at every input length `n`, by a circuit of AND, OR and NOT
gates of fan-in at most two with at most `s n` gates. One circuit per length, no uniformity. -/
def SIZE (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∀ n, ∃ C : Circuit,
    (∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) ∧
    C.size ≤ s n ∧ C.Decides L n}

/-- P/poly: the languages with circuits of polynomial size. -/
def PPoly : Set (Language Bool) :=
  {L | ∃ p : Polynomial ℕ, L ∈ SIZE fun n => p.eval n}

/-- The languages decided, at every input length `n`, by a circuit with gates from the basis
`B`, of unbounded fan-in, with at most `s n` gates, each reading at most `s n` wires, and of
depth at most `d`. -/
def SizeDepth (B : Set GateOp) (s : ℕ → ℕ) (d : ℕ) : Set (Language Bool) :=
  {L | ∀ n, ∃ C : Circuit,
    (∀ g ∈ C.gates, g.op ∈ B ∧ g.inputs.length ≤ s n) ∧
    C.size ≤ s n ∧ C.depth n ≤ d ∧ C.Decides L n}

/-- AC0: polynomial size, constant depth, unbounded fan-in AND, OR and NOT gates. -/
def AC0 : Set (Language Bool) :=
  {L | ∃ (p : Polynomial ℕ) (d : ℕ),
    L ∈ SizeDepth {GateOp.and, GateOp.or, GateOp.not} (fun n => p.eval n) d}

/-- AC0[m]: AC0 with MOD `m` gates as well, for one fixed `m`. -/
def AC0Mod (m : ℕ) : Set (Language Bool) :=
  {L | ∃ (p : Polynomial ℕ) (d : ℕ),
    L ∈ SizeDepth {GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} (fun n => p.eval n) d}

/-- ACC0: the union of AC0[m] over all `m`. -/
def ACC0 : Set (Language Bool) :=
  {L | ∃ m : ℕ, L ∈ AC0Mod m}

/-- TC0: polynomial size, constant depth, unbounded fan-in AND, OR, NOT and MAJORITY gates. -/
def TC0 : Set (Language Bool) :=
  {L | ∃ (p : Polynomial ℕ) (d : ℕ),
    L ∈ SizeDepth {GateOp.and, GateOp.or, GateOp.not, GateOp.maj} (fun n => p.eval n) d}

/-- Depth-two threshold circuits (a threshold gate of threshold gates, THR of THR) with at
most `s n` bottom gates and integer weights of any magnitude. At length `n` there are `k`
bottom gates; gate `j` is true on `x` when the weighted sum of the input bits, with weights
`w j`, is at least `t j`; the circuit is true when the weighted sum of the bottom gates, with
weights `a`, is at least `t0`. Negative weights give negations, so no NOT gate is needed. -/
def THRTHR (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∀ n : ℕ, ∃ (k : ℕ) (w : Fin k → Fin n → ℤ) (t : Fin k → ℤ) (a : Fin k → ℤ) (t0 : ℤ),
    k ≤ s n ∧ ∀ x : Fin n → Bool, (List.ofFn x ∈ L ↔
      t0 ≤ ∑ j : Fin k, a j *
        (if t j ≤ ∑ i : Fin n, w j i * (if x i = true then 1 else 0) then 1 else 0))}

/-! ## Depth-two threshold circuits as data, and their satisfiability problem -/

/-- A depth-two threshold circuit as data. Each bottom gate is a triple: the weights of the
input bits (in order), the gate's threshold, and the gate's weight at the top gate. `top` is
the threshold of the top gate. -/
structure ThrCircuit where
  /-- The bottom gates: input weights, threshold, weight at the top gate. -/
  gates : List (List ℤ × ℤ × ℤ)
  /-- The threshold of the top gate. -/
  top : ℤ

/-- The number of inputs: the length of the longest weight list. -/
def ThrCircuit.inputs (c : ThrCircuit) : ℕ :=
  (c.gates.map fun g => g.1.length).foldr max 0

/-- The value on `x`: a bottom gate is true when the sum of its weights at the true positions
of `x` reaches its threshold (a position without a weight, or without an input bit, counts
`0`); the circuit is true when the sum of the top weights of the true gates reaches `top`. -/
def ThrCircuit.eval (c : ThrCircuit) (x : List Bool) : Bool :=
  decide (c.top ≤ (c.gates.map fun g =>
    g.2.2 * (if g.2.1 ≤ ((g.1.zip x).map fun p => if p.2 = true then p.1 else 0).sum
      then 1 else 0)).sum)

/-- Some input of the right length makes the circuit true. -/
def ThrCircuit.Satisfiable (c : ThrCircuit) : Prop :=
  ∃ x : List Bool, x.length = c.inputs ∧ c.eval x = true

/-- A natural number in binary, self-delimiting: each bit is preceded by `true`, and `false`
ends the number. -/
def encodeNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

/-- An integer: a sign bit (`true` for negative), then its absolute value. -/
def encodeInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encodeNat z.natAbs

/-- A list, self-delimiting: each element is preceded by `true`, and `false` ends the list. -/
def encodeList {α : Type} (e : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => true :: e a) ++ [false]

/-- A depth-two threshold circuit as a binary string, of length linear in the number of bits
of its weights and thresholds. -/
def encodeThr (c : ThrCircuit) : List Bool :=
  encodeList (fun g => encodeList encodeInt g.1 ++ encodeInt g.2.1 ++ encodeInt g.2.2) c.gates
    ++ encodeInt c.top

/-- The set `S` is decided by one machine that, on each `a`, halts with the answer within
`T a` steps. Unlike `PEqualNP.Library.DecidableInTime`, the bound may depend on the input
itself and not only on the length of its encoding. -/
def DecidableWithin {α : Type} (ea : α → List Bool) (S : Set α) (T : α → ℕ) : Prop :=
  ∃ (f : α → Bool) (c : Turing.TM2ComputableAux Bool Bool), (∀ a, a ∈ S ↔ f a = true) ∧
    ∀ a, Nonempty (Turing.TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((Computability.encodeBool (f a)).map c.outputAlphabet.invFun)) (T a))

/-- The number of inputs of the right length on which the circuit is true. -/
def ThrCircuit.satCount (c : ThrCircuit) : ℕ :=
  Fintype.card {x : Fin c.inputs → Bool // c.eval (List.ofFn x) = true}

/-- The function `g` is computed by one machine that, on each `a`, halts with the encoding of
`g a` within `T a` steps. The function version of `DecidableWithin`. -/
def ComputableWithin {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (g : α → β)
    (T : α → ℕ) : Prop :=
  ∃ c : Turing.TM2ComputableAux Bool Bool,
    ∀ a, Nonempty (Turing.TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((eb (g a)).map c.outputAlphabet.invFun)) (T a))

end PEqualNP.CircuitLowerBounds



/-! Source module: PEqualNP/Defs/MetaComplexity.lean -/

/-!
# Definitions of the meta-complexity program

The ruling behind this file is `MetaComplexity/README.md`. Boolean circuits, their size,
`SIZE s` and P/poly are those of the circuit lower bounds program
(`PEqualNP.Defs.CircuitLowerBounds`): straight-line programs, size the number of gates. This
module adds the thin layer the meta-complexity program needs on top of them:

* "the function `f` on `n` inputs has a circuit of size at most `s`", for circuits of AND, OR
  and NOT gates of fan-in at most two, exactly the circuits `SIZE` counts;
* truth tables, and the minimum circuit size problem `MCSP` as a language over `Bool`;
* the two combinatorial conditions on a natural property, largeness and usefulness.

Nothing here speaks of machines. A statement that needs both sides (for example "MCSP is in
NP") uses `PEqualNP.Library.NP` and `PEqualNP.MetaComplexity.MCSP` together.
-/

namespace PEqualNP.MetaComplexity

/-- The circuit uses only AND, OR and NOT gates, each reading at most two wires. This is the
condition `PEqualNP.CircuitLowerBounds.SIZE` puts on its circuits. An AND gate reading no wire
is the constant `true` and an OR gate reading no wire is the constant `false`. -/
def FanInTwo (C : PEqualNP.CircuitLowerBounds.Circuit) : Prop :=
  ∀ g ∈ C.gates,
    g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
    g.inputs.length ≤ 2

/-- The Boolean function `f` on `n` inputs has a circuit with at most `s` gates: some circuit
of AND, OR and NOT gates of fan-in at most two, with at most `s` gates, outputs `f x` on every
input `x`. Inputs are not counted. As in `PEqualNP.CircuitLowerBounds`, an output wire that
does not exist reads `false`, so the constant `false` has size zero. -/
def HasCircuitSize (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    FanInTwo C ∧ C.size ≤ s ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x

/-- The position of the input `x` in a truth table: the number whose binary digit `i` (digit
`0` is the least significant) is `x i`. It is below `2 ^ n`. -/
def tableIndex {n : ℕ} (x : Fin n → Bool) : ℕ :=
  Finset.univ.sum (fun i : Fin n => if x i = true then 2 ^ (i : ℕ) else 0)

/-- The Boolean function on `n` inputs whose truth table is `T`: the value on `x` is the entry
of `T` at position `tableIndex x`. Meant for `T` of length `2 ^ n`; a missing entry reads
`false`. -/
def tableFun (n : ℕ) (T : List Bool) : (Fin n → Bool) → Bool :=
  fun x : Fin n → Bool => T.getD (tableIndex x) false

/-- MCSP, the minimum circuit size problem, as a language over `Bool`. An instance is a size
bound `s` written in unary (`s` times `true`), then one `false`, then a truth table `T` of
length `2 ^ n` for some `n`. It is a member when the function with truth table `T` has a
circuit with at most `s` gates. The unary bound loses nothing up to polynomial time: every
function on `n` inputs has a circuit of size below `5 * 2 ^ n`, so larger bounds are all
equivalent. -/
def MCSP : Language Bool :=
  {w | ∃ (n s : ℕ) (T : List Bool),
    w = List.replicate s true ++ false :: T ∧ T.length = 2 ^ n ∧
      HasCircuitSize n (tableFun n T) s}

/-- A property of Boolean functions is a set `Q` of truth tables, given as a language: the
functions on `n` inputs with the property are the members of `Q` of length `2 ^ n`. The
property is large when, for some constant `c` and every `n`, at least a `2 ^ (-(c * (n + 1)))`
fraction of the `2 ^ (2 ^ n)` truth tables of length `2 ^ n` are in `Q`. -/
def Large (Q : Language Bool) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ,
    2 ^ (2 ^ n) ≤ 2 ^ (c * (n + 1)) * {T : List Bool | T.length = 2 ^ n ∧ T ∈ Q}.ncard

/-- The property `Q` is useful against circuits of size `s`: for every large enough `n`, no
function on `n` inputs with the property has a circuit with at most `s n` gates. -/
def UsefulAgainst (Q : Language Bool) (s : ℕ → ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ T : List Bool, T.length = 2 ^ n → T ∈ Q →
    ¬ HasCircuitSize n (tableFun n T) (s n)

/-- The binary code of a partial truth table: an undefined entry `none` is written
`false, false` and a defined entry `some b` is written `true, b`. Two bits per entry. -/
def encodePartial (T : List (Option Bool)) : List Bool :=
  T.flatMap fun o : Option Bool =>
    match o with
    | none => [false, false]
    | some b => [true, b]

/-- The total function `f` on `n` inputs is consistent with the partial truth table `T`: it
takes the value `b` wherever `T` has the defined entry `some b`. Entries are indexed by
`tableIndex`, as in `tableFun`; a missing entry is undefined. -/
def Consistent (n : ℕ) (T : List (Option Bool)) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (x : Fin n → Bool) (b : Bool), T.getD (tableIndex x) none = some b → f x = b

/-- Partial MCSP, the minimum circuit size problem for partial functions, as a language over
`Bool`. An instance is a size bound `s` in unary (`s` times `true`), one `false`, then the code
`encodePartial T` of a partial truth table `T` of length `2 ^ n` for some `n`. It is a member
when some total function consistent with `T` has a circuit with at most `s` gates. -/
def PartialMCSP : Language Bool :=
  {w | ∃ (n s : ℕ) (T : List (Option Bool)),
    w = List.replicate s true ++ false :: encodePartial T ∧ T.length = 2 ^ n ∧
      ∃ f : (Fin n → Bool) → Bool, Consistent n T f ∧ HasCircuitSize n f s}

end PEqualNP.MetaComplexity



/-! Source module: PEqualNP/Defs/MetaComplexitySparse.lean -/

/-!
# Sparse partial MCSP, for the meta-complexity program

Partial MCSP with the partial truth table given as a list of rows, not as a table of length
`2 ^ n`. A row is a point of `{0,1}^m` and the value the function must take there. Circuits and
their size are those of `PEqualNP.Defs.MetaComplexity` (`HasCircuitSize`). Nothing here speaks
of machines.
-/

namespace PEqualNP.MetaComplexity

/-- The binary code of a list of rows on `m` variables: each row `(x, b)` is written as the `m`
bits `x 0, ..., x (m - 1)` followed by the value `b`, so `m + 1` bits per row, rows in order. -/
def encodeRows (m : ℕ) (rows : List ((Fin m → Bool) × Bool)) : List Bool :=
  rows.flatMap fun r : (Fin m → Bool) × Bool => List.ofFn r.1 ++ [r.2]

/-- Sparse partial MCSP, the minimum circuit size problem for a partial function given as a list
of rows, as a language over `Bool`. An instance is a size bound `s` in unary (`s` times `true`),
one `false`, the number of variables `m` in unary (`m` times `true`), one `false`, then the code
`encodeRows m rows` of a list of rows. It is a member when some total function on `m` variables
that takes the value `b` at `x` for every row `(x, b)` has a circuit with at most `s` gates.
Rows may repeat; two rows with the same point and different values admit no such function, so
the instance is not a member. A string of any other shape is not a member. The numbers `s`, `m`
and the list of rows are determined by the string. -/
def SparsePartialMCSP : Language Bool :=
  {w | ∃ (m s : ℕ) (rows : List ((Fin m → Bool) × Bool)),
    w = List.replicate s true ++ false :: (List.replicate m true ++ false :: encodeRows m rows) ∧
      ∃ f : (Fin m → Bool) → Bool, (∀ r ∈ rows, f r.1 = r.2) ∧ HasCircuitSize m f s}

end PEqualNP.MetaComplexity



/-! Source module: PEqualNP/Defs/DeMorganFormula.lean -/

/-!
# De Morgan formulas and leaf size

A de Morgan formula on `n` inputs is a binary tree whose inner nodes are AND or OR and whose
leaves are literals: an input or the negation of an input. Negations sit only at the leaves and
cost nothing; there are no constants, so every formula has at least one leaf. The leaf size is
the number of leaves, counting every occurrence of a literal. This is the usual formula size
measure over the de Morgan basis.

It differs from the circuit size of `Defs/MetaComplexity.lean` in two ways: nothing is shared
(a subformula used twice is written twice), and negations are free.

* `DMFormula n`: the formulas. `DMFormula.eval φ x`: the value at the input `x`.
* `DMFormula.leaves φ`: the number of leaves.
* `HasLeafSize n f s`: some formula with at most `s` leaves computes `f`.
-/

namespace PEqualNP.MetaComplexity

/-- A de Morgan formula on `n` inputs: a literal `lit i b` (the input `i` when `b` is true, its
negation when `b` is false), or the AND or the OR of two formulas. -/
inductive DMFormula (n : ℕ) : Type
  | lit : Fin n → Bool → DMFormula n
  | and : DMFormula n → DMFormula n → DMFormula n
  | or : DMFormula n → DMFormula n → DMFormula n

/-- The value of a formula at the input `x`. -/
def DMFormula.eval {n : ℕ} : DMFormula n → (Fin n → Bool) → Bool
  | DMFormula.lit i b, x => if b then x i else !x i
  | DMFormula.and φ ψ, x => φ.eval x && ψ.eval x
  | DMFormula.or φ ψ, x => φ.eval x || ψ.eval x

/-- The number of leaves of a formula, every occurrence of a literal counted. -/
def DMFormula.leaves {n : ℕ} : DMFormula n → ℕ
  | DMFormula.lit _ _ => 1
  | DMFormula.and φ ψ => φ.leaves + ψ.leaves
  | DMFormula.or φ ψ => φ.leaves + ψ.leaves

/-- `f` is computed by a de Morgan formula with at most `s` leaves. -/
def HasLeafSize (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ φ : DMFormula n, φ.leaves ≤ s ∧ ∀ x : Fin n → Bool, φ.eval x = f x

end PEqualNP.MetaComplexity



/-! Source module: FormulaBridge.lean -/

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


/-! Source module: SamplingBridge.lean -/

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
  have he := Finset.filter_card_add_filter_neg_card_eq_card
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
  push_neg at hn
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

#print axioms exists_gap_samples
#print axioms exists_gap_samples_N
end GapMag


/-! Source module: SparseEncoding.lean -/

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


/-! Source module: GapMagBridge.lean -/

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

#print axioms actual_record_formula_bridge
#print axioms actual_record_lower_bound_transfer
#print axioms no_small_sparse_formula_of_gap_floor

end GapMag


/-! Source module: GapShrinkObstruction.lean -/

/-!
# Variable-restriction obstructions to a gap-preservation argument

These results concern restrictions of the *domain variables* of a Boolean
function. They do not claim that this is the restriction on truth-table input
bits required by a formula-shrinkage theorem. No magnification theorem is
refuted here. The statements isolate the support-loss and quantifier steps.
-/

namespace GapShrinkObstruction

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev BoolFun (n : ℕ) := Bits n → Bool

/-- Keep the variables in `S` free and fix all others using `rho`. -/
def restrict {n : ℕ} (S : Finset (Fin n)) (rho : Bits n)
    (f : BoolFun n) : BoolFun n :=
  fun x => f (fun i => if i ∈ S then x i else rho i)

/-- All the information used by `f` is in `T`. -/
def DependsOn {n : ℕ} (f : BoolFun n) (T : Finset (Fin n)) : Prop :=
  ∀ u v, (∀ i ∈ T, u i = v i) → f u = f v

/-- Exact support-collapse fact displayed by the GS-JUNTA task. -/
theorem restriction_constant {n : ℕ} (T S : Finset (Fin n))
    (f : BoolFun n) (rho x y : Bits n)
    (hdep : DependsOn f T) (hdisj : Disjoint S T) :
    restrict S rho f x = restrict S rho f y := by
  apply hdep
  intro i hi
  have his : i ∉ S := fun hs => Finset.disjoint_left.mp hdisj hs hi
  simp only [his, ↓reduceIte]

def disagreement {n : ℕ} (f g : BoolFun n) : ℕ :=
  (Finset.univ.filter fun x : Bits n => f x ≠ g x).card

def Far {n : ℕ} (C : Set (BoolFun n)) (d : ℕ) (f : BoolFun n) : Prop :=
  ∀ g ∈ C, d ≤ disagreement f g

/-- A class member has distance zero from its class. -/
theorem not_far_of_mem {n : ℕ} (C : Set (BoolFun n)) (d : ℕ)
    (f : BoolFun n) (hd : 0 < d) (hf : f ∈ C) : ¬ Far C d f := by
  intro h
  have hself := h f hf
  simpa [disagreement] using (lt_of_lt_of_le hd hself)

/-- Any comparison class containing both constant functions contains a function
whose relevant variables have all been fixed. This does not assume an initial
hard function exists for the particular class or circuit-size parameter. -/
theorem restricted_mem_of_support_erased {n : ℕ}
    (C : Set (BoolFun n)) (hconst : ∀ b : Bool, (fun _ => b) ∈ C)
    (T S : Finset (Fin n)) (f : BoolFun n) (rho : Bits n)
    (hdep : DependsOn f T) (hdisj : Disjoint S T) :
    restrict S rho f ∈ C := by
  have heq : restrict S rho f = (fun _ => restrict S rho f rho) := by
    funext x
    exact restriction_constant T S f rho x rho hdep hdisj
  rw [heq]
  exact hconst _

/-- Consequently no positive error gap survives a support-erasing restriction
against any comparison class containing constants. -/
theorem not_far_of_support_erased {n : ℕ}
    (C : Set (BoolFun n)) (hconst : ∀ b : Bool, (fun _ => b) ∈ C)
    (T S : Finset (Fin n)) (f : BoolFun n) (rho : Bits n)
    (hdep : DependsOn f T) (hdisj : Disjoint S T)
    (d : ℕ) (hd : 0 < d) : ¬ Far C d (restrict S rho f) :=
  not_far_of_mem C d _ hd
    (restricted_mem_of_support_erased C hconst T S f rho hdep hdisj)

/-- Exactly this many equally likely free-variable masks erase the support.
With independent survival probability 1/2 for each variable, division by 2^n
gives erasure probability 2^(-|T|). The theorem itself is an integer count. -/
theorem support_erasing_masks_card {n : ℕ} (T : Finset (Fin n)) :
    (((Finset.univ : Finset (Fin n)).powerset).filter
      fun S => Disjoint S T).card = 2 ^ (n - T.card) := by
  have hsets : ((Finset.univ : Finset (Fin n)).powerset.filter
      fun S => Disjoint S T) = (Finset.univ \ T).powerset := by
    ext S
    simp [Finset.mem_powerset, Finset.subset_sdiff]
  rw [hsets, Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ T)]
  simp

/-- The proposed parameter inequalities clash when `d` is a normalized gap,
`s ≥ 1`, and the exponent is an integer at least two. This proves only their
incompatibility; a proposed application must establish that both inequalities
are necessary for its actual restriction, with these same units. -/
theorem normalized_parameter_clash (d p s : ℝ) (k : ℕ)
    (hd0 : 0 < d) (hd1 : d < 1) (hs : 1 ≤ s) (hk : 2 ≤ k) :
    ¬ (d ≤ p ∧ p ≤ (d / s) ^ k) := by
  have hs0 : 0 ≤ s := le_trans (by norm_num) hs
  have hq0 : 0 ≤ d / s := div_nonneg hd0.le hs0
  have hqd : d / s ≤ d := div_le_self hd0.le hs
  have hq1 : d / s ≤ 1 := le_trans hqd hd1.le
  have hpow : (d / s) ^ k < d := calc
    (d / s) ^ k ≤ (d / s) ^ 2 := pow_le_pow_of_le_one hq0 hq1 hk
    _ ≤ d ^ 2 := pow_le_pow_left₀ hq0 hqd 2
    _ < d := by nlinarith
  rintro ⟨hlow, hhigh⟩
  exact (not_lt_of_ge (le_trans hlow hhigh)) hpow

/-! A complete two-variable regression example. Distances are unnormalized
counts over four inputs. Sums over the two restrictions are twice the expected
distance, so no rational arithmetic or probability axioms are needed. -/

def projection : BoolFun 2 := fun x => x 0
def constant (b : Bool) : BoolFun 2 := fun _ => b
def fixed (b : Bool) : BoolFun 2 :=
  restrict {1} (fun _ => b) projection

def Constants : Set (BoolFun 2) := {g | g = constant false ∨ g = constant true}

theorem fixed_eq_constant (b : Bool) : fixed b = constant b := by
  funext x
  simp [fixed, restrict, projection, constant]

theorem initial_distance (b : Bool) :
    disagreement projection (constant b) = 2 := by
  cases b <;> decide

theorem initially_far : Far Constants 2 projection := by
  intro g hg
  rcases hg with rfl | rfl <;> simp [initial_distance]

/-- Each predetermined comparator sees expected normalized disagreement 1/2:
the distance sum is 4, divided by 2 restrictions and 4 inputs. -/
theorem each_fixed_comparator_has_large_average (c : Bool) :
    (∑ b : Bool, disagreement (fixed b) (constant c)) = 4 := by
  cases c <;> decide

/-- After observing the restriction, a comparator in the same class is exact. -/
theorem every_restriction_has_exact_comparator (b : Bool) :
    ∃ g ∈ Constants, disagreement (fixed b) g = 0 := by
  refine ⟨constant b, ?_, ?_⟩
  · cases b <;> simp [Constants]
  · rw [fixed_eq_constant]
    simp [disagreement]

theorem no_restriction_is_far (b : Bool) : ¬ Far Constants 1 (fixed b) := by
  apply not_far_of_mem Constants 1 (fixed b) (by decide)
  rw [fixed_eq_constant]
  cases b <;> simp [Constants]

/-- The simultaneous gap event is empty even though the fixed-comparator
average is large for every comparator in this class. -/
theorem fixed_averages_do_not_imply_gap_survival :
    Far Constants 2 projection ∧
    (∀ c : Bool, (∑ b : Bool, disagreement (fixed b) (constant c)) = 4) ∧
    (∀ b : Bool, ¬ Far Constants 1 (fixed b)) :=
  ⟨initially_far, each_fixed_comparator_has_large_average, no_restriction_is_far⟩

#print axioms restriction_constant
#print axioms not_far_of_support_erased
#print axioms support_erasing_masks_card
#print axioms normalized_parameter_clash
#print axioms fixed_averages_do_not_imply_gap_survival

end GapShrinkObstruction


/-! Source module: Audit.lean -/

#print axioms GapMag.actual_record_formula_bridge
#print axioms GapMag.actual_record_lower_bound_transfer
#print axioms GapMag.no_small_sparse_formula_of_gap_floor
#print axioms GapMag.exists_gap_samples_N
#print axioms GapMag.sampleCode_mem_iff
#print axioms GapMag.sampleCode_is_projection
#print axioms GapMag.projection_and_assembly_of_pos
#print axioms GapShrinkObstruction.fixed_averages_do_not_imply_gap_survival
#print axioms GapShrinkObstruction.normalized_parameter_clash

