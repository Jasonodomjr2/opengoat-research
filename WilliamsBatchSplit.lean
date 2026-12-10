import PEqualNP.Defs.CircuitLowerBounds
import Mathlib.Tactic

/-!
A formal decomposition of board-2's WIL-BP-ACC0-UNSAT-ALGO for OpenGoat.
The algorithmic strategy is Ryan Williams's ACC-SAT algorithm, drawing on
Beigel–Tarui. OpenGoat contributor 0xshuzo developed the restriction and
count-table interfaces. Neon3444 proposed an earlier split. Jasonodomjr2
with OpenAI Codex formalized the recombination below. Please cite these
contributions when reusing the corresponding work.

The two algorithmic statements are explicit hypotheses of the final theorem.
-/

namespace WilliamsBatch

/-- A Boolean test rejects every length-n input exactly when its existential
batch test rejects every prefix. The suffix may range from empty to the full input. -/
theorem rejectsAll_iff (n b : ℕ) (hb : b ≤ n) (f g : List Bool → Bool)
    (h : ∀ u, u.length = n - b →
      (g u = true ↔ ∃ v : List Bool, v.length = b ∧ f (u ++ v) = true)) :
    (∀ x : List Bool, x.length = n → f x = false) ↔
    (∀ u : List Bool, u.length = n - b → g u = false) := by
  constructor
  · intro allReject u hu
    cases e : g u with
    | false => rfl
    | true =>
      obtain ⟨v, hv, yes⟩ := (h u hu).1 e
      have no := allReject (u ++ v) (by rw [List.length_append, hu, hv]; omega)
      rw [no] at yes
      contradiction
  · intro allReject x hx
    cases e : f x with
    | false => rfl
    | true =>
      let u := x.take (n - b)
      let v := x.drop (n - b)
      have hu : u.length = n - b := by
        dsimp [u]
        rw [List.length_take, hx, Nat.min_eq_left (Nat.sub_le _ _)]
      have hv : v.length = b := by
        dsimp [v]
        rw [List.length_drop, hx]
        omega
      have eq : u ++ v = x := List.take_append_drop _ _
      have yes := (h u hu).2 ⟨v, hv, by rw [eq]; exact e⟩
      rw [allReject u hu] at yes
      contradiction

end WilliamsBatch

/-- Sufficient compilation and batch-evaluation bounds for the board's UNSAT statement. -/
theorem OG.Split.Sd0882063afcf58cb36a9fc3d594a320b
  (compile : open PEqualNP.CircuitLowerBounds in ∀ (m d c : ℕ), 1 ≤ m →
let T := {q : ℕ × Circuit // (∀ g ∈ q.2.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) ∧ g.inputs.length ≤ q.1 ^ c + c ∧ ∀ u ∈ g.inputs, u < q.1 + q.2.size) ∧ q.2.output < q.1 + q.2.size ∧ q.2.size ≤ q.1 ^ c + c ∧ q.2.depth q.1 ≤ d}; let enc := (fun p : T => encodeNat p.1.1 ++ encodeList (fun g => encodeNat (match g.op with | GateOp.and => 0 | GateOp.or => 1 | GateOp.not => 2 | GateOp.maj => 3 | GateOp.mod q => q + 4) ++ encodeList encodeNat g.inputs) p.1.2.gates ++ encodeNat p.1.2.output);
let R := ℕ × List (List ℕ) × List Bool;
let bytes := fun r : R => encodeNat r.1 ++ encodeList (encodeList encodeNat) r.2.1 ++ encodeList (fun b : Bool => [b]) r.2.2;
let bit := fun (r : R) (u : List Bool) => r.2.2.getD ((r.2.1.filter (fun s => s.all (fun j => u.getD j false))).length) false;
let b := fun n : ℕ => min n ((Nat.log2 (n+2)+1)^2);
let Q := fun (n a : ℕ) => 2 ^ ((Nat.log2 (n+2)+2)^a);
∃ (A : ℕ) (g : T → R),
ComputableWithin enc bytes g (fun p => Q p.1.1 A) ∧
(∀ p, (enc p).length ≤ Q p.1.1 A ∧ (bytes (g p)).length ≤ Q p.1.1 A) ∧
(∀ p, (g p).1 = p.1.1 - b p.1.1) ∧
∀ p u, u.length = (g p).1 → (bit (g p) u = true ↔ ∃ v : List Bool, v.length = b p.1.1 ∧ p.1.2.eval (u ++ v) = true))
  (evaluate : open PEqualNP.CircuitLowerBounds in let R := ℕ × List (List ℕ) × List Bool;
let bytes := fun r : R => encodeNat r.1 ++ encodeList (encodeList encodeNat) r.2.1 ++ encodeList (fun b : Bool => [b]) r.2.2;
let bit := fun (r : R) (u : List Bool) => r.2.2.getD ((r.2.1.filter (fun s => s.all (fun j => u.getD j false))).length) false;
let b := fun n : ℕ => min n ((Nat.log2 (n+2)+1)^2);
let Q := fun (n a : ℕ) => 2 ^ ((Nat.log2 (n+2)+2)^a);
∀ (I : Type) (enc : I → List Bool) (n : I → ℕ) (g : I → R) (k A : ℕ),
ComputableWithin enc bytes g (fun p => Q (n p) A) →
(∀ p, (enc p).length ≤ Q (n p) A ∧ (bytes (g p)).length ≤ Q (n p) A) →
(∀ p, (g p).1 = n p - b (n p)) →
∃ K : ℕ, DecidableWithin enc {p | ∀ u : List Bool, u.length = (g p).1 → bit (g p) u = false} (fun p => 2 ^ (n p) / (n p + 1) ^ k + (n p + 1) ^ K + K)) :
  open PEqualNP.CircuitLowerBounds in ∀ (m d c k : ℕ), 1 ≤ m → ∃ K : ℕ, DecidableWithin (fun p : {q : ℕ × Circuit // (∀ g ∈ q.2.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) ∧ g.inputs.length ≤ q.1 ^ c + c ∧ ∀ u ∈ g.inputs, u < q.1 + q.2.size) ∧ q.2.output < q.1 + q.2.size ∧ q.2.size ≤ q.1 ^ c + c ∧ q.2.depth q.1 ≤ d} => encodeNat p.1.1 ++ encodeList (fun g => encodeNat (match g.op with | GateOp.and => 0 | GateOp.or => 1 | GateOp.not => 2 | GateOp.maj => 3 | GateOp.mod q => q + 4) ++ encodeList encodeNat g.inputs) p.1.2.gates ++ encodeNat p.1.2.output) {p | ∀ i : List Bool, i.length = p.1.1 → p.1.2.eval i = false} (fun p => 2 ^ p.1.1 / (p.1.1 + 1) ^ k + (p.1.1 + 1) ^ K + K) := by
  intro m d c k hm
  obtain ⟨A, g, hcost, hsize, hwidth, hsem⟩ := compile m d c hm
  obtain ⟨K, answer, machine, correct, within⟩ :=
    evaluate _ _ (fun p => p.1.1) g k A hcost hsize hwidth
  refine ⟨K, answer, machine, ?_, within⟩
  intro p
  apply Iff.trans ?_ (correct p)
  change (∀ x : List Bool, x.length = p.1.1 → p.1.2.eval x = false) ↔
    ∀ u : List Bool, u.length = (g p).1 → _
  rw [hwidth p]
  apply WilliamsBatch.rejectsAll_iff _ _ (Nat.min_le_left _ _) _ _
  intro u hu
  apply hsem p u
  rw [hwidth p]
  exact hu
