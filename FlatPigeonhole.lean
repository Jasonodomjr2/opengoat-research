import PEqualNP.ProofComplexity.L009
import Mathlib.Logic.Equiv.Fin.Basic

/-!
OpenGoat 3f48daeb53dd (RES-PHP). Haken's exponential lower bound is already
formalized by the OpenGoat project in PEqualNP.ProofComplexity.L009.
Koolkao identified that row in discussion 222548, comment 20226893.
This file transports the existing bound to natural-number indices i*n+j
without changing the number of lines. Variables outside the range are allowed.

Uses the record's finite signed clauses and erase-and-union resolution rule.
The list is newest first and a refutation contains the empty clause.
The two statements below give the bound for every n, with real or integer division.

Replay from the lean directory of open-goat/pequalnp-proofs at
4db4bf951404b36631eab8311508cfb712268273, using Lean 4.36.0:
  lake exe cache get
  lake build +PEqualNP.ProofComplexity.L009:olean
  lake env lean -o FlatPigeonhole.olean FlatPigeonhole.lean
  lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" leanchecker -v FlatPigeonhole'
-/

namespace FlatPigeonhole
open PEqualNP.ProofComplexity

private def litMap {V W : Type} (f : V ↪ W) : Literal V ↪ Literal W :=
  f.prodMap (Function.Embedding.refl Bool)

private def rename {V W : Type} (f : V ↪ W) (C : Clause V) : Clause W :=
  C.map (litMap f)

/-- Every derivation from injectively renamed axioms comes from a derivation of
the same length. Even when W is larger than the image, no new pivot can appear. -/
private theorem liftDerivation {V W : Type} [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (F : Set (Clause V)) {p : List (Clause W)}
    (h : IsDerivation (rename f '' F) p) :
    ∃ q, IsDerivation F q ∧ q.map (rename f) = p := by
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | ax _ hC ih =>
    obtain ⟨q, hq, rfl⟩ := ih
    obtain ⟨c, hc, rfl⟩ := hC
    exact ⟨c :: q, .ax hq hc, rfl⟩
  | res _ hC hD hR ih =>
    obtain ⟨q, hq, rfl⟩ := ih
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hD
    obtain ⟨v, hpos, hneg, rfl⟩ := hR
    obtain ⟨⟨a, b⟩, ha, hab⟩ := Finset.mem_map.mp hpos
    change (f a, b) = (v, true) at hab
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    have hneg' : (a, false) ∈ d := (Finset.mem_map' (litMap f)).mp hneg
    let r := c.erase (a, true) ∪ d.erase (a, false)
    refine ⟨r :: q, .res hq hc hd ⟨a, ha, hneg', rfl⟩, ?_⟩
    simp only [List.map_cons, rename, r, Finset.map_union, Finset.map_erase]
    rfl

private theorem liftRefutation {V W : Type} [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (F : Set (Clause V)) {p : List (Clause W)}
    (h : IsRefutation (rename f '' F) p) :
    ∃ q, IsRefutation F q ∧ q.length = p.length := by
  obtain ⟨q, hq, heq⟩ := liftDerivation f F h.1
  have hempty := h.2
  rw [← heq, List.mem_map] at hempty
  obtain ⟨c, hc, hz⟩ := hempty
  have hc0 : c = ∅ := Finset.map_injective (litMap f) (by simpa only [rename, Finset.map_empty] using hz)
  exact ⟨q, ⟨hq, hc0 ▸ hc⟩, by simp [← heq]⟩

private def flat (n : ℕ) : Fin (n + 1) × Fin n ↪ ℕ :=
  finProdFinEquiv.toEmbedding.trans Fin.valEmbedding

private theorem flat_apply {n : ℕ} (i : Fin (n+1)) (j : Fin n) :
    flat n (i,j) = i.val * n + j.val := by
  change j.val + n * i.val = i.val * n + j.val
  ac_rfl

/-- The desk's two axiom families, over unrestricted natural-number variables. -/
def flatPHP (n : ℕ) : Set (Clause ℕ) :=
  {C | ∃ i : Fin (n+1), C = Finset.univ.image (fun j : Fin n => (i.val * n + j.val, true))} ∪
  {C | ∃ (i i' : Fin (n+1)) (j : Fin n), i ≠ i' ∧
    C = {(i.val * n + j.val, false), (i'.val * n + j.val, false)}}

private theorem flatAxioms (n : ℕ) :
    rename (flat n) '' PHP (n+1) n = flatPHP n := by
  have hpos (i : Fin (n+1)) :
      rename (flat n) (Finset.univ.image fun j : Fin n => ((i,j),true)) =
        Finset.univ.image (fun j : Fin n => (i.val*n+j.val,true)) := by
    simp [rename, Finset.map_eq_image, Finset.image_image, litMap, Function.comp_def, flat_apply]
  have hneg (i i' : Fin (n+1)) (j : Fin n) :
      rename (flat n) {((i,j),false),((i',j),false)} =
        {(i.val*n+j.val,false),(i'.val*n+j.val,false)} := by
    simp [rename, litMap, flat_apply]
  ext C
  constructor
  · rintro ⟨c, (⟨i, rfl⟩ | ⟨i, i', j, h, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, hpos i⟩
    · exact Or.inr ⟨i,i',j,h,hneg i i' j⟩
  · rintro (⟨i, rfl⟩ | ⟨i, i', j, h, rfl⟩)
    · exact ⟨_, Or.inl ⟨i,rfl⟩, hpos i⟩
    · exact ⟨_, Or.inr ⟨i,i',j,h,rfl⟩, hneg i i' j⟩

theorem sameLength {n : ℕ} {p : List (Clause ℕ)} (h : IsRefutation (flatPHP n) p) :
    ∃ q, IsRefutation (PHP (n+1) n) q ∧ q.length = p.length := by
  rw [← flatAxioms] at h
  exact liftRefutation _ _ h


/-- The recorded L009 statement, transported directly to flat variables. -/
theorem recordedFloor : ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (p : List (Clause ℕ)),
    IsRefutation (flatPHP n) p → (2 : ℝ) ^ (ε * (n : ℝ)) ≤ (p.length : ℝ) := by
  obtain ⟨ε, hε, bound⟩ := L009
  refine ⟨ε, hε, ?_⟩
  intro n p h
  obtain ⟨q, hq, hlen⟩ := sameLength h
  rw [← hlen]
  exact bound n q hq

/-- Concrete real-exponent form of the desk's lower bound. -/
theorem exponentialFloor (n : ℕ) (p : List (Clause ℕ)) (h : IsRefutation (flatPHP n) p) :
    (2 : ℝ) ^ ((n : ℝ) / 42) ≤ (p.length : ℝ) := by
  obtain ⟨q, hq, hlen⟩ := sameLength h
  have floor := Helpers.real_bound (Helpers.two_pow_le hq)
  rw [hlen] at floor
  simpa only [div_eq_mul_inv, one_mul, mul_comm (42 : ℝ)⁻¹] using floor

/-- The same constant works with natural-number division and powers. -/
theorem naturalFloor (n : ℕ) (p : List (Clause ℕ)) (h : IsRefutation (flatPHP n) p) :
    2 ^ (n / 42) ≤ p.length := by
  obtain ⟨q, hq, hlen⟩ := sameLength h
  have floor := Helpers.two_pow_le hq
  rw [hlen] at floor
  apply (Nat.pow_le_pow_iff_left (by decide : 42 ≠ 0)).mp
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self n 42)).trans floor

#print axioms FlatPigeonhole.recordedFloor
#print axioms FlatPigeonhole.exponentialFloor
#print axioms FlatPigeonhole.naturalFloor

end FlatPigeonhole
