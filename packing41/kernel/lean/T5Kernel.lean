import EngineSound41
import T5All
/-
  T5Kernel: the kernel-checked five-pencil computation in the chart formulation, in readable form.
  (Jasonodomjr2 / Claude.)

  For each of the 438 third-class representatives `rows` (four catalogue rows) there are no
  catalogue rows forming a fourth class `S4` (4 pairwise disjoint rows), a fifth class `S5` (4 pairwise
  disjoint rows) and one further row `x`, where every row meets every row of every other class
  (including the four rows of `rows`) exactly once.  "Disjoint" and "meets exactly once" are read
  off the generated table `C41.TAB`; that the table describes the chart, that every third class is
  equivalent to a representative, and the passage from a packing to chart rows are *not* part of this
  file (see VERIFICATION_PLAN.md).
-/
namespace C41
open Finset

theorem bits_baseOf : ∀ (rows : List Nat) (b i : Nat),
    bits (baseOf rows b) i ↔ bits b i ∧ ∀ r ∈ rows, bits (rowOf r).2 i
  | [], b, i => by simp [baseOf]
  | r :: rs, b, i => by
      simp only [baseOf, force_eq]
      rw [bits_baseOf rs, and_bits]
      simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

/-- No completion for any representative (engine form). -/
theorem t5_no_completion : ∀ rows ∈ reps438,
    ¬ Sol tab [4, 1] (bits (baseOf rows FULL)) 4 (bits (baseOf rows FULL)) := by
  intro rows hrows
  have h := t5_all rows hrows
  unfold t5 at h
  rw [force_eq] at h
  exact refute_sound tab hbit _ _ _ _ _ h

/-- No completion for any representative (readable form). -/
theorem t5_readable (rows : List Nat) (hrows : rows ∈ reps438) (S4 S5 : Finset Nat) (x : Nat)
    (h4 : S4.card = 4) (h5 : S5.card = 4)
    (hq4 : ∀ r ∈ S4, bits (baseOf rows FULL) r) (hd4 : Disj tab S4)
    (hq5 : ∀ r ∈ S5, bits (baseOf rows FULL) r) (hm5 : ∀ r ∈ S5, Meets tab S4 r) (hd5 : Disj tab S5)
    (hx : bits (baseOf rows FULL) x) (hx4 : Meets tab S4 x) (hx5 : Meets tab S5 x) : False := by
  apply t5_no_completion rows hrows
  refine ⟨S4, h4, hq4, hd4, S5, h5, fun r hr => ⟨hq5 r hr, hm5 r hr⟩, hd5, {x},
    Finset.card_singleton x, ?_, ?_, trivial⟩
  · intro r hr
    rw [Finset.mem_singleton] at hr
    subst hr
    exact ⟨⟨hx, hx4⟩, hx5⟩
  · intro r hr r' hr' hne
    rw [Finset.mem_singleton] at hr hr'
    exact absurd (hr.trans hr'.symm) hne

#print axioms t5_no_completion
#print axioms t5_readable

end C41
