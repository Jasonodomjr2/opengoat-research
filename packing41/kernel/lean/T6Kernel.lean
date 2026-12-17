import EngineSound41
import T6All
/-
  T6Kernel: the kernel-checked exclusion of the pure shape (4,4,4,4,3,3) in the chart formulation.
  (Jasonodomjr2 / Claude.)  For each of the 438 third-class representatives there are no catalogue rows
  forming a fourth class of 4 rows and two further classes of 3 rows each (relations read off the table).
  The same caveats as in T5Kernel.lean apply.
-/
namespace C41

theorem t6_no_completion : ∀ rows ∈ reps438,
    ¬ Sol tab [3, 3] (bits (baseOf rows FULL)) 4 (bits (baseOf rows FULL)) := by
  intro rows hrows
  have h := t6_all rows hrows
  simp only [pureTest] at h
  rw [force_eq] at h
  exact refute_sound tab hbit _ _ _ _ _ h

#print axioms t6_no_completion

end C41
