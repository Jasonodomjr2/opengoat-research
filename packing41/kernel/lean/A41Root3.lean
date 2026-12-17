import NoCoreFour41
/-
  A41Root3: the exact value with ONE remaining hypothesis.  (Jasonodomjr2 / Claude.)

  `RootOK 3 STAGE3` says: there is no chart configuration whose class 0 is one of the 169 stage-3
  representatives (three pairwise disjoint rows) and in which no class has more than three core rows.
  It follows from the certificate families `core3_all` and `del3_all` (`NoCoreFinal41.lean`); this
  module does not depend on them, so it records exactly what is proved without that kernel run.
-/
namespace FortyOne

theorem reps3_ok' : ∀ rows ∈ C41.STAGE3, rows.Nodup ∧ rows.length = 3 := by decide +kernel

/-- A(41,12,7) = 26, given the root-3 statement. Everything else is proved. -/
theorem A_41_12_7_of_root3 (h3 : RootOK 3 C41.STAGE3) :
    IsGreatest {n : ℕ | ∃ C, BinaryCode C ∧ C.card = n} 26 :=
  A_41_12_7_of_computations fivePencil (noCore_of_roots rootOK4 h3 reps4_ok reps3_ok')

#print axioms A_41_12_7_of_root3

end FortyOne
