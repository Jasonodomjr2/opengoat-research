import NoCoreFour41
import DelTop3
/-
  NoCoreFinal41: the root class of three rows, `NoCore`, and the final theorems.
  (Research direction: Jasonodomjr2.  Lean text: Claude, an AI system.)

  Everything here rests on kernel-checked certificates: `core3_all`, `del3_all` (169 stage-3
  representatives), `core4_all`, `del4_all` (438 representatives), the symmetry cover, the table and
  catalogue checks.  No `sorry`, no `native_decide`, no additional axioms.
-/
namespace FortyOne

theorem cores3_fst : C41.CORES3.map Prod.fst = C41.STAGE3 := by decide +kernel

theorem reps3_ok : ∀ rows ∈ C41.STAGE3, rows.Nodup ∧ rows.length = 3 := by decide +kernel

theorem plan3 : ∀ n1 n2 n3 n4 : ℕ, n4 ≤ n3 → n3 ≤ n2 → n2 ≤ n1 → n1 ≤ 3 →
    13 ≤ 3 + n1 + n2 + n3 + n4 → ¬ (3 = 4 ∧ n1 = 4 ∧ n2 = 4 ∧ n3 = 4) →
    C41.planOK C41.PL3_11 0 ([n1, n2, n3, n4].filter (fun s => s != 0)) = true := by
  intro n1 n2 n3 n4 h43 h32 h21 h1 hs _
  exact C41.plan3_ok ⟨n1, by omega⟩ ⟨n2, by omega⟩ ⟨n3, by omega⟩ ⟨n4, by omega⟩
    (Fin.mk_le_mk.mpr h43) (Fin.mk_le_mk.mpr h32) (Fin.mk_le_mk.mpr h21)
    (by show 10 ≤ n1 + n2 + n3 + n4; omega)

/-- No configuration whose class 0 is one of the 169 representatives with three rows and in which no
    class has more than three core rows. -/
theorem rootOK3 : RootOK 3 C41.STAGE3 := by
  intro c hc rows hrows hroot hmax
  have hmem : rows ∈ C41.CORES3.map Prod.fst := by rw [cores3_fst]; exact hrows
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
  have hnd := reps3_ok x.1 hrows
  exact C41.noCore_root C41.PL3_11 3 plan3 x.1 x.2 (C41.core3_all x hx) (C41.del3_all x hx) c hc
    hroot hnd.1 hnd.2 hmax

/-- **The finite problem of the type-X case** (computation C1): proved. -/
theorem noCore : NoCore := noCore_of_roots rootOK4 rootOK3 reps4_ok reps3_ok

/-- **A(41,12,7) = 26**: the largest binary code of length 41, constant weight 7 and minimum distance
    12 has 26 words. -/
theorem A_41_12_7 : IsGreatest {n : ℕ | ∃ C, BinaryCode C ∧ C.card = n} 26 :=
  A_41_12_7_of_computations fivePencil noCore

#print axioms noCore
#print axioms A_41_12_7

end FortyOne
