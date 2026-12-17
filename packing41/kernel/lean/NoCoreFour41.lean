import BridgeCore41
import DelTop4
/-
  NoCoreFour41: the chart theorem for a root class of four rows, from the kernel-checked certificates
  `core4_all` (classification of pure cores for the 438 representatives) and `del4_all` (deleted-block
  check of every core).  (Jasonodomjr2 / Claude.)
-/
namespace FortyOne

theorem cores4_fst : C41.CORES4.map Prod.fst = C41.reps438 := by decide +kernel

theorem reps4_ok : ∀ rows ∈ C41.reps438, rows.Nodup ∧ rows.length = 4 := by decide +kernel

theorem plan4 : ∀ n1 n2 n3 n4 : ℕ, n4 ≤ n3 → n3 ≤ n2 → n2 ≤ n1 → n1 ≤ 4 →
    13 ≤ 4 + n1 + n2 + n3 + n4 → ¬ (4 = 4 ∧ n1 = 4 ∧ n2 = 4 ∧ n3 = 4) →
    C41.planOK C41.PL4_62 0 ([n1, n2, n3, n4].filter (fun s => s != 0)) = true := by
  intro n1 n2 n3 n4 h43 h32 h21 h1 hs hn
  exact C41.plan4_ok ⟨n1, by omega⟩ ⟨n2, by omega⟩ ⟨n3, by omega⟩ ⟨n4, by omega⟩
    (Fin.mk_le_mk.mpr h43) (Fin.mk_le_mk.mpr h32) (Fin.mk_le_mk.mpr h21)
    (fun h => hn ⟨rfl, h.1, h.2.1, h.2.2⟩) (by show 9 ≤ n1 + n2 + n3 + n4; omega)

/-- No configuration whose class 0 is one of the 438 representatives with four rows. -/
theorem rootOK4 : RootOK 4 C41.reps438 := by
  intro c hc rows hrows hroot hmax
  have hmem : rows ∈ C41.CORES4.map Prod.fst := by rw [cores4_fst]; exact hrows
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
  have hnd := reps4_ok x.1 hrows
  exact C41.noCore_root C41.PL4_62 4 plan4 x.1 x.2 (C41.core4_all x hx) (C41.del4_all x hx) c hc
    hroot hnd.1 hnd.2 hmax

#print axioms rootOK4

end FortyOne
