import MixedOrbitFinish
import MixedChecks100
import MixedChecks200
import MixedChecks300
import MixedChecks400
import MixedChecks500
import MixedChecks310
import MixedChecks311
import MixedChecks410
import MixedChecks401
import MixedChecks411
import MixedChecks510
import MixedChecks501

/- Jasonodomjr2 with ChatGPT. The seed tables exhaust mixed label
   classes of sizes five and six up to independent permutations of
   the two grid axes fixing the gap. -/
namespace Packing43.Mixed
open Orbit

theorem gridReduce
    (proofs : GridReject stage311 ∧ GridReject stage410 ∧ GridReject stage401 ∧
      GridReject stage500 ∧ GridReject stage411 ∧ GridReject stage510 ∧ GridReject stage501)
    {D T : Finset TRow} (sz : D.card = 5 ∨ D.card = 6) (seed : GridSeed D T) : False := by
  have h0 : Covers 0 0 0 stage000 :=
    beginZero (by rw [Array.mem_def]; exact List.mem_cons_self)
  have h1 : Covers 1 0 0 stage100 := advance h0 steps100
  have h2 : Covers 2 0 0 stage200 := advance h1 steps200
  have h3 : Covers 3 0 0 stage300 := advance h2 steps300
  have h4 : Covers 4 0 0 stage400 := advance h3 steps400
  have h5 : Covers 5 0 0 stage500 := advance h4 steps500
  have h31 : Covers 3 1 0 stage310 := advance h3 steps310
  have h41 : Covers 4 1 0 stage410 := advance h4 steps410
  exact byCounts (advance h31 steps311) h41 (advance h4 steps401) h5
    (advance h41 steps411) (advance h5 steps510) (advance h5 steps501) proofs sz seed

end Packing43.Mixed
#print axioms Packing43.Mixed.gridReduce

