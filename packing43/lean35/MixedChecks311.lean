import MixedPart311_0
import MixedPart311_1
import MixedPart311_2
import MixedPart311_3
import MixedPart311_4
import MixedPart311_5
import MixedPart311_6
import MixedPart311_7
import MixedPart311_8
import MixedPart311_9

/- Jasonodomjr2 with ChatGPT. Verified transitions for the grid
   with three permutations and two single-sided rows. -/
namespace Packing43.Mixed.Orbit
open Seeds
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

theorem steps311 : Steps 2 stage310 stage311 := by
  apply Tree.steps (bs := [cert311_0_0,cert311_0_1,cert311_0_2,cert311_0_3,cert311_1_0,cert311_1_1,cert311_1_2,cert311_1_3,cert311_2_0,cert311_2_1,cert311_2_2,cert311_2_3,cert311_3_0,cert311_3_1,cert311_3_2,cert311_3_3,cert311_4_0,cert311_4_1,cert311_4_2,cert311_4_3,cert311_5_0,cert311_5_1,cert311_5_2,cert311_5_3,cert311_6_0,cert311_6_1,cert311_6_2,cert311_6_3,cert311_7_0,cert311_7_1,cert311_7_2,cert311_7_3,cert311_8_0,cert311_8_1,cert311_8_2,cert311_8_3,cert311_9_0,cert311_9_1]) indexed311 (by rfl)
  exact
    List.forall_mem_cons.mpr ⟨cert311_0_0_ok,
    List.forall_mem_cons.mpr ⟨cert311_0_1_ok,
    List.forall_mem_cons.mpr ⟨cert311_0_2_ok,
    List.forall_mem_cons.mpr ⟨cert311_0_3_ok,
    List.forall_mem_cons.mpr ⟨cert311_1_0_ok,
    List.forall_mem_cons.mpr ⟨cert311_1_1_ok,
    List.forall_mem_cons.mpr ⟨cert311_1_2_ok,
    List.forall_mem_cons.mpr ⟨cert311_1_3_ok,
    List.forall_mem_cons.mpr ⟨cert311_2_0_ok,
    List.forall_mem_cons.mpr ⟨cert311_2_1_ok,
    List.forall_mem_cons.mpr ⟨cert311_2_2_ok,
    List.forall_mem_cons.mpr ⟨cert311_2_3_ok,
    List.forall_mem_cons.mpr ⟨cert311_3_0_ok,
    List.forall_mem_cons.mpr ⟨cert311_3_1_ok,
    List.forall_mem_cons.mpr ⟨cert311_3_2_ok,
    List.forall_mem_cons.mpr ⟨cert311_3_3_ok,
    List.forall_mem_cons.mpr ⟨cert311_4_0_ok,
    List.forall_mem_cons.mpr ⟨cert311_4_1_ok,
    List.forall_mem_cons.mpr ⟨cert311_4_2_ok,
    List.forall_mem_cons.mpr ⟨cert311_4_3_ok,
    List.forall_mem_cons.mpr ⟨cert311_5_0_ok,
    List.forall_mem_cons.mpr ⟨cert311_5_1_ok,
    List.forall_mem_cons.mpr ⟨cert311_5_2_ok,
    List.forall_mem_cons.mpr ⟨cert311_5_3_ok,
    List.forall_mem_cons.mpr ⟨cert311_6_0_ok,
    List.forall_mem_cons.mpr ⟨cert311_6_1_ok,
    List.forall_mem_cons.mpr ⟨cert311_6_2_ok,
    List.forall_mem_cons.mpr ⟨cert311_6_3_ok,
    List.forall_mem_cons.mpr ⟨cert311_7_0_ok,
    List.forall_mem_cons.mpr ⟨cert311_7_1_ok,
    List.forall_mem_cons.mpr ⟨cert311_7_2_ok,
    List.forall_mem_cons.mpr ⟨cert311_7_3_ok,
    List.forall_mem_cons.mpr ⟨cert311_8_0_ok,
    List.forall_mem_cons.mpr ⟨cert311_8_1_ok,
    List.forall_mem_cons.mpr ⟨cert311_8_2_ok,
    List.forall_mem_cons.mpr ⟨cert311_8_3_ok,
    List.forall_mem_cons.mpr ⟨cert311_9_0_ok,
    List.forall_mem_cons.mpr ⟨cert311_9_1_ok,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Packing43.Mixed.Orbit

#print axioms Packing43.Mixed.Orbit.steps311
