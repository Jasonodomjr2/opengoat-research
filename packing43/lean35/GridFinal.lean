import GridProof
import GridBatches
import MixedOrbit

/- Jasonodomjr2 with ChatGPT. All 30,281 representatives are
   excluded by the kernel-checked grid search. The independently
   checked orbit transitions remove the choice of representative. -/
namespace Packing43.Mixed

theorem noMixed {D T : Finset TRow} (sz : D.card = 5 ∨ D.card = 6) (seed : GridSeed D T) :
    False :=
  gridReduce ⟨rejectBlocked all311, rejectBlocked all410, rejectBlocked all401,
              rejectBlocked all500, rejectBlocked all411, rejectBlocked all510,
              rejectBlocked all501⟩ sz seed

end Packing43.Mixed
#print axioms Packing43.Mixed.noMixed
