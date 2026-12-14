import MixedOrbitProof
import MixedCaps

/- Jasonodomjr2 with ChatGPT. Only seven row type counts can occur
   in a distinguished label of size five or six. -/
namespace Packing43.Mixed.Orbit

theorem byCounts {A B C D E F G : Array (List TRow)}
    (a : Covers 3 1 1 A) (b : Covers 4 1 0 B) (c : Covers 4 0 1 C)
    (d : Covers 5 0 0 D) (e : Covers 4 1 1 E) (f : Covers 5 1 0 F) (g : Covers 5 0 1 G)
    (proofs : GridReject A ∧ GridReject B ∧ GridReject C ∧ GridReject D ∧
      GridReject E ∧ GridReject F ∧ GridReject G)
    {U T : Finset TRow} (sz : U.card = 5 ∨ U.card = 6) (seed : GridSeed U T) : False := by
  obtain ⟨ta,tb,tc,td,te,tf,tg⟩ := proofs
  obtain ⟨u,v,w,h⟩ := caps seed
  have good := seed.orbitGood
  have cases : count U 0 = 3 ∧ count U 1 = 1 ∧ count U 2 = 1 ∨
      count U 0 = 4 ∧ count U 1 = 1 ∧ count U 2 = 0 ∨
      count U 0 = 4 ∧ count U 1 = 0 ∧ count U 2 = 1 ∨
      count U 0 = 5 ∧ count U 1 = 0 ∧ count U 2 = 0 ∨
      count U 0 = 4 ∧ count U 1 = 1 ∧ count U 2 = 1 ∨
      count U 0 = 5 ∧ count U 1 = 1 ∧ count U 2 = 0 ∨
      count U 0 = 5 ∧ count U 1 = 0 ∧ count U 2 = 1 := by omega
  rcases cases with r|r|r|r|r|r|r
  · exact reject seed (a U good r.1 r.2.1 r.2.2) ta
  · exact reject seed (b U good r.1 r.2.1 r.2.2) tb
  · exact reject seed (c U good r.1 r.2.1 r.2.2) tc
  · exact reject seed (d U good r.1 r.2.1 r.2.2) td
  · exact reject seed (e U good r.1 r.2.1 r.2.2) te
  · exact reject seed (f U good r.1 r.2.1 r.2.2) tf
  · exact reject seed (g U good r.1 r.2.1 r.2.2) tg

end Packing43.Mixed.Orbit
#print axioms Packing43.Mixed.Orbit.byCounts

