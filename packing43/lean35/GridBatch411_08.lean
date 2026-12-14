import GridCheck
import MixedStage411

/- Jasonodomjr2 with ChatGPT. Finite exclusion of the
   indicated grid representatives by kernel reduction. -/
namespace Packing43.Mixed
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem joinPlan {D : List TRow} {v : Atom} {yes no : Plan}
    {m n : ℕ} {L : List TRow}
    (left : audit D yes (m &&& adj v.row) (n-1) (v.row :: L) = true)
    (right : audit D no (eraseBit m v.row) n L = true) :
    audit D (.split v yes no) m n L = true := by
  rw [audit,left,right]
  rfl

def pgt411_3117 : List Plan := [(.split a2069 (.band 0 5 10050392663584060) (.split a2095 (.band 0 4 4906935948268) (.split a2126 (.band 0 3 4648387997) (.split a2159 (.band 0 2 1016743) (.split a2149 (.band 0 3 2249316848) (.split a1459 (.band 0 3 2395964003) (.split a1723 (.band 0 3 2081626648) (.split a1762 (.band 0 3 2563889688) (.split a1866 (.band 0 3 2395963928) (.split a800 (.split a514 (.band 0 1 496) (.split a243 (.band 0 1 884) (.band 0 3 2564531519))) (.split a852 (.band 0 4 4906934278877) (.split a318 (.band 0 3 2396045926) (.split a373 (.band 0 2 1169944) (.split a208 (.band 0 2 1501960) (.band 0 4 4606643421687)))))))))))))))]
theorem gt411_3117 : Blocked [m411_3117] := checked pgt411_3117 (by decide +kernel)
theorem valid411_8 : Blocked [m411_3117] := gt411_3117
end Packing43.Mixed
