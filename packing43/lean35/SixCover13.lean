import Terminal13Proof
import CThirteen0
import CThirteen1
import CThirteen2
import CThirteen3
import CThirteen4
import CThirteen5
import SymTables

/- Jasonodomjr2 with ChatGPT. Exhaust all representatives with four
   disjoint rows for the 24-row, six-mark case. -/
namespace Packing43.Seeds
open Finset Net13

private def Checked13 (D : List Tail) : Prop := Goal D 13 (candidates D)

private theorem addChecked13 {a : List Tail} {s : List (List Tail)}
    (h : Checked13 a) (hs : ∀ b ∈ s, Checked13 b) :
    ∀ b ∈ a :: s, Checked13 b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact h
  · exact hs _ hb

private theorem allChecked13 : ∀ E ∈ stage64.toList, Checked13 E := by
  refine addChecked13 (n13_0 terminalSound13) ?_
  refine addChecked13 (n13_1 terminalSound13) ?_
  refine addChecked13 (n13_2 terminalSound13) ?_
  refine addChecked13 (n13_3 terminalSound13) ?_
  refine addChecked13 (n13_4 terminalSound13) ?_
  refine addChecked13 (n13_5 terminalSound13) ?_
  refine addChecked13 (n13_6 terminalSound13) ?_
  refine addChecked13 (n13_7 terminalSound13) ?_
  refine addChecked13 (n13_8 terminalSound13) ?_
  refine addChecked13 (n13_9 terminalSound13) ?_
  refine addChecked13 (n13_10 terminalSound13) ?_
  refine addChecked13 (n13_11 terminalSound13) ?_
  refine addChecked13 (n13_12 terminalSound13) ?_
  refine addChecked13 (n13_13 terminalSound13) ?_
  refine addChecked13 (n13_14 terminalSound13) ?_
  refine addChecked13 (n13_15 terminalSound13) ?_
  refine addChecked13 (n13_16 terminalSound13) ?_
  refine addChecked13 (n13_17 terminalSound13) ?_
  refine addChecked13 (n13_18 terminalSound13) ?_
  refine addChecked13 (n13_19 terminalSound13) ?_
  refine addChecked13 (n13_20 terminalSound13) ?_
  refine addChecked13 (n13_21 terminalSound13) ?_
  refine addChecked13 (n13_22 terminalSound13) ?_
  refine addChecked13 (n13_23 terminalSound13) ?_
  refine addChecked13 (n13_24 terminalSound13) ?_
  refine addChecked13 (n13_25 terminalSound13) ?_
  refine addChecked13 (n13_26 terminalSound13) ?_
  refine addChecked13 (n13_27 terminalSound13) ?_
  refine addChecked13 (n13_28 terminalSound13) ?_
  refine addChecked13 (n13_29 terminalSound13) ?_
  refine addChecked13 (n13_30 terminalSound13) ?_
  refine addChecked13 (n13_31 terminalSound13) ?_
  refine addChecked13 (n13_32 terminalSound13) ?_
  refine addChecked13 (n13_33 terminalSound13) ?_
  refine addChecked13 (n13_34 terminalSound13) ?_
  refine addChecked13 (n13_35 terminalSound13) ?_
  refine addChecked13 (n13_36 terminalSound13) ?_
  refine addChecked13 (n13_37 terminalSound13) ?_
  refine addChecked13 (n13_38 terminalSound13) ?_
  refine addChecked13 (n13_39 terminalSound13) ?_
  refine addChecked13 (n13_40 terminalSound13) ?_
  refine addChecked13 (n13_41 terminalSound13) ?_
  refine addChecked13 (n13_42 terminalSound13) ?_
  refine addChecked13 (n13_43 terminalSound13) ?_
  refine addChecked13 (n13_44 terminalSound13) ?_
  refine addChecked13 (n13_45 terminalSound13) ?_
  refine addChecked13 (n13_46 terminalSound13) ?_
  refine addChecked13 (n13_47 terminalSound13) ?_
  refine addChecked13 (n13_48 terminalSound13) ?_
  refine addChecked13 (n13_49 terminalSound13) ?_
  refine addChecked13 (n13_50 terminalSound13) ?_
  refine addChecked13 (n13_51 terminalSound13) ?_
  refine addChecked13 (n13_52 terminalSound13) ?_
  refine addChecked13 (n13_53 terminalSound13) ?_
  refine addChecked13 (n13_54 terminalSound13) ?_
  refine addChecked13 (n13_55 terminalSound13) ?_
  exact fun _ h => (List.not_mem_nil h).elim

theorem noSix24Big (E : List Tail) (he : E ∈ stage64) {T : Finset Tail}
    (h : SeedSix24Big E.toFinset T) : False :=
  Net13.done E (allChecked13 E (Array.mem_def.mp he)) h

end Packing43.Seeds
#print axioms Packing43.Seeds.noSix24Big
