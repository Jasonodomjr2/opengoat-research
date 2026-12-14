import CTwentyFour0
import CTwentyFour1
import CTwentyFour2
import CTwentyFour3
import CTwentyFour4
import CTwentyFour5
import SymTables

/- Jasonodomjr2 with ChatGPT. Exhaust all representatives with four
   disjoint rows for the 24-row, six-mark case. -/
namespace Packing43.Seeds
open Finset Net24

private def Checked24 (D : List Tail) : Prop := Goal D 13 (candidates D)

private theorem addChecked {a : List Tail} {s : List (List Tail)}
    (h : Checked24 a) (hs : ∀ b ∈ s, Checked24 b) :
    ∀ b ∈ a :: s, Checked24 b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact h
  · exact hs _ hb

private theorem allChecked : ∀ E ∈ stage64.toList, Checked24 E := by
  refine addChecked n24_0 ?_
  refine addChecked n24_1 ?_
  refine addChecked n24_2 ?_
  refine addChecked n24_3 ?_
  refine addChecked n24_4 ?_
  refine addChecked n24_5 ?_
  refine addChecked n24_6 ?_
  refine addChecked n24_7 ?_
  refine addChecked n24_8 ?_
  refine addChecked n24_9 ?_
  refine addChecked n24_10 ?_
  refine addChecked n24_11 ?_
  refine addChecked n24_12 ?_
  refine addChecked n24_13 ?_
  refine addChecked n24_14 ?_
  refine addChecked n24_15 ?_
  refine addChecked n24_16 ?_
  refine addChecked n24_17 ?_
  refine addChecked n24_18 ?_
  refine addChecked n24_19 ?_
  refine addChecked n24_20 ?_
  refine addChecked n24_21 ?_
  refine addChecked n24_22 ?_
  refine addChecked n24_23 ?_
  refine addChecked n24_24 ?_
  refine addChecked n24_25 ?_
  refine addChecked n24_26 ?_
  refine addChecked n24_27 ?_
  refine addChecked n24_28 ?_
  refine addChecked n24_29 ?_
  refine addChecked n24_30 ?_
  refine addChecked n24_31 ?_
  refine addChecked n24_32 ?_
  refine addChecked n24_33 ?_
  refine addChecked n24_34 ?_
  refine addChecked n24_35 ?_
  refine addChecked n24_36 ?_
  refine addChecked n24_37 ?_
  refine addChecked n24_38 ?_
  refine addChecked n24_39 ?_
  refine addChecked n24_40 ?_
  refine addChecked n24_41 ?_
  refine addChecked n24_42 ?_
  refine addChecked n24_43 ?_
  refine addChecked n24_44 ?_
  refine addChecked n24_45 ?_
  refine addChecked n24_46 ?_
  refine addChecked n24_47 ?_
  refine addChecked n24_48 ?_
  refine addChecked n24_49 ?_
  refine addChecked n24_50 ?_
  refine addChecked n24_51 ?_
  refine addChecked n24_52 ?_
  refine addChecked n24_53 ?_
  refine addChecked n24_54 ?_
  refine addChecked n24_55 ?_
  exact fun _ h => (List.not_mem_nil h).elim

theorem noSix24 (E : List Tail) (he : E ∈ stage64) {T : Finset Tail}
    (h : SeedSix24 E.toFinset T) : False :=
  Net24.done E (allChecked E (Array.mem_def.mp he)) h

end Packing43.Seeds
#print axioms Packing43.Seeds.noSix24
