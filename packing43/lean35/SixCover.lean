import SymTables
import AllCover

/- Jasonodomjr2 with ChatGPT. Assemble the 56 exclusions for the
six-row marked class. Each certificate is checked via Cover.sound. -/
namespace Packing43.Seeds
open Finset

private def RejectSix (D : List Tail) : Prop :=
  ∀ T : Finset Tail, SeedCase false D.toFinset T → False

private theorem rejectCons {a : List Tail} {s : List (List Tail)}
    (h : RejectSix a) (hs : ∀ b ∈ s, RejectSix b) :
    ∀ b ∈ a :: s, RejectSix b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact h
  · exact hs _ hb

private theorem allRejected : ∀ E ∈ stage64.toList, RejectSix E := by
  refine rejectCons (@noClass6_0) ?_
  refine rejectCons (@noClass6_1) ?_
  refine rejectCons (@noClass6_2) ?_
  refine rejectCons (@noClass6_3) ?_
  refine rejectCons (@noClass6_4) ?_
  refine rejectCons (@noClass6_5) ?_
  refine rejectCons (@noClass6_6) ?_
  refine rejectCons (@noClass6_7) ?_
  refine rejectCons (@noClass6_8) ?_
  refine rejectCons (@noClass6_9) ?_
  refine rejectCons (@noClass6_10) ?_
  refine rejectCons (@noClass6_11) ?_
  refine rejectCons (@noClass6_12) ?_
  refine rejectCons (@noClass6_13) ?_
  refine rejectCons (@noClass6_14) ?_
  refine rejectCons (@noClass6_15) ?_
  refine rejectCons (@noClass6_16) ?_
  refine rejectCons (@noClass6_17) ?_
  refine rejectCons (@noClass6_18) ?_
  refine rejectCons (@noClass6_19) ?_
  refine rejectCons (@noClass6_20) ?_
  refine rejectCons (@noClass6_21) ?_
  refine rejectCons (@noClass6_22) ?_
  refine rejectCons (@noClass6_23) ?_
  refine rejectCons (@noClass6_24) ?_
  refine rejectCons (@noClass6_25) ?_
  refine rejectCons (@noClass6_26) ?_
  refine rejectCons (@noClass6_27) ?_
  refine rejectCons (@noClass6_28) ?_
  refine rejectCons (@noClass6_29) ?_
  refine rejectCons (@noClass6_30) ?_
  refine rejectCons (@noClass6_31) ?_
  refine rejectCons (@noClass6_32) ?_
  refine rejectCons (@noClass6_33) ?_
  refine rejectCons (@noClass6_34) ?_
  refine rejectCons (@noClass6_35) ?_
  refine rejectCons (@noClass6_36) ?_
  refine rejectCons (@noClass6_37) ?_
  refine rejectCons (@noClass6_38) ?_
  refine rejectCons (@noClass6_39) ?_
  refine rejectCons (@noClass6_40) ?_
  refine rejectCons (@noClass6_41) ?_
  refine rejectCons (@noClass6_42) ?_
  refine rejectCons (@noClass6_43) ?_
  refine rejectCons (@noClass6_44) ?_
  refine rejectCons (@noClass6_45) ?_
  refine rejectCons (@noClass6_46) ?_
  refine rejectCons (@noClass6_47) ?_
  refine rejectCons (@noClass6_48) ?_
  refine rejectCons (@noClass6_49) ?_
  refine rejectCons (@noClass6_50) ?_
  refine rejectCons (@noClass6_51) ?_
  refine rejectCons (@noClass6_52) ?_
  refine rejectCons (@noClass6_53) ?_
  refine rejectCons (@noClass6_54) ?_
  refine rejectCons (@noClass6_55) ?_
  exact fun _ h => (List.not_mem_nil h).elim

theorem noClass6 (E : List Tail) (he : E ∈ stage64) {T : Finset Tail}
    (h : SeedCase false E.toFinset T) : False :=
  allRejected E (Array.mem_def.mp he) T h

end Packing43.Seeds
#print axioms Packing43.Seeds.noClass6
