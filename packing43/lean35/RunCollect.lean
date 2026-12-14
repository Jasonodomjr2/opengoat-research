import RunSound

/- Jasonodomjr2 with ChatGPT. Match the forty computations to the
   orbit representatives by definitional equality, in their original order. -/
namespace Packing43.Run
open Seeds
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem consChecked {E : List T} {R : List (List T)}
    (head : check E = true) (tail : ∀ F ∈ R, check F = true) :
    ∀ F ∈ E::R, check F = true := by
  intro F hf
  rcases List.mem_cons.mp hf with h|h
  · exact h ▸ head
  · exact tail F h

theorem collect
    (h00 : check stage5_3_0 = true)
    (h01 : check stage5_3_1 = true)
    (h02 : check stage5_3_2 = true)
    (h03 : check stage5_3_3 = true)
    (h04 : check stage5_3_4 = true)
    (h05 : check stage5_3_5 = true)
    (h06 : check stage5_3_6 = true)
    (h07 : check stage5_3_7 = true)
    (h08 : check stage5_3_8 = true)
    (h09 : check stage5_3_9 = true)
    (h10 : check stage5_3_10 = true)
    (h11 : check stage5_3_11 = true)
    (h12 : check stage5_3_12 = true)
    (h13 : check stage5_3_13 = true)
    (h14 : check stage5_3_14 = true)
    (h15 : check stage5_3_15 = true)
    (h16 : check stage5_3_16 = true)
    (h17 : check stage5_3_17 = true)
    (h18 : check stage5_3_18 = true)
    (h19 : check stage5_3_19 = true)
    (h20 : check stage5_3_20 = true)
    (h21 : check stage5_3_21 = true)
    (h22 : check stage5_3_22 = true)
    (h23 : check stage5_3_23 = true)
    (h24 : check stage5_3_24 = true)
    (h25 : check stage5_3_25 = true)
    (h26 : check stage5_3_26 = true)
    (h27 : check stage5_3_27 = true)
    (h28 : check stage5_3_28 = true)
    (h29 : check stage5_3_29 = true)
    (h30 : check stage5_3_30 = true)
    (h31 : check stage5_3_31 = true)
    (h32 : check stage5_3_32 = true)
    (h33 : check stage5_3_33 = true)
    (h34 : check stage5_3_34 = true)
    (h35 : check stage5_3_35 = true)
    (h36 : check stage5_3_36 = true)
    (h37 : check stage5_3_37 = true)
    (h38 : check stage5_3_38 = true)
    (h39 : check stage5_3_39 = true) :
    ∀ E ∈ stage53, check E = true := by
  simp only [Array.mem_def]
  refine consChecked h00 ?_
  refine consChecked h01 ?_
  refine consChecked h02 ?_
  refine consChecked h03 ?_
  refine consChecked h04 ?_
  refine consChecked h05 ?_
  refine consChecked h06 ?_
  refine consChecked h07 ?_
  refine consChecked h08 ?_
  refine consChecked h09 ?_
  refine consChecked h10 ?_
  refine consChecked h11 ?_
  refine consChecked h12 ?_
  refine consChecked h13 ?_
  refine consChecked h14 ?_
  refine consChecked h15 ?_
  refine consChecked h16 ?_
  refine consChecked h17 ?_
  refine consChecked h18 ?_
  refine consChecked h19 ?_
  refine consChecked h20 ?_
  refine consChecked h21 ?_
  refine consChecked h22 ?_
  refine consChecked h23 ?_
  refine consChecked h24 ?_
  refine consChecked h25 ?_
  refine consChecked h26 ?_
  refine consChecked h27 ?_
  refine consChecked h28 ?_
  refine consChecked h29 ?_
  refine consChecked h30 ?_
  refine consChecked h31 ?_
  refine consChecked h32 ?_
  refine consChecked h33 ?_
  refine consChecked h34 ?_
  refine consChecked h35 ?_
  refine consChecked h36 ?_
  refine consChecked h37 ?_
  refine consChecked h38 ?_
  refine consChecked h39 ?_
  exact fun _ h => (List.not_mem_nil h).elim

end Packing43.Run
#print axioms Packing43.Run.collect
