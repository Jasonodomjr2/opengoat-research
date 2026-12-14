import PureJoin
import PureChunks
import PureReduce
import PureChoose

/- Jasonodomjr2 with ChatGPT. Combine the unrestricted permutation
   cases, including those from the four-common-miss projection
   that happen to have no repeated-zero tails. -/
namespace Packing43.Sparse
open Seeds Packing
set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem reject3 : Reject stage63 := by
  unfold Reject
  simp only [Array.mem_def]
  refine cons3 ok15_3_0 rfl (by decide +kernel) ?_
  refine cons3 ok15_3_1 rfl (by decide +kernel) ?_
  refine cons3 ok15_3_2 rfl (by decide +kernel) ?_
  refine cons3 ok15_3_3 rfl (by decide +kernel) ?_
  refine cons3 ok15_3_4 rfl (by decide +kernel) ?_
  refine cons3 ok15_3_5 rfl (by decide +kernel) ?_
  refine cons3 ok15_3_6 rfl (by decide +kernel) ?_
  refine cons3 ok15_3_7 rfl (by decide +kernel) ?_
  refine cons3 ok15_3_8 rfl (by decide +kernel) ?_
  refine cons3 ok15_3_9 rfl (by decide +kernel) ?_
  refine cons3 ok15_3_10 rfl (by decide +kernel) ?_
  refine cons3 ok15_3_11 rfl (by decide +kernel) ?_
  refine cons3 ok15_3_12 rfl (by decide +kernel) ?_
  refine cons3 ok15_3_13 rfl (by decide +kernel) ?_
  refine cons3 ok15_3_14 rfl (by decide +kernel) ?_
  refine cons3 ok15_3_15 rfl (by decide +kernel) ?_
  exact fun _ h => (List.not_mem_nil h).elim

private theorem reject4 : Reject stage64 := by
  unfold Reject
  simp only [Array.mem_def]
  refine consMore (k:=4) ok15_4_0 ok16_4_0 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_1 ok16_4_1 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_2 ok16_4_2 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_3 ok16_4_3 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_4 ok16_4_4 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_5 ok16_4_5 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_6 ok16_4_6 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_7 ok16_4_7 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_8 ok16_4_8 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_9 ok16_4_9 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_10 ok16_4_10 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_11 ok16_4_11 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_12 ok16_4_12 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_13 ok16_4_13 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_14 ok16_4_14 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_15 ok16_4_15 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_16 ok16_4_16 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_17 ok16_4_17 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_18 ok16_4_18 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_19 ok16_4_19 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_20 ok16_4_20 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_21 ok16_4_21 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_22 ok16_4_22 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_23 ok16_4_23 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_24 ok16_4_24 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_25 ok16_4_25 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_26 ok16_4_26 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_27 ok16_4_27 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_28 ok16_4_28 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_29 ok16_4_29 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_30 ok16_4_30 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_31 ok16_4_31 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_32 ok16_4_32 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_33 ok16_4_33 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_34 ok16_4_34 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_35 ok16_4_35 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_36 ok16_4_36 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_37 ok16_4_37 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_38 ok16_4_38 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_39 ok16_4_39 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_40 ok16_4_40 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_41 ok16_4_41 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_42 ok16_4_42 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_43 ok16_4_43 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_44 ok16_4_44 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_45 ok16_4_45 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_46 ok16_4_46 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_47 ok16_4_47 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_48 ok16_4_48 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_49 ok16_4_49 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_50 ok16_4_50 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_51 ok16_4_51 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_52 ok16_4_52 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_53 ok16_4_53 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_54 ok16_4_54 rfl (by decide +kernel) ?_
  refine consMore (k:=4) ok15_4_55 ok16_4_55 rfl (by decide +kernel) ?_
  exact fun _ h => (List.not_mem_nil h).elim

private theorem reject5 : Reject stage65 := by
  unfold Reject
  simp only [Array.mem_def]
  refine consMore (k:=5) ok15_5_0 ok16_5_0 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_1 ok16_5_1 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_2 ok16_5_2 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_3 ok16_5_3 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_4 ok16_5_4 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_5 ok16_5_5 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_6 ok16_5_6 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_7 ok16_5_7 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_8 ok16_5_8 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_9 ok16_5_9 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_10 ok16_5_10 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_11 ok16_5_11 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_12 ok16_5_12 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_13 ok16_5_13 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_14 ok16_5_14 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_15 ok16_5_15 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_16 ok16_5_16 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_17 ok16_5_17 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_18 ok16_5_18 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_19 ok16_5_19 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_20 ok16_5_20 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_21 ok16_5_21 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_22 ok16_5_22 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_23 ok16_5_23 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_24 ok16_5_24 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_25 ok16_5_25 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_26 ok16_5_26 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_27 ok16_5_27 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_28 ok16_5_28 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_29 ok16_5_29 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_30 ok16_5_30 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_31 ok16_5_31 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_32 ok16_5_32 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_33 ok16_5_33 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_34 ok16_5_34 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_35 ok16_5_35 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_36 ok16_5_36 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_37 ok16_5_37 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_38 ok16_5_38 rfl (by decide +kernel) ?_
  refine consMore (k:=5) ok15_5_39 ok16_5_39 rfl (by decide +kernel) ?_
  exact fun _ h => (List.not_mem_nil h).elim

private theorem reject6 : Reject stage66 := by
  unfold Reject
  simp only [Array.mem_def]
  refine consMore (k:=6) ok15_6_0 ok16_6_0 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_1 ok16_6_1 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_2 ok16_6_2 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_3 ok16_6_3 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_4 ok16_6_4 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_5 ok16_6_5 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_6 ok16_6_6 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_7 ok16_6_7 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_8 ok16_6_8 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_9 ok16_6_9 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_10 ok16_6_10 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_11 ok16_6_11 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_12 ok16_6_12 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_13 ok16_6_13 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_14 ok16_6_14 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_15 ok16_6_15 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_16 ok16_6_16 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_17 ok16_6_17 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_18 ok16_6_18 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_19 ok16_6_19 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_20 ok16_6_20 rfl (by decide +kernel) ?_
  refine consMore (k:=6) ok15_6_21 ok16_6_21 rfl (by decide +kernel) ?_
  exact fun _ h => (List.not_mem_nil h).elim

theorem pureReject : Reject stage63 ∧ Reject stage64 ∧ Reject stage65 ∧ Reject stage66 :=
  ⟨reject3,reject4,reject5,reject6⟩

theorem noPure {U : Finset Tail} {g : Tail → Fin 6}
    (lab : Labeled U g) (five : FiveCase U g) : False := by
  obtain ⟨D,T,lo,hi,p⟩ := getPure lab five
  exact rejectAll pureReject lo hi p

theorem needExtra {U : Finset Tail} {g : Tail → Fin 6}
    (lab : Labeled U g) (test : FiveCase U g ∨ FourCase U g) :
    FourCase U g ∧ ∃ w ∈ U, ¬Function.Injective w := by
  have h := test.resolve_left (noPure lab)
  refine ⟨h,?_⟩
  by_contra! bad
  exact noPure lab ⟨bad,.inl ⟨h.1,h.2.2.2.2.1⟩⟩

end Packing43.Sparse
#print axioms Packing43.Sparse.noPure
