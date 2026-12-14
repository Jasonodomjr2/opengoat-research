head="""import PureJoin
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
"""
def prove(k,size,out):
    print(f"private theorem reject{k} : Reject stage6{k} := by",file=out)
    print("  unfold Reject\n  simp only [Array.mem_def]",file=out)
    for j in range(size):
        line=f"cons3 ok15_{k}_{j}" if k==3 else f"consMore (k:={k}) ok15_{k}_{j} ok16_{k}_{j}"
        print(f"  refine {line} rfl (by decide +kernel) ?_",file=out)
    print("  exact fun _ h => (List.not_mem_nil h).elim\n",file=out)
with open('PureFinal.lean','w') as out:
    print(head,file=out)
    for k,size in enumerate([16,56,40,22],3):prove(k,size,out)
    print("""theorem pureReject : Reject stage63 ∧ Reject stage64 ∧ Reject stage65 ∧ Reject stage66 :=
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
#print axioms Packing43.Sparse.noPure""",file=out)
with open("pure/TestJoin.lean","w") as out:
    print(head.replace("import PureChunks","import PureChunk00"),file=out)
    print("example : ∀ E ∈ [stage6_3_0,stage6_3_1,stage6_3_2,stage6_3_3,stage6_3_4], Excluded E := by",file=out)
    for j in range(5):print(f"  refine cons3 ok15_3_{j} rfl (by decide +kernel) ?_",file=out)
    print("  exact fun _ h => (List.not_mem_nil h).elim",file=out)
    s=open("PureFinal.lean").read();s=s[s.index("theorem noPure"):]
    print("variable (pureReject : Reject stage63 ∧ Reject stage64 ∧ Reject stage65 ∧ Reject stage66)\ninclude pureReject\n"+s.replace("noPure lab","noPure pureReject lab"),file=out)

