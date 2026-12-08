import PinTemplates
import MycielskiRepair

namespace OpenGoat.PinTemplates
open OpenGoat.CompactColoring OpenGoat.ColoringWalks PEqualNP.UniformTemplate
open PEqualNP.Outside.L_lib_7447_aux (T)
open PEqualNP.Outside.L_lib_7483 (template)

def groetzsch : Nat := 34903520977275493
def rewired : Nat := 34903520977209958
def rim : EdgeList := [(0,1),(1,2),(2,3),(3,4),(0,4)]
def degreeList (n m : Nat) : List Nat := (List.range n).map fun u =>
  ((List.range n).filter fun v => adj m u v).length

theorem bad_free : TriangleFree 11 groetzsch := by unfold TriangleFree; decide +kernel
theorem good_free : TriangleFree 11 rewired := by unfold TriangleFree; decide +kernel
theorem same_degree : degreeList 11 groetzsch = degreeList 11 rewired := by decide +kernel
theorem degrees : degreeList 11 groetzsch = [4,4,4,4,4,3,3,3,3,3,5] := by decide +kernel

private theorem odd_rim : ¬ Bipartite rim := by
  rintro ⟨b,h⟩
  have odd5 : ∀ a b c d e : Bool, a ≠ b → b ≠ c → c ≠ d → d ≠ e → a ≠ e → False := by
    intro a b c d e; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  exact odd5 (b 0) (b 1) (b 2) (b 3) (b 4) (h (0,1) (by decide)) (h (1,2) (by decide))
    (h (2,3) (by decide)) (h (3,4) (by decide)) (h (0,4) (by decide))

theorem bad_word : graphWord 11 groetzsch ∉ graphLanguage := by
  have eq : graphWord 11 groetzsch = compactOfEdges 11 (mycielski 5 rim) := by decide +kernel
  rw [eq]
  change ¬ compactOfEdges (2*5+1) (mycielski 5 rim) ∈ graphLanguage
  rw [mycielski_compact_iff (n := 5) rim (by simp [rim])]
  exact odd_rim

def witness : List Nat := [2,0,1,2,0,1,1,1,2,1,0]
theorem good_word : graphWord 11 rewired ∈ graphLanguage := by
  rw [canonical_iff]
  have range : ∀ u : Fin 11, witness.getD u 0 < 3 := by decide +kernel
  have chk : ∀ u v : Fin 11, adj rewired u v = true → witness.getD u 0 ≠ witness.getD v 0 := by decide +kernel
  exact PEqualNP.Outside.L_lib_25473_aux.C.encode_col (fun i => witness.getD i 0)
    (fun u hu => range ⟨u,hu⟩) (fun u hu v hv => chk ⟨u,hu⟩ ⟨v,hv⟩)

/-- The false positive is produced by the actual rule lists, in their official semantics. -/
theorem shared_failure : answer 11 3 groetzsch T = true ∧ answer 11 3 groetzsch template = true ∧
    graphWord 11 groetzsch ∉ graphLanguage :=
  ⟨onePin_accepts (by decide) bad_free, secondPin_accepts (by decide) bad_free, bad_word⟩

/-- Even each labelled degree, together with both outputs and n, cannot repair the pair. -/
theorem no_combiner (f : Nat → List Nat → Bool → Bool → Bool) :
    ¬ (∀ n m, 0 < n → m < 2^slots n →
      (f n (degreeList n m) (answer n 3 m T) (answer n 3 m template) = true ↔
       graphWord n m ∈ graphLanguage)) := by
  intro sol
  have neg := sol 11 groetzsch (by decide) (by decide)
  have pos := sol 11 rewired (by decide) (by decide)
  rw [onePin_accepts (by decide) bad_free,secondPin_accepts (by decide) bad_free,same_degree] at neg
  rw [onePin_accepts (by decide) good_free,secondPin_accepts (by decide) good_free] at pos
  exact bad_word (neg.mp (pos.mpr good_word))
end OpenGoat.PinTemplates
