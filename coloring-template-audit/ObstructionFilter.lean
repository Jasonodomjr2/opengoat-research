import RegressionPair

namespace OpenGoat.PinTemplates
open OpenGoat.CompactColoring OpenGoat.ColoringWalks PEqualNP.UniformTemplate
open PEqualNP.Outside.L_lib_7447_aux (T)
open PEqualNP.Outside.L_lib_7483 (template)

/-- Check an offered map from the 11 vertices into the input graph.
Only preservation of the 20 edges is required. -/
def obstruction (n m : Nat) (image : Nat → Nat) : Bool :=
  (List.range 11).all (fun u => image u < n) &&
  (mycielski 5 rim).all (fun (u,v) => adj m (image u) (image v))

theorem rejection_sound {n m : Nat} {image : Nat → Nat} (h : obstruction n m image = true) :
    graphWord n m ∉ graphLanguage := by
  intro hc
  have hc' := (canonical_iff n m).mp hc
  obtain ⟨g,bound,pg⟩ := PEqualNP.Outside.L_lib_25473_aux.C.decode_col hc'
  simp only [obstruction,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  have eBound : ∀ e ∈ mycielski 5 rim, e.1 < 11 ∧ e.2 < 11 := by
    simp [mycielski,rim,List.range_succ] <;> decide
  have col : ∃ c : Nat → Fin 3, ∀ e ∈ mycielski 5 rim, c e.1 ≠ c e.2 := by
    refine ⟨fun u => ⟨g (image u) % 3,Nat.mod_lt _ (by decide)⟩, ?_⟩
    rintro ⟨u,v⟩ he eq
    obtain ⟨hu,hv⟩ := eBound _ he
    apply pg (image u) (h.1 _ hu) (image v) (h.1 _ hv) (h.2 _ he)
    simpa only [Nat.mod_eq_of_lt (bound _ (h.1 _ hu)),Nat.mod_eq_of_lt (bound _ (h.1 _ hv))]
      using congrArg Fin.val eq
  have hb : ∀ e ∈ mycielski 5 rim, e.1 < e.2 ∧ e.2 < 11 := by
    simp [mycielski,rim,List.range_succ] <;> decide
  have eq : graphWord 11 groetzsch = compactOfEdges 11 (mycielski 5 rim) := by decide +kernel
  apply bad_word
  rw [eq, compactOfEdges_iff _ _ hb, signs_iff]
  exact col

/-- Given an obstruction map, reject it before running the two original filters. -/
def repaired (n m : Nat) (image : Nat → Nat) : Bool :=
  !obstruction n m image && answer n 3 m T && answer n 3 m template

theorem preserves_colorable {n m : Nat} (hn : 0 < n) (hc : graphWord n m ∈ graphLanguage)
    (image : Nat → Nat) : repaired n m image = true := by
  have h := (canonical_iff n m).mp hc
  have no : obstruction n m image = false := Bool.eq_false_iff.mpr (fun ho => rejection_sound ho hc)
  simp [repaired,no,PEqualNP.Outside.L_lib_7447_aux.sound n m hn h,
    PEqualNP.Outside.L_lib_7483.complete n m hn h]

theorem strict_repair : repaired 11 groetzsch id = false ∧ repaired 11 rewired id = true := by
  constructor
  · have hit : obstruction 11 groetzsch id = true := by decide +kernel
    simp [repaired,hit]
  · exact preserves_colorable (by decide) good_word id
end OpenGoat.PinTemplates
