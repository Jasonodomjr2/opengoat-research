import RunMasksProof
import RunSearch
import SparseOrder

/- Jasonodomjr2 with ChatGPT. The initial candidate list contains each
   remaining permutation, at the correct price. The three seed rows
   also initialize the masks for all possible free extra tails. -/
namespace Packing43.Run
open Finset Seeds Sparse

variable {U : Finset T} {g : T → Fin 6} {E : List T}
  (r : Root U g 1) (sub : E.toFinset ⊆ group U g 1)

include sub in
private theorem seedMem {v : T} (hv : v ∈ E.toFinset) :
    v ∈ U ∧ Function.Injective v ∧ g v = 1 := by
  obtain ⟨m,eq⟩ := mem_filter.mp (sub hv)
  exact ⟨(mem_filter.mp m).1,(mem_filter.mp m).2,eq⟩

include r sub in
private theorem seedCompatible {w : T} (hw : w ∈ U) (out : w ∉ E.toFinset) :
    compatible E w = true := by
  rw [compatible,List.all_eq_true]
  intro v hv
  have h := List.mem_toFinset.mpr hv
  have ne : w ≠ v := fun eq => out (eq.symm ▸ h)
  have t := r.labeled.sparse w hw v (seedMem sub h).1 ne
  rw [decide_eq_true_eq,agr_eq]
  unfold score at t
  omega

include r sub in
theorem initMask :
    let pool := extras.filter (compatible E)
    let mask := cacheMasks pool
    let m := E.foldl (fun a v => add a (mask.lookup v)) (init pool)
    (∀ w ∈ U, ¬Function.Injective w → w ∈ pool) ∧
      MaskOK pool m E.toFinset (U.filter fun w => ¬Function.Injective w) g 1 := by
  intro pool mask m
  have cover (w : T) (hw : w ∈ U) (no : ¬Function.Injective w) : w ∈ pool := by
    have out : w ∉ E.toFinset := fun h => no (seedMem sub h).2.1
    refine List.mem_filter.mpr ⟨?_,seedCompatible r sub hw out⟩
    rcases r.problem with h | h
    · exact (no (h.1 w hw)).elim
    obtain ⟨_,_,_,_,extra,_⟩ := restrict r.labeled h
    exact mem_extras w (h.2.2.1 w hw) (extra w hw no).1
  have inc : E.toFinset ∪ (U.filter fun w => ¬Function.Injective w) ⊆ U :=
    union_subset (fun _ hw => (seedMem sub hw).1) (filter_subset _ _)
  refine ⟨cover,foldOK ?_ ?_ ?_ ?_⟩
  · intro w hw
    exact cover w (mem_filter.mp hw).1 (mem_filter.mp hw).2
  · intro v hv
    exact congrArg Fin.val (seedMem sub (List.mem_toFinset.mpr hv)).2.2
  · exact disjoint_left.mpr fun _ h t => (mem_filter.mp t).2 (seedMem sub h).2.1
  exact ⟨fun w hw => r.labeled.labels w (inc hw),
    fun w hw u hu => r.labeled.sparse w (inc hw) u (inc hu)⟩

include r sub in
theorem initCand (nd : E.Nodup) :
    ∀ w ∈ (U.filter Function.Injective) \ E.toFinset,
      ∃ i ∈ initial E, i.row = pack w ∧ i.full = tailMiss E.toFinset w := by
  intro w hw
  obtain ⟨m,out⟩ := mem_sdiff.mp hw
  obtain ⟨wu,inj⟩ := mem_filter.mp m
  have hi := List.mem_filter.mpr ⟨mem_perms w inj,seedCompatible r sub wu out⟩
  refine ⟨_,List.mem_map.mpr ⟨w,hi,rfl⟩,rfl,?_⟩
  have e : (E.filter fun v => agr w v == 0).toFinset =
      E.toFinset.filter fun v => overlap w v = 0 := by
    ext v
    simp [agr_eq]
  change (E.filter fun v => agr w v == 0).length = _
  rw [← List.toFinset_card_of_nodup (nd.filter _),e]
  rfl

theorem zeroPrice (_r : Root U g 1) (sub : E.toFinset ⊆ group U g 1) : price E.toFinset g = 0 := by
  unfold price misses
  refine sum_eq_zero fun w hw => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro v hv
  obtain ⟨m,t⟩ := mem_filter.mp hv
  have eq := (seedMem sub hw).2.2.trans (seedMem sub m).2.2.symm
  rw [score,ite_eq_left eq] at t
  omega

end Packing43.Run
#print axioms Packing43.Run.initMask
#print axioms Packing43.Run.initCand
#print axioms Packing43.Run.zeroPrice
