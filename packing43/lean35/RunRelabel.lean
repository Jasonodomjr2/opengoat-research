import SparseOrder

/- Jasonodomjr2 with ChatGPT.
   Relabeling the five ordinary first symbols changes neither adjacency
   nor cost. Number the chosen schedule 1 through 5 so that the executable
   search can visit the groups in a fixed order. -/
namespace Packing43.Sparse
open Finset Seeds

variable {U : Finset Tail} {g : Tail → Fin 6} {z : Fin 6} {E : List Tail}
    {code : Tail → ℕ} {labels : List (Fin 6)} {rows : Fin 6 → List Tail}
    {extra : List Tail} (σ : Perm) (zero : σ 0 = 0)

theorem scoreReindex (g : Tail → Fin 6) (w v : Tail) :
    score (σ ∘ g) w v = score g w v := by
  simp only [score,Function.comp_apply,σ.apply_eq_iff_eq]

theorem missesReindex (U : Finset Tail) (g : Tail → Fin 6) (w : Tail) :
    misses U (σ ∘ g) w = misses U g w := by simp only [misses,scoreReindex]

theorem priceReindex (U : Finset Tail) (g : Tail → Fin 6) :
    price U (σ ∘ g) = price U g := by simp only [price,missesReindex]

theorem groupReindex (U : Finset Tail) (g : Tail → Fin 6) (v : Fin 6) :
    group U (σ ∘ g) (σ v) = group U g v := by
  simp only [group,Function.comp_apply,σ.apply_eq_iff_eq]

include zero in
theorem nzReindex (v : Fin 6) : σ v ≠ 0 ↔ v ≠ 0 := by
  exact ⟨fun ne e => ne ((congrArg σ e).trans zero),
    fun ne e => ne (σ.injective (e.trans zero.symm))⟩

include zero in
theorem Labeled.reindex (l : Labeled U g) : Labeled U (σ ∘ g) := by
  refine ⟨fun w hw => (nzReindex σ zero _).mpr (l.labels w hw),?_⟩
  intro w hw v hv ne
  rw [scoreReindex]
  exact l.sparse w hw v hv ne

theorem fiveReindex (p : FiveCase U g) : FiveCase U (σ ∘ g) := by
  rw [FiveCase,priceReindex]
  exact p

include zero in
theorem fourReindex (p : FourCase U g) : FourCase U (σ ∘ g) := by
  obtain ⟨sz,num,good,⟨α,v,vn,cells⟩,budget,mat⟩ := p
  refine ⟨sz,num,good,⟨α,σ v,(nzReindex σ zero _).mpr vn,?_⟩,?_,?_⟩
  · intro w hw
    simp only [Function.comp_apply,σ.apply_eq_iff_eq]
    exact cells w hw
  · exact (priceReindex σ U g).le.trans budget
  · simp only [priceReindex,missesReindex]
    exact mat

include zero in
theorem Root.reindex (r : Root U g z) : Root U (σ ∘ g) (σ z) := by
  refine ⟨r.labeled.reindex σ zero,
    r.problem.imp (fiveReindex σ) (fourReindex σ zero),
    (nzReindex σ zero _).mpr r.nz,?_,?_⟩
  · intro v
    obtain ⟨v,rfl⟩ := σ.surjective v
    rw [nzReindex σ zero,groupReindex,groupReindex]
    exact r.maximal v
  · rw [groupReindex]
    exact r.three

include zero in
theorem Minimal.reindex (m : Minimal E U g z) : Minimal E U (σ ∘ g) (σ z) := by
  intro v
  obtain ⟨v,rfl⟩ := σ.surjective v
  rw [nzReindex σ zero,groupReindex,groupReindex]
  exact m v

include zero in
theorem Schedule.reindex (o : Schedule code U g z E labels rows extra) :
    Schedule code U (σ ∘ g) (σ z) E (labels.map σ) (rows ∘ σ.symm) extra := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,o.extras⟩
  · rw [← List.map_cons]
    ext v
    obtain ⟨v,rfl⟩ := σ.surjective v
    have eq : v ∈ (z :: labels) ↔ v ≠ 0 := by
      rw [← List.mem_toFinset,o.all,mem_erase]
      simp
    simp only [List.mem_toFinset,List.mem_map,σ.apply_eq_iff_eq,mem_erase,
      nzReindex σ zero,mem_univ,and_true,exists_eq_right,eq]
  · rw [← List.map_cons]
    exact o.distinct.map σ.injective
  · rw [← List.map_cons,List.pairwise_map]
    simp only [groupReindex]
    exact o.decreasing
  · rw [List.pairwise_map]
    simp only [groupReindex]
    exact o.ties
  · simp only [Function.comp_apply,σ.symm_apply_apply,groupReindex]
    exact o.seed
  · intro v hv
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp hv
    simp only [Function.comp_apply,σ.symm_apply_apply,groupReindex]
    exact o.others v vm
  · intro v
    obtain ⟨v,rfl⟩ := σ.surjective v
    simp only [Function.comp_apply,σ.symm_apply_apply,groupReindex]
    exact o.complete v

theorem Schedule.numbering (o : Schedule code U g z E labels rows extra) :
    ∃ π : Perm, π 0 = 0 ∧ π z = 1 ∧ labels.map π = [2,3,4,5] := by
  have n := List.toFinset_card_of_nodup o.distinct
  rw [o.all,card_erase_of_mem (mem_univ _),card_fin,List.length_cons] at n
  have n4 : labels.length = 4 := by omega
  have nd : (0 :: z :: labels).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,o.distinct⟩
    rw [← List.mem_toFinset,o.all]
    exact notMem_erase _ _
  obtain ⟨a,t,rfl,n3⟩ := List.length_eq_succ_iff.mp n4
  obtain ⟨b,t,rfl,n2⟩ := List.length_eq_succ_iff.mp n3
  obtain ⟨c,t,rfl,n1⟩ := List.length_eq_succ_iff.mp n2
  obtain ⟨d,t,rfl,n0⟩ := List.length_eq_succ_iff.mp n1
  obtain rfl := List.length_eq_zero_iff.mp n0
  let pick : Fin 6 → Fin 6 := [0,z,a,b,c,d].get
  have inj : Function.Injective pick := List.nodup_iff_injective_get.mp nd
  let p : Perm := Equiv.ofBijective pick ⟨inj,Finite.surjective_of_injective inj⟩
  have h0 : p.symm 0 = 0 := p.symm_apply_eq.mpr rfl
  have h1 : p.symm z = 1 := p.symm_apply_eq.mpr rfl
  have h2 : p.symm a = 2 := p.symm_apply_eq.mpr rfl
  have h3 : p.symm b = 3 := p.symm_apply_eq.mpr rfl
  have h4 : p.symm c = 4 := p.symm_apply_eq.mpr rfl
  have h5 : p.symm d = 5 := p.symm_apply_eq.mpr rfl
  exact ⟨p.symm,h0,h1,by simp only [List.map_cons,List.map_nil,h2,h3,h4,h5]⟩

theorem reindexSchedule (r : Root U g z) (sub : E.toFinset ⊆ group U g z)
    (m : Minimal E U g z) (o : Schedule code U g z E labels rows extra) :
    ∃ G rows', Root U G 1 ∧ E.toFinset ⊆ group U G 1 ∧ Minimal E U G 1 ∧
      Schedule code U G 1 E [2,3,4,5] rows' extra := by
  obtain ⟨π,h0,h1,hL⟩ := o.numbering
  have r' := r.reindex π h0
  have m' := m.reindex π h0
  have o' := o.reindex π h0
  have s' : E.toFinset ⊆ group U (π ∘ g) (π z) := by rw [groupReindex]; exact sub
  rw [h1] at r' m' o' s'
  rw [hL] at o'
  exact ⟨_,_,r',s',m',o'⟩

end Packing43.Sparse
#print axioms Packing43.Sparse.reindexSchedule
