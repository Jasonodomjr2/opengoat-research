import SparsePrune
import OrbitCover

/- Jasonodomjr2 with ChatGPT.
   Kernel-checked symmetry reduction of the sparse tests. A triple of
   permutations in a largest group can be carried to one of the 40
   triples in stage53, while all input conditions are preserved. -/
namespace Packing43.Sparse
open Finset Seeds

variable {U : Finset Tail} {g : Tail → Fin 6} {z : Fin 6}

private theorem renameZeros (f p : Perm) (zero : f 0 = 0) (w : Tail) (α : Fin 6) :
    ((univ.erase (p α)).filter fun i => rename f p w i = 0).card =
      ((univ.erase α).filter fun i => w i = 0).card := by
  symm
  refine card_bij (fun i _ => p i) ?_ (fun i _ j _ e => p.injective e) ?_
  · intro i hi
    obtain ⟨m,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => (mem_erase.mp m).1
      (p.injective e),mem_univ _⟩,by rw [renameApply,h,zero]⟩
  · intro j hj
    obtain ⟨m,h⟩ := mem_filter.mp hj
    refine ⟨p.symm j,mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,f.injective
      (h.trans zero.symm)⟩,p.apply_symm_apply j⟩
    intro e
    exact (mem_erase.mp m).1 ((p.apply_symm_apply j).symm.trans (congrArg p e))

theorem relabel (r : Root U g z) (f p : Perm) (zero : f 0 = 0) :
    ∃ G, Root (U.image (rename f p)) G z ∧
      group (U.image (rename f p)) G z = (group U g z).image (rename f p) := by
  let G := Function.extend (rename f p) g (fun _ => 0)
  have inj := renameInjective f p
  have eq (w : Tail) : G (rename f p w) = g w := inj.extend_apply _ _ w
  have scoreEq (w u : Tail) : score G (rename f p w) (rename f p u) = score g w u := by
    rw [score,renameOverlap,eq,eq,score]
  have groupEq (v : Fin 6) : group (U.image (rename f p)) G v =
      (group U g v).image (rename f p) := by
    unfold group
    rw [filter_image,filter_image]
    simp only [renamePerm,eq]
  have count (v : Fin 6) : (group (U.image (rename f p)) G v).card = (group U g v).card := by
    rw [groupEq,card_image_of_injective _ inj]
  have missesEq (w : Tail) : misses (U.image (rename f p)) G (rename f p w) = misses U g w := by
    unfold misses
    rw [filter_image,card_image_of_injective _ inj]
    simp only [scoreEq]
  have priceEq : price (U.image (rename f p)) G = price U g := by
    unfold price
    rw [sum_image inj.injOn]
    exact sum_congr rfl fun w _ => missesEq w
  refine ⟨G,⟨⟨?_,?_⟩,?_,r.nz,?_,?_⟩,groupEq z⟩
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    rw [eq]
    exact r.labeled.labels u hu
  · intro w hw v hv ne
    obtain ⟨w,wm,rfl⟩ := mem_image.mp hw
    obtain ⟨v,vm,rfl⟩ := mem_image.mp hv
    rw [scoreEq]
    exact r.labeled.sparse w wm v vm (fun e => ne (congrArg (rename f p) e))
  · rcases r.problem with ⟨good,h⟩ | ⟨n,q,good,⟨α,v,vn,cell⟩,budget,mat⟩
    · left
      refine ⟨?_,?_⟩
      · intro w hw
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
        exact (renamePerm f p u).mpr (good u hu)
      · rw [card_image_of_injective _ inj,priceEq]
        exact h
    right
    refine ⟨(card_image_of_injective _ inj).trans n,?_,?_,⟨p α,v,vn,?_⟩,priceEq.le.trans budget,?_⟩
    · rw [filter_image,card_image_of_injective _ inj]
      simp only [renamePerm]
      exact q
    · intro w hw i j e
      obtain ⟨w,wm,rfl⟩ := mem_image.mp hw
      rcases good w wm _ _ (f.injective e) with h | ⟨h,b⟩
      · exact .inl (p.symm.injective h)
      · exact .inr ⟨(congrArg f h).trans zero,b⟩
    · intro w hw
      obtain ⟨w,wm,rfl⟩ := mem_image.mp hw
      rw [eq,renameZeros f p zero]
      exact cell w wm
    · rcases mat with h | h
      · exact .inl (priceEq.le.trans h)
      right
      intro w hw
      obtain ⟨w,wm,rfl⟩ := mem_image.mp hw
      rw [missesEq]
      exact h w wm
  · intro v vn
    rw [count,count]
    exact r.maximal v vn
  · rw [count]
    exact r.three

def state (k : ℕ) (L : List Tail) : Prop :=
  L.length = k ∧ L.toFinset.card = k ∧
    ∃ U g z, Root U g z ∧ L.toFinset ⊆ group U g z

def level (k : ℕ) (stage : Array (List Tail)) : Prop :=
  ∃ L ∈ stage, state k L

theorem advanceCertificate {k : ℕ} {L : List Tail} {stage : Array (List Tail)} {c : SymCert}
    (r : Root U g z) (sub : L.toFinset ⊆ group U g z)
    (len : L.length = k) (sz : L.toFinset.card = k)
    (row : c.w ∈ group U g z) (fresh : c.w ∉ L.toFinset)
    (cert : checkCert true L stage c = true) :
    level (k+1) stage := by
  let E := stage.getD c.e []
  simp only [checkCert,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true,Bool.or_eq_true,beq_iff_eq] at cert
  obtain ⟨⟨⟨⟨hf,hp⟩,hz⟩,size⟩,check⟩ := cert
  let F := Equiv.ofBijective c.f (permTest_ok c.f hf)
  let P := Equiv.ofBijective c.p (permTest_ok c.p hp)
  have fzero : F 0 = 0 := by
    rcases hz with b|z
    · simp at b
    · exact Fin.ext z
  let X := insert c.w L.toFinset
  have cover : X.image (rename F P) ⊆ E.toFinset := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    have member : u ∈ c.w :: L := by simpa [X] using hu
    obtain ⟨v,hv,eq⟩ := check u member
    have h : rename F P u = v := by
      funext j
      obtain ⟨i,rfl⟩ := P.surjective j
      rw [renameApply]
      exact rowTest_ok c.f c.p u v eq i
    rw [h]
    exact List.mem_toFinset.mpr hv
  have take : (X.image (rename F P)).card = k + 1 := by
    unfold X
    rw [card_image_of_injective _ (renameInjective F P),card_insert_of_notMem fresh,sz]
  have cap := E.toFinset_card_le
  have eq : X.image (rename F P) = E.toFinset :=
    eq_of_subset_of_card_le cover (by rw [take]; exact cap.trans (len ▸ size))
  have card : E.toFinset.card = k + 1 := by rw [←eq,take]
  have lenE : E.length = k + 1 := by
    change E.length ≤ L.length + 1 at size
    omega
  have em : E ∈ stage := by
    unfold E
    rw [Array.getD_eq_getD_getElem?,Array.getD_getElem?]
    split
    · exact Array.getElem_mem _
    · next bad =>
        unfold E at lenE
        rw [Array.getD_eq_getD_getElem?,Array.getD_getElem?,dite_eq_right bad] at lenE
        simp at lenE
  obtain ⟨G,root,eqG⟩ := relabel r F P fzero
  refine ⟨E,em,lenE,card,_,_,_,root,?_⟩
  rw [←eq,eqG]
  exact image_subset_image (insert_subset row sub)

theorem nextLevel {k : ℕ} {A B : Array (List Tail)} (small : k < 3)
    (current : level k A) (checks : coverage true false A B) :
    level (k+1) B := by
  obtain ⟨L,hl,len,sz,U,g,z,r,sub⟩ := current
  obtain ⟨cs,checked⟩ := checks L hl
  obtain ⟨w,hw,fresh⟩ := exists_mem_notMem_of_card_lt_card
    (show L.toFinset.card < (group U g z).card by have := r.three; omega)
  obtain ⟨wP,wz⟩ := mem_filter.mp hw
  obtain ⟨wm,wi⟩ := mem_filter.mp wP
  have good : valid false w := fun _ _ e => .inl (wi e)
  have deranged (u : Tail) (hu : u ∈ L) : overlap u w = 0 := by
    have um := List.mem_toFinset.mpr hu
    obtain ⟨uP,uz⟩ := mem_filter.mp (sub um)
    exact disjointTails r.labeled (mem_filter.mp uP).1 wm
      (fun eq => fresh (eq ▸ um)) (uz.trans wz.symm)
  have bit := further_ok L w good deranged
  simp only [checkStep,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at checked
  have h : (proposed cs).testBit (encode w) = true := by
    have both := congrArg (fun m : ℕ => m.testBit (encode w)) checked.1
    simpa [Nat.testBit_and,bit] using both
  obtain ⟨c,hc,rfl⟩ := proposed_ok cs w h
  exact advanceCertificate r sub len sz hw fresh (checked.2 c hc)

theorem representatives (r : Root U g z) : level 3 stage53 := by
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (group U g z).card by have := r.three; omega)
  have wi := (mem_filter.mp (mem_filter.mp hw).1).2
  let e : Perm := Equiv.ofBijective w ⟨wi,Finite.surjective_of_injective wi⟩
  obtain ⟨G,root,eqG⟩ := relabel r (Equiv.refl _) e rfl
  have first : (id : Tail) ∈ group (U.image (rename (Equiv.refl _) e)) G z := by
    rw [eqG]
    exact mem_image.mpr ⟨w,hw,funext (fun i => e.apply_symm_apply i)⟩
  have eq : [(id : Tail)] = stage5_1_0 := by
    unfold stage5_1_0
    congr 1
    funext i
    fin_cases i <;> rfl
  have init : [(id : Tail)] ∈ stage51 := by rw [eq,Array.mem_def]; exact List.mem_cons_self
  have h1 : level 1 stage51 := ⟨_,init,rfl,by simp,_,_,_,root,by simpa⟩
  have h2 := nextLevel (by decide) h1 cover51
  exact nextLevel (by decide) h2 cover52

def CheckRoots : Prop :=
  ∀ E ∈ stage53, ∀ U g z, Root U g z → Pruned U g z →
    E.toFinset ⊆ group U g z → False

theorem checkOfRoots (test : CheckRoots) : Check := by
  intro U g l q
  obtain ⟨z,r⟩ := chooseRoot l q
  obtain ⟨E,he,_,_,V,G,y,root,sub⟩ := representatives r
  exact test E he V G y root (prune root) sub

theorem sufficientRoots (test : CheckRoots) : M5A ∧ M5B ∧ FifteenSearch :=
  sufficient (checkOfRoots test)

end Packing43.Sparse
#print axioms Packing43.Sparse.sufficientRoots
