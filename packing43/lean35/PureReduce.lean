import PureDefs
import PureStages

/- Jasonodomjr2 with ChatGPT.
   If every tail is a permutation, the whole chosen class can be
   normalized using unrestricted relabelings of the tail alphabet.
   Keep its cardinality unchanged throughout the orbit calculation. -/
namespace Packing43.Sparse
open Finset Seeds

variable {D T : Finset Tail} {n b c : ℕ} (f p : Perm)

theorem Pure.relabel (seed : Pure D T n b c) :
    Pure (D.image (rename f p)) (T.image (rename f p)) n b c := by
  have inj := renameInjective f p
  have cut : (∑ w ∈ T.image (rename f p), tailMiss (D.image (rename f p)) w) =
      ∑ w ∈ T, tailMiss D w := by
    rw [sum_image inj.injOn]
    refine sum_congr rfl fun w _ => ?_
    rw [tailMiss,filter_image,card_image_of_injective _ inj]
    simp only [renameOverlap,tailMiss]
  refine ⟨?_,?_,?_,?_,?_,cut.le.trans seed.cut,?_⟩
  · refine disjoint_left.mpr ?_
    intro w hd ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    obtain ⟨u,hu,eq⟩ := mem_image.mp ht
    exact disjoint_left.mp seed.separate hv (inj eq ▸ hu)
  · rw [card_image_of_injective _ inj,card_image_of_injective _ inj]
    exact seed.count
  · rw [← image_union]
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact (renamePerm f p v).mpr (seed.perm v hv)
  · intro w hw v hv ne
    obtain ⟨w,hwo,rfl⟩ := mem_image.mp hw
    obtain ⟨v,hvo,rfl⟩ := mem_image.mp hv
    rw [renameOverlap]
    exact seed.deranged w hwo v hvo fun e => ne (congrArg (rename f p) e)
  · rw [← image_union]
    intro w hw v hv ne
    obtain ⟨w,hwo,rfl⟩ := mem_image.mp hw
    obtain ⟨v,hvo,rfl⟩ := mem_image.mp hv
    rw [renameOverlap]
    exact seed.sparse w hwo v hvo fun e => ne (congrArg (rename f p) e)
  · obtain ⟨g,l,budget⟩ := seed.budget
    let g' := Function.extend (rename f p) g (fun _ => 0)
    have eq (w : Tail) : g' (rename f p w) = g w := inj.extend_apply _ _ _
    have relation (w v : Tail) :
        score g' (rename f p w) (rename f p v) = score g w v := by
      rw [score,renameOverlap,eq,eq,score]
    refine ⟨g',⟨?_,?_⟩,?_⟩
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
      rw [eq]
      exact l.labels v hv
    · intro w hw v hv ne
      obtain ⟨w,hw0,rfl⟩ := mem_image.mp hw
      obtain ⟨v,hv0,rfl⟩ := mem_image.mp hv
      rw [relation]
      exact l.sparse w hw0 v hv0 (fun r => ne (congrArg _ r))
    · rw [cut,price,sum_image inj.injOn]
      simp only [misses,filter_image,card_image_of_injective _ inj,relation]
      exact budget

theorem PureCase.relabel (seed : PureCase D T) :
    PureCase (D.image (rename f p)) (T.image (rename f p)) := by
  unfold PureCase
  rw [card_image_of_injective _ (renameInjective f p)]
  exact seed.imp (Pure.relabel f p) (fun h => ⟨h.1,h.2.relabel f p⟩)

theorem PureCase.permutation (seed : PureCase D T) (w : Tail) (hw : w ∈ D) :
    Function.Injective w := by
  rcases seed with s|⟨_,s⟩ <;> exact s.perm w (mem_union_left _ hw)

theorem PureCase.disjointRows (seed : PureCase D T) :
    ∀ w ∈ D, ∀ v ∈ D, w ≠ v → overlap w v = 0 := by
  rcases seed with s|⟨_,s⟩ <;> exact s.deranged

namespace PureOrbit
variable {d k : ℕ} {A B : Array (List Tail)}

def state (d k : ℕ) (L : List Tail) : Prop :=
  L.length = k ∧ L.toFinset.card = k ∧
    ∃ D T : Finset Tail, D.card = d ∧ PureCase D T ∧ L.toFinset ⊆ D

def level (d k : ℕ) (stage : Array (List Tail)) : Prop :=
  ∃ L ∈ stage, state d k L

theorem carry {L : List Tail} {stage : Array (List Tail)} {c : SymCert}
    (sizeD : D.card = d) (seed : PureCase D T) (sub : L.toFinset ⊆ D)
    (len : L.length = k) (sz : L.toFinset.card = k)
    (row : c.w ∈ D) (fresh : c.w ∉ L.toFinset)
    (cert : checkCert false L stage c = true) :
    level d (k+1) stage := by
  let E := stage.getD c.e []
  simp only [checkCert,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true,Bool.or_eq_true,beq_iff_eq] at cert
  obtain ⟨⟨⟨⟨hf,hp⟩,hz⟩,size⟩,check⟩ := cert
  let F := Equiv.ofBijective c.f (permTest_ok c.f hf)
  let P := Equiv.ofBijective c.p (permTest_ok c.p hp)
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
  refine ⟨E,em,lenE,card,_,_,(card_image_of_injective _ (renameInjective F P)).trans sizeD,
    seed.relabel F P,?_⟩
  rw [←eq]
  exact image_subset_image (insert_subset row sub)

theorem step (next : k < d) (cur : level d k A) (cover : coverage false false A B) :
    level d (k+1) B := by
  obtain ⟨L,hl,len,sz,D,T,sizeD,seed,sub⟩ := cur
  obtain ⟨cs,checked⟩ := cover L hl
  obtain ⟨w,hw,fresh⟩ := exists_mem_notMem_of_card_lt_card
    (show L.toFinset.card < D.card by omega)
  have good : valid false w := fun _ _ eq => .inl (seed.permutation w hw eq)
  have deranged (u : Tail) (hu : u ∈ L) : overlap u w = 0 := by
    have hu' := List.mem_toFinset.mpr hu
    exact seed.disjointRows u (sub hu') w hw (fun eq => fresh (eq ▸ hu'))
  have bit := further_ok L w good deranged
  simp only [checkStep,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at checked
  have h : (proposed cs).testBit (encode w) = true := by
    have both := congrArg (fun m : ℕ => m.testBit (encode w)) checked.1
    simpa [Nat.testBit_and,bit] using both
  obtain ⟨c,hc,rfl⟩ := proposed_ok cs w h
  exact carry sizeD seed sub len sz hw fresh (checked.2 c hc)

theorem first (seed : PureCase D T) (lo : 3 ≤ D.card) : level D.card 1 stage61 := by
  have eq : [(id : Tail)] = stage6_1_0 := by
    unfold stage6_1_0
    congr 1
    funext i
    fin_cases i <;> rfl
  have init : [(id : Tail)] ∈ stage61 := by rw [eq,Array.mem_def]; exact List.mem_cons_self
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < D.card by omega)
  have inj := seed.permutation w hw
  let e : Perm := Equiv.ofBijective w ⟨inj,Finite.surjective_of_injective inj⟩
  have transformed := seed.relabel (Equiv.refl _) e
  have mem : (id : Tail) ∈ D.image (rename (Equiv.refl _) e) :=
    mem_image.mpr ⟨w,hw,funext (fun i => e.apply_symm_apply i)⟩
  refine ⟨_,init,rfl,by simp,_,_,card_image_of_injective _ (renameInjective (Equiv.refl _) e),
    transformed,by simpa using mem⟩

theorem close (same : d = k) (cur : level d k A) (checked : Reject A) : False := by
  obtain ⟨L,hl,_,sz,D,T,sizeD,seed,sub⟩ := cur
  have eq := eq_of_subset_of_card_le sub (by rw [sz,sizeD,same])
  exact checked L hl T (eq.symm ▸ seed)

end PureOrbit

open PureOrbit in
theorem rejectAll (checked : Reject stage63 ∧ Reject stage64 ∧ Reject stage65 ∧ Reject stage66)
    {D T : Finset Tail} (lo : 3 ≤ D.card) (hi : D.card ≤ 6) (seed : PureCase D T) : False := by
  have h1 := first seed lo
  have h2 := step (by omega) h1 cover61
  have h3 := step (by omega) h2 cover62
  by_cases eq : D.card = 3
  · exact close eq h3 checked.1
  have h4 := step (by omega) h3 cover63
  by_cases eq4 : D.card = 4
  · exact close eq4 h4 checked.2.1
  have h5 := step (by omega) h4 cover64
  by_cases eq5 : D.card = 5
  · exact close eq5 h5 checked.2.2.1
  have h6 := step (by omega) h5 cover65
  exact close (by omega) h6 checked.2.2.2

end Packing43.Sparse
#print axioms Packing43.Sparse.rejectAll
