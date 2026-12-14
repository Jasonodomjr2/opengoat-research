import Symmetry

/- Jasonodomjr2 with ChatGPT.
   Soundness of symmetry certificates for the 26-row problem.
   A stage records a finite family of representatives of partial seeds.
   We only need that every admissible extension has a representative.
   Extra checks and repeated representatives cause no omission. -/
namespace Packing43.Seeds
open Finset

theorem permTest_ok (f : Tail) (h : permTest f = true) : Function.Bijective f := by
  unfold permTest at h
  rw [beq_iff_eq] at h
  have sur : Function.Surjective f := by
    intro i
    have bit : (63 : ℕ).testBit i.val = true := by fin_cases i <;> decide
    rw [← h] at bit
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
        decide_eq_true_eq] at bit
    rcases bit with ((((h|h)|h)|h)|h)|h
    · exact ⟨0,Fin.ext h⟩
    · exact ⟨1,Fin.ext h⟩
    · exact ⟨2,Fin.ext h⟩
    · exact ⟨3,Fin.ext h⟩
    · exact ⟨4,Fin.ext h⟩
    · exact ⟨5,Fin.ext h⟩
  exact ⟨Finite.injective_iff_surjective.mpr sur,sur⟩

theorem rowTest_ok (f p w v : Tail) (h : rowTest f p w v = true) (i : Fin 6) :
    f (w i) = v (p i) := by
  simp only [rowTest,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := h
  apply Fin.ext
  fin_cases i <;> assumption

theorem proposed_ok (cs : List SymCert) (w : Tail) (h : (proposed cs).testBit (encode w) = true) :
    ∃ c ∈ cs, c.w = w := by
  induction cs with
  | nil => simp [proposed] at h
  | cons c cs ih =>
    simp only [proposed,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,
      Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with he|hr
    · exact ⟨c,List.mem_cons_self,encode_inj he⟩
    · obtain ⟨d,hd,he⟩ := ih hr
      exact ⟨d,List.mem_cons_of_mem _ hd,he⟩


abbrev Perm := Equiv.Perm (Fin 6)
def rename (f p : Perm) (w : Tail) : Tail := fun j => f (w (p.symm j))

variable (f p : Perm)
theorem renameApply (w : Tail) (i : Fin 6) : rename f p w (p i) = f (w i) := by simp [rename]

theorem renameInjective : Function.Injective (rename f p) := by
  intro w v h
  funext i
  apply f.injective
  rw [←renameApply f p w i,←renameApply f p v i,h]

theorem renameOverlap (w v : Tail) : overlap (rename f p w) (rename f p v) = overlap w v := by
  symm
  refine card_bij (fun i _ => p i) ?_ (fun i _ j _ eq => p.injective eq) ?_
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [renameApply,renameApply,(mem_filter.mp hi).2]
  · intro j hj
    exact ⟨p.symm j,mem_filter.mpr ⟨mem_univ _,f.injective (mem_filter.mp hj).2⟩,p.apply_symm_apply j⟩

theorem renameExcess (z : f 0 = 0) (w : Tail) : excess (rename f p w) = excess w := by
  suffices zeroes w = zeroes (rename f p w) by rw [excess,excess,this]
  refine card_bij (fun i _ => p i) ?_ (fun i _ j _ eq => p.injective eq) ?_
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [renameApply,(mem_filter.mp hi).2,z]
  · intro j hj
    exact ⟨p.symm j,mem_filter.mpr ⟨mem_univ _,f.injective ((mem_filter.mp hj).2.trans z.symm)⟩,
      p.apply_symm_apply j⟩

theorem renameCost (z : f 0 = 0) (D : Finset Tail) (w : Tail) :
    cost (D.image (rename f p)) (rename f p w) = cost D w := by
  unfold cost
  rw [renameExcess f p z,filter_image,card_image_of_injective _ (renameInjective f p)]
  simp only [renameOverlap]

theorem renamePerm (w : Tail) :
    Function.Injective (rename f p w) ↔ Function.Injective w := by
  constructor
  · intro h i j eq
    apply p.injective
    apply h
    rw [renameApply,renameApply,eq]
  · intro h i j eq
    exact p.symm.injective (h (f.injective eq))


variable {spare : Bool} {D T : Finset Tail}

theorem SeedCase.relabel (seed : SeedCase spare D T) (z : spare = true → f 0 = 0) :
    SeedCase spare (D.image (rename f p)) (T.image (rename f p)) := by
  have inj := renameInjective f p
  refine ⟨(card_image_of_injective _ inj).trans seed.seedSize,
    (card_image_of_injective _ inj).trans seed.restSize,?_,?_,?_,?_,?_,?_⟩
  · refine disjoint_left.mpr ?_
    intro w hd ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    obtain ⟨u,hu,eq⟩ := mem_image.mp ht
    exact disjoint_left.mp seed.separate hv (inj eq ▸ hu)
  · rw [←image_union]
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    intro i j eq
    rcases seed.good v hv _ _ (f.injective eq) with h|⟨h,hs⟩
    · exact .inl (p.symm.injective h)
    · exact .inr ⟨(congrArg f h).trans (z hs),hs⟩
  · rw [←image_union]
    intro w hw v hv
    obtain ⟨w,hwo,rfl⟩ := mem_image.mp hw
    obtain ⟨v,hvo,rfl⟩ := mem_image.mp hv
    intro ne
    rw [renameOverlap]
    exact seed.sparse w hwo v hvo fun e => ne (congrArg (rename f p) e)
  · intro w hw v hv
    obtain ⟨w,hwo,rfl⟩ := mem_image.mp hw
    obtain ⟨v,hvo,rfl⟩ := mem_image.mp hv
    intro ne
    rw [renameOverlap]
    exact seed.deranged w hwo v hvo fun e => ne (congrArg (rename f p) e)
  · rw [filter_image,card_image_of_injective _ inj]
    simp only [renamePerm]
    exact seed.four
  · intro hs
    rw [sum_image inj.injOn,sum_image inj.injOn]
    simp only [renameExcess f p (z hs),renameCost f p (z hs)]
    exact seed.budget hs

theorem startIdentity (seed : SeedCase spare D T) :
    ∃ D' T', SeedCase spare D' T' ∧ (id : Tail) ∈ D' := by
  have h := seed.four
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (D.filter Function.Injective).card by omega)
  obtain ⟨hd,inj⟩ := mem_filter.mp hw
  let e : Perm := Equiv.ofBijective w ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨_,_,seed.relabel (Equiv.refl _) e (fun _ => rfl),mem_image.mpr ⟨w,hd,?_⟩⟩
  funext i
  exact e.apply_symm_apply i


/-- The current representative occurs inside a full seed.
    We track both length and cardinality to exclude duplicate entries. -/
def extendsSeed (spare : Bool) (k : ℕ) (L : List Tail) : Prop :=
  L.length = k ∧ L.toFinset.card = k ∧ ∃ D T, SeedCase spare D T ∧ L.toFinset ⊆ D

def level (spare : Bool) (k : ℕ) (stage : Array (List Tail)) : Prop :=
  ∃ L ∈ stage, extendsSeed spare k L

theorem certificate_ok {k : ℕ} {L : List Tail} {stage : Array (List Tail)} {c : SymCert}
    (seed : SeedCase spare D T) (sub : L.toFinset ⊆ D)
    (len : L.length = k) (sz : L.toFinset.card = k)
    (row : c.w ∈ D) (fresh : c.w ∉ L.toFinset)
    (cert : checkCert spare L stage c = true) :
    level spare (k+1) stage := by
  let E := stage.getD c.e []
  simp only [checkCert,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true,Bool.or_eq_true,beq_iff_eq] at cert
  obtain ⟨⟨⟨⟨hf,hp⟩,hz⟩,size⟩,check⟩ := cert
  let F := Equiv.ofBijective c.f (permTest_ok c.f hf)
  let P := Equiv.ofBijective c.p (permTest_ok c.p hp)
  have fzero (s : spare = true) : F 0 = 0 := by
    rcases hz with b|z
    · simp [s] at b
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
  refine ⟨E,em,lenE,card,_,_,seed.relabel F P fzero,?_⟩
  rw [←eq]
  exact image_subset_image (insert_subset row sub)


theorem step_ok {k : ℕ} {L : List Tail} {stage : Array (List Tail)}
    {final : Bool} {cs : List SymCert}
    (next : (k < 4 ∧ final = false) ∨ (k = 4 ∧ final = true ∧ spare = true))
    (current : extendsSeed spare k L)
    (checked : checkStep spare final L stage cs = true) :
    level spare (k+1) stage := by
  obtain ⟨len,sz,D,T,seed,sub⟩ := current
  have fetch : ∃ w ∈ D, w ∉ L.toFinset ∧ valid final w := by
    rcases next with ⟨hk,he⟩|⟨hk,he,hs⟩
    · have h := seed.four
      obtain ⟨w,hw,fresh⟩ := exists_mem_notMem_of_card_lt_card
        (show L.toFinset.card < (D.filter Function.Injective).card by omega)
      obtain ⟨hw,inj⟩ := mem_filter.mp hw
      exact ⟨w,hw,fresh,fun _ _ e => .inl (inj e)⟩
    · have h := seed.seedSize
      rw [hs] at h
      obtain ⟨w,hw,fresh⟩ := exists_mem_notMem_of_card_lt_card
        (show L.toFinset.card < D.card by simp [h,sz,hk])
      rw [he,←hs]
      exact ⟨w,hw,fresh,seed.good w (mem_union_left _ hw)⟩
  obtain ⟨w,hw,fresh,good⟩ := fetch
  have deranged (u : Tail) (hu : u ∈ L) : overlap u w = 0 := by
    have hu' := List.mem_toFinset.mpr hu
    exact seed.deranged u (sub hu') w hw (fun eq => fresh (eq ▸ hu'))
  have bit := further_ok L w good deranged
  simp only [checkStep,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at checked
  have h : (proposed cs).testBit (encode w) = true := by
    have both := congrArg (fun m : ℕ => m.testBit (encode w)) checked.1
    simpa [Nat.testBit_and,bit] using both
  obtain ⟨c,hc,rfl⟩ := proposed_ok cs w h
  exact certificate_ok seed sub len sz hw fresh (checked.2 c hc)

def coverage (spare final : Bool) (A B : Array (List Tail)) : Prop :=
  ∀ L ∈ A, ∃ cs, checkStep spare final L B cs = true

theorem levelStep {k : ℕ} {final : Bool} {A B : Array (List Tail)}
    (next : (k < 4 ∧ final = false) ∨ (k = 4 ∧ final = true ∧ spare = true))
    (current : level spare k A) (checks : coverage spare final A B) :
    level spare (k+1) B := by
  obtain ⟨L,hl,ext⟩ := current
  obtain ⟨cs,h⟩ := checks L hl
  exact step_ok next ext h


theorem firstLevel {A : Array (List Tail)}
    (h : [(id : Tail)] ∈ A) (seed : SeedCase spare D T) : level spare 1 A := by
  obtain ⟨D',T',other,mem⟩ := startIdentity seed
  exact ⟨_,h,rfl,by simp,D',T',other,by simpa⟩

theorem lastLevel {A : Array (List Tail)} (last : level spare (if spare then 5 else 4) A) :
    ∃ L ∈ A, ∃ T, SeedCase spare L.toFinset T := by
  obtain ⟨L,hl,_,sz,D,T,seed,sub⟩ := last
  have eq := eq_of_subset_of_card_le sub (by rw [sz,seed.seedSize])
  exact ⟨L,hl,T,eq.symm ▸ seed⟩

#print axioms levelStep
#print axioms firstLevel
#print axioms lastLevel
end Packing43.Seeds

