import MixedOrbitCheck
import MixedRename

/- Jasonodomjr2 with ChatGPT. Soundness of the masks and the
   certificates for all mixed-grid symmetry steps. -/
namespace Packing43.Mixed.Orbit
open Finset Seeds

private theorem listed (j : Fin 6) : j ∈ sixPlaces := by fin_cases j <;> decide

private theorem different (w : Tail) (i b : Fin 6) (ne : w i ≠ b) :
    (allWords ^^^ M i b).testBit (encode w) = true := by
  have t := Bool.eq_false_iff.mpr (fun h => ne ((M_spec w i b).mp h))
  rw [Nat.testBit_xor,allWords_ok,t]
  rfl

private theorem someMask_ok (f : Fin 6 → ℕ) (js : List (Fin 6)) (n : ℕ)
    (j : Fin 6) (hj : j ∈ js) (h : (f j).testBit n = true) :
    (someMask f js).testBit n = true := by
  induction js with
  | nil => contradiction
  | cons i is ih =>
    rw [someMask,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hj with e|e
    · exact .inl (e ▸ h)
    · exact .inr (ih e)

private theorem shape_ok (y : TRow) (good : Mixed.allowed y) (nr : Nonrare y) :
    (shape y.1).testBit (encode y.2) = true := by
  unfold shape
  unfold Mixed.allowed at good
  by_cases zero : y.1 = 0
  · rw [ite_eq_left zero] at good ⊢
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨allowed_ok _ (fun _ _ e => .inl (good e)),different _ _ _ (nr zero)⟩
  rw [ite_eq_right zero] at good ⊢
  have valid : Seeds.valid true y.2 := by
    intro i j eq
    by_cases hi : i = 0
    · exact .inr ⟨hi.symm ▸ good.1,rfl⟩
    by_cases hj : j = 0
    · exact .inr ⟨eq.trans (hj.symm ▸ good.1),rfl⟩
    exact .inl (good.2 i j hi hj eq)
  have one : ∃ j : Fin 6, ∀ i, i ≠ 0 → i ≠ j → y.2 i ≠ 0 := by
    by_cases has : ∃ j, j ≠ 0 ∧ y.2 j = 0
    · obtain ⟨j,nj,eq⟩ := has
      exact ⟨j,fun i ni ne z => ne (good.2 _ _ ni nj (z.trans eq.symm))⟩
    exact ⟨0,fun i ni _ z => has ⟨i,ni,z⟩⟩
  obtain ⟨j,hj⟩ := one
  rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨allowed_ok _ valid,(M_spec _ _ _).mpr good.1⟩,
    someMask_ok _ _ _ j (listed _) ?_⟩
  rw [noOther,common_ok]
  intro i _
  split
  · exact allWords_ok _
  · next ne =>
      exact different _ _ _ (hj i (fun h => ne (.inl h)) (fun h => ne (.inr h)))

private theorem cellIn (r : TRow) (nr : Nonrare r) (i : Fin 6)
    (idx : active r.1 i) : loc (position r i).1 (position r i).2 ∈ chart r := by
  have d (h : i ≠ 0) : loc i (r.2 i) ∈ direct r.2 :=
    mem_image.mpr ⟨i,mem_erase.mpr ⟨h,mem_univ _⟩,rfl⟩
  have t (h : i ≠ 0) : loc (r.2 i) i ∈ transpose r.2 :=
    mem_image.mpr ⟨i,mem_erase.mpr ⟨h,mem_univ _⟩,rfl⟩
  by_cases z : r.1 = 0
  · rw [chart,ite_eq_left z,ite_eq_right (nr z),position,ite_eq_right (by omega : r.1 ≠ 2)]
    by_cases e : i = 0
    · subst i
      exact mem_insert_self _ _
    exact mem_insert_of_mem (d e)
  have nz := idx.resolve_left z
  rw [chart,ite_eq_right z,position]
  by_cases u : r.1 = 1
  · rw [ite_eq_left u,ite_eq_right (by omega : r.1 ≠ 2)]
    exact mem_insert_of_mem (d nz)
  rw [ite_eq_right u,ite_eq_left (by omega : r.1 = 2)]
  exact mem_insert_of_mem (t nz)

private theorem rev (r : TRow) (z : Fin 6 × Fin 6)
    (eq : r.2 (orient r.1 z).1 = (orient r.1 z).2) :
    position r (orient r.1 z).1 = z := by
  unfold position
  rw [eq]
  by_cases k : r.1 = 2 <;> simp [orient,k]

theorem candidateBits_ok {y : TRow} {D : List TRow}
    (good : Mixed.allowed y) (nr : Nonrare y)
    (safe : ∀ v ∈ D, Nonrare v ∧ Disjoint (chart v) (chart y)) :
    (candidateBits y.1 D).testBit (encode y.2) = true := by
  rw [candidateBits,Nat.testBit_and,Bool.and_eq_true,common_ok]
  refine ⟨shape_ok y good nr,?_⟩
  intro v hv
  rw [common_ok]
  intro i _
  unfold avoidBit
  dsimp only
  split
  · next h =>
      apply different
      intro eq
      have e := rev y (position v i) eq
      have a := cellIn y nr _ h.2
      rw [e] at a
      exact disjoint_left.mp (safe v hv).2 (cellIn v (safe v hv).1 i h.1) a
  · exact allWords_ok _



private theorem rowEq {f p : Perm} {w v : TRow}
    (check : moved f p w v = true) : renameT f p w = v := by
  rw [moved,Bool.and_eq_true,beq_iff_eq] at check
  obtain ⟨ht,h⟩ := check
  apply Prod.ext ((renameT_type _ _ _).trans ht)
  by_cases tr : w.1 = 2
  · rw [ite_eq_left tr] at h
    rw [renameT,ite_eq_left tr]
    funext j
    obtain ⟨i,rfl⟩ := f.surjective j
    exact (renameApply p f w.2 i).trans (rowTest_ok _ _ _ _ h i)
  · rw [ite_eq_right tr] at h
    rw [renameT,ite_eq_right tr]
    funext j
    obtain ⟨i,rfl⟩ := p.surjective j
    exact (renameApply f p w.2 i).trans (rowTest_ok _ _ _ _ h i)

variable {D : Finset TRow} {src dst : Array (List TRow)}

private theorem liftStep {E : List TRow} {y : TRow}
    (len : E.length = E.toFinset.card) (fresh : y ∉ E.toFinset)
    (good : Good (insert y E.toFinset))
    (testOK : ∃ cs, step y.1 E dst cs = true) :
    Reaches (insert y E.toFinset) dst := by
  have bit : (candidateBits y.1 E).testBit (encode y.2) = true := by
    have yin : y ∈ insert y E.toFinset := mem_insert_self _ _
    refine candidateBits_ok (good.rows _ yin) (good.nr _ yin) ?_
    intro v hv
    have he := List.mem_toFinset.mpr hv
    have vin : v ∈ insert y E.toFinset := mem_insert_of_mem he
    exact ⟨good.nr _ vin,good.dis _ vin _ yin (fun e => fresh (e ▸ he))⟩
  obtain ⟨cs,testOK⟩ := testOK
  rw [step,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at testOK
  have pbit : (proposed cs).testBit (encode y.2) = true := by
    have ht := congrArg (fun n => Nat.testBit n (encode y.2)) testOK.1
    simpa [Nat.testBit_and,bit] using ht
  obtain ⟨c,hc,eq⟩ := proposed_ok cs _ pbit
  let F := dst.getD c.e []
  have checked := testOK.2 c hc
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true,beq_iff_eq,eq] at checked
  obtain ⟨⟨⟨⟨⟨hf,hp⟩,fz⟩,pz⟩,size⟩,move⟩ := checked
  let f := Equiv.ofBijective c.f (permTest_ok _ hf)
  let p := Equiv.ofBijective c.p (permTest_ok _ hp)
  let X := insert y E.toFinset
  have inc : X.image (renameT f p) ⊆ F.toFinset := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    have m : w ∈ y :: E := by simpa [X] using hw
    obtain ⟨u,hu,ok⟩ := move w m
    rw [rowEq (f := f) (p := p) ok]
    exact List.mem_toFinset.mpr hu
  have xc : X.card = E.length+1 := by rw [len]; exact card_insert_of_notMem fresh
  have cap := F.toFinset_card_le
  have count : (X.image (renameT f p)).card = X.card :=
    card_image_of_injective _ (renameT_inj f p)
  change F.length ≤ E.length+1 at size
  have equal := eq_of_subset_of_card_le inc (by omega)
  have l : F.length = X.card := by
    rw [equal] at count
    omega
  have mem : F ∈ dst := by
    unfold F
    rw [Array.getD_eq_getD_getElem?,Array.getD_getElem?]
    split
    · exact Array.getElem_mem _
    · next bad =>
        unfold F at l
        rw [Array.getD_eq_getD_getElem?,Array.getD_getElem?,dite_eq_right bad,List.length_nil] at l
        omega
  exact ⟨F,mem,f,p,Fin.ext fz,Fin.ext pz,l,equal.symm⟩

private theorem compose (f p g q : Perm) :
    renameT g q ∘ renameT f p = renameT (f.trans g) (p.trans q) := by
  funext r
  by_cases tr : r.1 = 2
  · simp only [Function.comp_apply,renameT,tr,ite_true]
    rfl
  · simp only [Function.comp_apply,renameT,tr,ite_false]
    rfl

theorem pushRow {y : TRow} (fresh : y ∉ D) (good : Good (insert y D))
    (reach : Reaches D src) (tests : Steps y.1 src dst) : Reaches (insert y D) dst := by
  obtain ⟨E,he,f,p,fz,pz,len,e⟩ := reach
  let z := renameT f p y
  have distinct : z ∉ E.toFinset := by
    rw [e]
    intro h
    obtain ⟨v,hv,h⟩ := mem_image.mp h
    exact fresh (renameT_inj f p h ▸ hv)
  have u : insert z E.toFinset = (insert y D).image (renameT f p) := by
    rw [e,image_insert]
  have n : E.length = E.toFinset.card := by rw [e,card_image_of_injective _ (renameT_inj _ _),len]
  have a : Good (insert z E.toFinset) := by rw [u]; exact good.rename f p fz pz
  have next : ∃ cs, step z.1 E dst cs = true := by
    rw [show z.1 = y.1 from renameT_type _ _ _]
    exact tests E he
  obtain ⟨B,hB,g,q,gz,qz,sz,eq⟩ := liftStep n distinct a next
  rw [u,image_image,compose] at eq
  rw [u,card_image_of_injective _ (renameT_inj f p)] at sz
  exact ⟨B,hB,f.trans g,p.trans q,by simp [fz,gz],by simp [pz,qz],sz,eq⟩


theorem advance {a b c : ℕ} {k : Fin 3}
    (base : Covers a b c src) (tests : Steps k src dst) :
    Covers (a + if k = 0 then 1 else 0)
      (b + if k = 1 then 1 else 0) (c + if k = 2 then 1 else 0) dst := by
  intro D good ca cb cc
  have pos : 0 < count D k := by
    fin_cases k <;> simp at ca cb cc ⊢ <;> omega
  obtain ⟨y,hy⟩ := card_pos.mp pos
  obtain ⟨ym,yt⟩ := mem_filter.mp hy
  let P := D.erase y
  have sub : P ⊆ D := erase_subset _ _
  have valid : Good P :=
    ⟨fun _ h => good.rows _ (sub h),fun _ h => good.nr _ (sub h),
     fun _ h _ t => good.dis _ (sub h) _ (sub t)⟩
  have eq : insert y P = D := insert_erase ym
  have fresh : y ∉ P := notMem_erase _ _
  have ct (t : Fin 3) : count D t = count P t + (if k = t then 1 else 0) := by
    unfold count
    rw [←eq,filter_insert,yt]
    split
    · rw [card_insert_of_notMem (fun h => fresh (mem_filter.mp h).1)]
    · rw [add_zero]
  rw [ct 0] at ca
  rw [ct 1] at cb
  rw [ct 2] at cc
  have small := base P valid (Nat.add_right_cancel ca) (Nat.add_right_cancel cb)
    (Nat.add_right_cancel cc)
  rw [←eq]
  exact pushRow fresh (eq.symm ▸ good) small (yt.symm ▸ tests)

theorem beginZero {stage : Array (List TRow)} (h : [] ∈ stage) :
    Covers 0 0 0 stage := by
  intro D _ a b c
  have empty : D = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    have z : count D y.1 = 0 := by
      have : y.1 = 0 ∨ y.1 = 1 ∨ y.1 = 2 := by omega
      rcases this with i | i | i <;> rw [i] <;> assumption
    have nz : count D y.1 ≠ 0 := card_ne_zero.mpr ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
    exact nz z
  subst D
  exact ⟨[],h,Equiv.refl _,Equiv.refl _,rfl,rfl,rfl,by simp⟩

end Packing43.Mixed.Orbit
#print axioms Packing43.Mixed.Orbit.advance

