import OrbitCover
import SeedSix24Big
import Six24Rows13
import Extend

/- Jasonodomjr2 with ChatGPT. Normalize 24 rows with a full six-row class.
   Reuse the stage64 representative check, preserving the row-label budget. -/
namespace Packing43.Seeds
open Finset Normal
variable (f p : Perm)
variable {D T : Finset Tail}

theorem SeedSix24Big.relabel (seed : SeedSix24Big D T) :
    SeedSix24Big (D.image (rename f p)) (T.image (rename f p)) := by
  have inj := renameInjective f p
  refine ⟨(card_image_of_injective _ inj).trans seed.seedSize,
    (card_image_of_injective _ inj).trans seed.restSize,?_,?_,?_,?_,?_⟩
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
    · contradiction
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

  · obtain ⟨g, same, budget⟩ := seed.budget
    let g' := Function.extend (rename f p) g (fun _ => 0)
    have eq (w : Tail) : g' (rename f p w) = g w := inj.extend_apply _ _ _
    rw [← image_union]
    refine ⟨g', ?_, ?_⟩
    · intro w hw v hv ne h
      obtain ⟨w, hw0, rfl⟩ := mem_image.mp hw
      obtain ⟨v, hv0, rfl⟩ := mem_image.mp hv
      rw [eq, eq] at h
      rw [renameOverlap]
      exact same w hw0 v hv0 (fun r => ne (congrArg _ r)) h
    · unfold misses24
      rw [sum_image inj.injOn, sum_image inj.injOn]
      simp only [filter_image, card_image_of_injective _ inj, renameOverlap, eq]
      exact budget

namespace SixReduction13

theorem startIdentity13 (seed : SeedSix24Big D T) :
    ∃ D' T', SeedSix24Big D' T' ∧ (id : Tail) ∈ D' := by
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < D.card by rw [seed.seedSize]; decide)
  have inj : Function.Injective w := by
    intro i j eq
    exact (seed.good w (mem_union_left _ hw) i j eq).resolve_right (fun t => by cases t.2)
  let e : Perm := Equiv.ofBijective w ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨_,_,seed.relabel (Equiv.refl _) e,mem_image.mpr ⟨w,hw,?_⟩⟩
  funext i
  exact e.apply_symm_apply i

def extends24 (k : ℕ) (L : List Tail) : Prop :=
  L.length = k ∧ L.toFinset.card = k ∧ ∃ D T, SeedSix24Big D T ∧ L.toFinset ⊆ D

def level24 (k : ℕ) (stage : Array (List Tail)) : Prop :=
  ∃ L ∈ stage, extends24 k L

theorem certificate_ok24 {k : ℕ} {L : List Tail} {stage : Array (List Tail)} {c : SymCert}
    (seed : SeedSix24Big D T) (sub : L.toFinset ⊆ D)
    (len : L.length = k) (sz : L.toFinset.card = k)
    (row : c.w ∈ D) (fresh : c.w ∉ L.toFinset)
    (cert : checkCert false L stage c = true) :
    level24 (k+1) stage := by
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
  refine ⟨E,em,lenE,card,_,_,seed.relabel F P,?_⟩
  rw [←eq]
  exact image_subset_image (insert_subset row sub)


theorem step_ok24 {k : ℕ} {L : List Tail} {stage : Array (List Tail)}
    {cs : List SymCert}
    (next : k < 4)
    (current : extends24 k L)
    (checked : checkStep false false L stage cs = true) :
    level24 (k+1) stage := by
  obtain ⟨len,sz,D,T,seed,sub⟩ := current

  have h := seed.seedSize
  obtain ⟨w,hw,fresh⟩ := exists_mem_notMem_of_card_lt_card
    (show L.toFinset.card < D.card by omega)
  have good := seed.good w (mem_union_left T hw)
  have deranged (u : Tail) (hu : u ∈ L) : overlap u w = 0 := by
    have hu' := List.mem_toFinset.mpr hu
    exact seed.deranged u (sub hu') w hw (fun eq => fresh (eq ▸ hu'))
  have bit := further_ok L w good deranged
  simp only [checkStep,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at checked
  have h : (proposed cs).testBit (encode w) = true := by
    have both := congrArg (fun m : ℕ => m.testBit (encode w)) checked.1
    simpa [Nat.testBit_and,bit] using both
  obtain ⟨c,hc,rfl⟩ := proposed_ok cs w h
  exact certificate_ok24 seed sub len sz hw fresh (checked.2 c hc)

theorem levelStep24 {k : ℕ} {A B : Array (List Tail)}
    (next : k < 4)
    (current : level24 k A) (checks : coverage false false A B) :
    level24 (k+1) B := by
  obtain ⟨L,hl,ext⟩ := current
  obtain ⟨cs,h⟩ := checks L hl
  exact step_ok24 next ext h


theorem firstLevel24 {A : Array (List Tail)}
    (h : [(id : Tail)] ∈ A) (seed : SeedSix24Big D T) : level24 1 A := by
  obtain ⟨D',T',other,mem⟩ := startIdentity13 seed
  exact ⟨_,h,rfl,by simp,D',T',other,by simpa⟩

theorem lastLevel24 {A : Array (List Tail)} (last : level24 4 A) :
    ∃ L ∈ A, ∃ T, SeedSix24Big L.toFinset T := by
  obtain ⟨L,hl,_,sz,D,T,seed,sub⟩ := last
  have eq := eq_of_subset_of_card_le sub (by rw [sz,seed.seedSize])
  exact ⟨L,hl,T,eq.symm ▸ seed⟩

end SixReduction13

open SixReduction13 in
theorem reduceSix24Big {D T : Finset Tail} (seed : SeedSix24Big D T) :
    ∃ E ∈ stage64, ∃ U, SeedSix24Big E.toFinset U := by
  have eq : [(id : Tail)] = stage6_1_0 := by
    unfold stage6_1_0
    congr 1
    funext i
    fin_cases i <;> rfl
  have init : [(id : Tail)] ∈ stage61 := by rw [eq,Array.mem_def]; exact List.mem_cons_self
  have h1 := firstLevel24 init seed
  have h2 := levelStep24 (by decide) h1 cover61
  have h3 := levelStep24 (by decide) h2 cover62
  have h4 := levelStep24 (by decide) h3 cover63
  exact lastLevel24 h4


end Packing43.Seeds

namespace Packing43
open Finset Normal Seeds

theorem no24ofSix13 (exclude : ∀ E ∈ stage64, ∀ {T}, SeedSix24Big E.toFinset T → False)
    (B : Blocks) (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (S : Finset Ix) (x : Pt) (arr : arrayAt B S x)
    (rows : S.card = 24) (budget : edges2 B S ≤ 26) :
    ∀ y, (cls B S y).card ≤ 5 := by
  intro y
  have t := atMostSix B linear S x y arr
  by_contra bad
  have six : (cls B S y).card = 6 := by omega
  obtain ⟨avoid, col, width, cover⟩ := arr
  obtain ⟨a, lab, enc⟩ := canEncode B linear S x y col avoid width cover (.inl six)
  obtain ⟨D, T, seed⟩ := sixRows24Big enc.norm rows (enc.marks ▸ six)
    (enc.cost.le.trans budget)
  obtain ⟨E, he, U, u⟩ := reduceSix24Big seed
  exact exclude E he u

end Packing43
