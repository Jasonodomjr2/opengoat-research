import MixedLabels
import GridSeed

/- Jasonodomjr2 with ChatGPT. Turn a selected five- or six-point
   class into the seed of the mixed search. The other ordinary rows
   are colored by their three possible remaining core points. -/
namespace Packing43.Mixed
open Finset Seeds

private theorem colors (a : Fin 5) (na : a ≠ 4) :
    ∃ h : Fin 5 → Fin 3, ∀ b c, b ≠ 4 → b ≠ a → c ≠ 4 → c ≠ a → h b = h c → b = c := by
  let A := ((univ.erase (4 : Fin 5)).erase a)
  have size : A.card = 3 := by
    unfold A
    rw [card_erase_of_mem (by simp [na]),card_erase_of_mem (mem_univ _)]
    rfl
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥A = 3 by simpa)
  refine ⟨fun b => if h : b ∈ A then e ⟨b,h⟩ else 0,?_⟩
  intro b c b4 ba c4 ca eq
  simp only [dite_eq_left (show b ∈ A by simp [A,b4,ba]),
    dite_eq_left (show c ∈ A by simp [A,c4,ca])] at eq
  exact congrArg Subtype.val (e.injective eq)

theorem toGridSeed (B : Blocks) (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (x y u v : Pt) (coreCard : (core B x y).card = 4) (G : Grid B x y u v)
    (z : Pt) (hz : z ∈ core B x y) (S : Finset Ix) (sub : S ⊆ rows B x y u v)
    (n : S.card = 18)
    (card : (S ∩ pencil B z).card = 5 ∨ (S ∩ pencil B z).card = 6)
    (cut : pairMiss B (S ∩ pencil B z) S ≤ 3) :
    ∃ D T, (D.card = 5 ∨ D.card = 6) ∧ GridSeed D T := by
  obtain ⟨f,g,H⟩ := encode B size linear x y u v coreCard G
  obtain ⟨tag,_,lab⟩ := H.labels
  obtain ⟨not4,decode⟩ := lab z hz
  let D := S ∩ pencil B z
  let T := S \ D
  have ds : D ⊆ S := inter_subset_left
  have ts : T ⊆ S := sdiff_subset
  have inc := H.inject.mono (show (S : Set Ix) ⊆ rows B x y u v from sub)
  have fd := inc.mono (show (D : Set Ix) ⊆ S from ds)
  have ft := inc.mono (show (T : Set Ix) ⊆ S from ts)
  have dist (i : Ix) (hi : i ∈ D) : g i = tag z :=
    (decode i (sub (ds hi))).mpr (mem_filter.mp (mem_inter.mp hi).2).2
  have rem (i : Ix) (hi : i ∈ T) : g i ≠ tag z := by
    intro eq
    have t := (decode i (sub (ts hi))).mp eq
    exact (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨ts hi,mem_filter.mpr ⟨mem_univ _,t⟩⟩)
  have dis : Disjoint (D.image f) (T.image f) := by
    refine disjoint_left.mpr ?_
    intro w hw ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨j,hj,eq⟩ := mem_image.mp ht
    exact (mem_sdiff.mp hj).2 ((inc (ts hj) (ds hi) eq).symm ▸ hi)
  have whole : D.image f ∪ T.image f = S.image f := by
    rw [←image_union,union_sdiff_of_subset ds]
  have sparse (i : Ix) (hi : i ∈ S) (j : Ix) (hj : j ∈ S) (ne : i ≠ j) :
      (chart (f i) ∩ chart (f j)).card + (if g i = g j then 1 else 0) ≤ 1 :=
    (H.count i (sub hi) j (sub hj) ne).symm.le.trans (linear i j ne)
  refine ⟨D.image f,T.image f,by rw [card_image_of_injOn fd]; exact card,
    ⟨dis,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rwa [←card_union_of_disjoint dis,whole,card_image_of_injOn inc]
  · rw [whole]
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact H.good i (sub hi)
  · intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact fun h => not4 ((dist i hi).symm.trans ((H.rare i (sub (ds hi))).mpr h))
  · intro w hw t ht ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have h := sparse i (ds hi) j (ds hj) (fun e => ne (congrArg f e))
    rw [ite_eq_left ((dist i hi).trans (dist j hj).symm)] at h
    omega
  · rw [whole]
    intro w hw t ht ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact le_trans (Nat.le_add_right _ _) (sparse i hi j hj (fun e => ne (congrArg f e)))
  · rw [sum_image ft]
    rw [pairMissSym] at cut
    have bd : pairMiss B T D ≤ pairMiss B S D := sum_le_sum_of_subset ts
    refine le_trans ?_ (bd.trans cut)
    apply sum_le_sum
    intro i hi
    unfold gridMiss
    rw [filter_image,card_image_of_injOn (fd.mono (show _ from filter_subset _ _))]
    apply card_le_card
    intro j hj
    obtain ⟨hj,zero⟩ := mem_filter.mp hj
    have ne : i ≠ j := by rintro rfl; exact (mem_sdiff.mp hi).2 hj
    have ng : g i ≠ g j := fun e => rem i hi (e.trans (dist j hj))
    refine mem_filter.mpr ⟨hj,?_⟩
    rw [H.count i (sub (ts hi)) j (sub (ds hj)) ne,ite_eq_right ng,zero]
  · obtain ⟨h,inj⟩ := colors (tag z) not4
    let idx : ↥T → TRow := fun i => f i.val
    have injT : Function.Injective idx := fun i j e => Subtype.ext (ft i.property j.property e)
    let paint := Function.extend idx (fun i => h (g i.val)) (fun _ => 0)
    have color (i : Ix) (hi : i ∈ T) : paint (f i) = h (g i) :=
      injT.extend_apply (fun i => h (g i.val)) _ ⟨i,hi⟩
    refine ⟨paint,?_⟩
    intro w hw t ht ow ot ne same
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    rw [color i hi,color j hj] at same
    have ge := inj (g i) (g j) (fun e => ow ((H.rare i (sub (ts hi))).mp e)) (rem i hi)
      (fun e => ot ((H.rare j (sub (ts hj))).mp e)) (rem j hj) same
    have q := sparse i (ts hi) j (ts hj) (fun e => ne (congrArg f e))
    rw [ite_eq_left ge] at q
    omega

end Packing43.Mixed
#print axioms Packing43.Mixed.toGridSeed
