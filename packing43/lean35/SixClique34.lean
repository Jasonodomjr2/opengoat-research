import Matching34

/- Jasonodomjr2 with ChatGPT. A clique of six missed points through every
   regular point, provided the graph of disjoint blocks is a matching. -/
namespace Packing43.Upgrade.ThirtyFour.Matching
open Finset
variable (B : Idx → Finset Pt)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (cap : ∀ x, (pen B x).card ≤ 6)
  (pos : ∀ x, 1 ≤ (pen B x).card)
  (matchg : ∀ i, g B i ≤ 1)
  (excess : (∑ x, z B x) ≤ 1)
  (x : Pt) (hx : x ∈ good B)
  (A L : Finset Pt) (regA : A ⊆ good B ∩ near B x)
  (sep : Disjoint A L) (part : A ∪ L = near B x)
  (fewA : ∀ a ∈ A, (near B x ∩ near B a).card ≤ 3)
  (three : A.card = 3) (threeL : L.card = 3)

include linear size pos regA sep part fewA three threeL in
theorem smallThree : edge B (near B x) (near B x) ≤ 19 := by
  have e := parts B _ A L sep part
  have low := edgeBound B L L _ (degBound B pos L)
  have hi := edgeBound B A (near B x) 3 fewA
  rw [threeL] at low
  rw [three] at hi
  have splitEdge : edge B A (near B x) = edge B A A + edge B A L := by
    unfold edge
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => (splitD B x A L sep part a).symm
  by_contra bad
  have no : ¬ (∀ a ∈ A, ∀ b ∈ A, a ≠ b → b ∈ near B a) := by
    intro all
    have t := cliqueWeight B A all
    rw [three] at t
    omega
  have onedeg : ∀ a ∈ A, (A ∩ near B a).card ≤ 1 := by
    intro a ha
    by_contra h
    apply no
    apply universalForces B size linear pos x A regA a ha
    have s : A ∩ near B a ⊆ A.erase a := by
      intro b hb
      obtain ⟨bA,ba⟩ := mem_inter.mp hb
      exact mem_erase.mpr ⟨fun e => noSelf B pos a (e ▸ ba),bA⟩
    have eq := eq_of_subset_of_card_le s (by rw [card_erase_of_mem ha]; omega)
    intro b hb ab
    have t : b ∈ A ∩ near B a := by rw [eq]; exact mem_erase.mpr ⟨ab.symm,hb⟩
    exact (mem_inter.mp t).2
  have f := edgeBound B A A 1 onedeg
  rw [three] at f

  have fan (y : Pt) (hy : y ∈ L) (a : Pt) (ha : a ∈ A) (ay : a ∈ near B y) :
      (A ∩ near B y).erase a ⊆ A ∩ near B a := by
    intro b hb
    obtain ⟨ba,hb⟩ := mem_erase.mp hb
    obtain ⟨hA,by'⟩ := mem_inter.mp hb
    have yn : y ∈ near B x := part ▸ mem_union_right _ hy
    exact mem_inter.mpr ⟨hA,mem_filter.mpr ⟨mem_univ _,
      forced B size linear pos x a b (regA ha) (regA hA) ba.symm y yn ay by'⟩⟩
  have per : ∀ y ∈ L, (A ∩ near B y).card ≤ 2 := by
    intro y hy
    by_contra h
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (A ∩ near B y).card by omega)
    obtain ⟨aA,ay⟩ := mem_inter.mp ha
    have t := card_le_card (fan y hy a aA ay)
    rw [card_erase_of_mem ha] at t
    have := onedeg a aA
    omega
  have each : ∀ y ∈ L, (A ∩ near B y).card = 2 := by
    apply (sum_eq_sum_iff_of_le per).mp
    change edge B L A = _
    rw [swap,sum_const,nsmul_eq_mul,Nat.cast_id,threeL]
    have t := edgeBound B L A 2 per
    rw [swap,threeL] at t
    omega
  have perA : ∀ a ∈ A, (L ∩ near B a).card ≤ 2 := by
    intro a ha
    by_contra h
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (L ∩ near B a).card by omega)
    obtain ⟨yL,ya⟩ := mem_inter.mp hy
    have ay := symm B _ _ ya
    have t := card_le_card (fan y yL a ha ay)
    rw [card_erase_of_mem (mem_inter.mpr ⟨ha,ay⟩),each y yL] at t
    have := splitD B x A L sep part a
    have := fewA a ha
    omega
  have eachA : ∀ a ∈ A, (L ∩ near B a).card = 2 := by
    apply (sum_eq_sum_iff_of_le perA).mp
    change edge B A L = _
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,three]
    have t := edgeBound B A L 2 perA
    rw [three] at t
    omega
  apply no
  intro a ha b hb ab
  have u : ((L ∩ near B a) ∪ (L ∩ near B b)).card ≤ L.card :=
    card_le_card (union_subset inter_subset_left inter_subset_left)
  have v := card_union_add_card_inter (L ∩ near B a) (L ∩ near B b)
  rw [eachA a ha,eachA b hb] at v
  obtain ⟨y,hy⟩ := card_pos.mp
    (show 0 < ((L ∩ near B a) ∩ (L ∩ near B b)).card by omega)
  obtain ⟨ya,yb⟩ := mem_inter.mp hy
  have yn : y ∈ near B x := part ▸ mem_union_right _ (mem_inter.mp ya).1
  exact mem_filter.mpr ⟨mem_univ _,forced B size linear pos x a b (regA ha) (regA hb)
    ab y yn (symm B _ _ (mem_inter.mp ya).2) (symm B _ _ (mem_inter.mp yb).2)⟩


include size linear cap matchg excess hx in
theorem sixClique : ∃ Q : Finset Pt, x ∈ Q ∧ Q.card = 6 ∧
    (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → b ∈ near B a) ∧ 3 ≤ (good B ∩ Q).card := by
  have q5 := (equalityCase B size linear cap matchg excess).2.2.2.1 x hx
  have pos' : ∀ y, 1 ≤ (pen B y).card := fun y => le_trans (by decide) (loDeg B excess y)
  have m := many B size linear cap x hx
  obtain ⟨A,-,hA,three⟩ := exists_subsuperset_card_eq
    (empty_subset (good B ∩ near B x)) (by simp : (∅ : Finset Pt).card ≤ 3) (by omega)
  have sub : A ⊆ near B x := hA.trans inter_subset_right
  let L := near B x \ A
  have threeL : L.card = 3 := by
    unfold L
    rw [card_sdiff_of_subset sub,cover B size linear x hx,three]
  have pair : ∃ a ∈ A, 4 ≤ (near B x ∩ near B a).card := by
    by_contra h
    have sparse : ∀ a ∈ A, (near B x ∩ near B a).card ≤ 3 := by
      intro a ha
      by_contra b
      exact h ⟨a,ha,by omega⟩
    have t := smallThree B size linear pos' x A L hA disjoint_sdiff_self_right
      (union_sdiff_of_subset sub) sparse three threeL
    have e := moment B size linear pos' matchg x hx
    omega
  obtain ⟨a,ha,p⟩ := pair
  obtain ⟨ag,ax⟩ := mem_inter.mp (hA ha)
  obtain ⟨P,hP,large,-,all,-⟩ := highCommon B size linear pos' matchg x hx a ag ax p
  obtain ⟨U,-,hU,five⟩ := exists_subsuperset_card_eq (empty_subset P)
    (by simp : (∅ : Finset Pt).card ≤ 5) large
  have u := hU.trans hP
  have out : x ∉ U := fun m => noSelf B pos' x (u m)
  refine ⟨insert x U,mem_insert_self _ _,by rw [card_insert_of_notMem out,five],?_,?_⟩
  · intro b hb0 c hc0 bc
    rcases mem_insert.mp hb0 with rfl | hb
    · rcases mem_insert.mp hc0 with rfl | hc
      · exact (bc rfl).elim
      exact u hc
    rcases mem_insert.mp hc0 with rfl | hc
    · exact symm B _ _ (u hb)
    exact all b (hU hb) c (hU hc) bc
  have small := card_le_card (union_subset sub u)
  have eq := card_union_add_card_inter A U
  rw [cover B size linear x hx] at small
  have s : insert x (A ∩ U) ⊆ good B ∩ insert x U := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact mem_inter.mpr ⟨hx,mem_insert_self _ _⟩
    obtain ⟨bA,bU⟩ := mem_inter.mp hb
    exact mem_inter.mpr ⟨(mem_inter.mp (hA bA)).1,mem_insert_of_mem bU⟩
  have n := card_le_card s
  rw [card_insert_of_notMem (fun t => out (mem_inter.mp t).2)] at n
  omega

end Packing43.Upgrade.ThirtyFour.Matching
#print axioms Packing43.Upgrade.ThirtyFour.Matching.sixClique
