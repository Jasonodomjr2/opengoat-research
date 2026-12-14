import WeakLow

/- Jasonodomjr2 with ChatGPT.
   A regular vertex with one low neighbor and no regular neighbor
   in this neighborhood controls the induced cut. -/
namespace Packing43.Low
open Finset

variable (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
    (x : Pt) (hx : x ∈ reg B) (tri : ¬ regTriAt B x)

set_option quotPrecheck false
local notation "N" => neighborhood B x
local notation "A" => (reg B ∩ N)
local notation "L" => (N \ A)

private theorem splitDegree (S : Finset Pt) (sub : S ⊆ N) :
    S.card = (A ∩ S).card + (L ∩ S).card := by
  have d : Disjoint (A ∩ S) (L ∩ S) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp (mem_inter.mp k).1).2 (mem_inter.mp h).1
  have eq : (A ∩ S) ∪ (L ∩ S) = S := by
    refine Subset.antisymm (union_subset inter_subset_right inter_subset_right) ?_
    intro y hy
    by_cases a : y ∈ A
    · exact mem_union_left _ (mem_inter.mpr ⟨a,hy⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨sub hy,a⟩,hy⟩)
  exact (congrArg Finset.card eq.symm).trans (card_union_of_disjoint d)


include size linear degree tri in
private theorem remainingDegree (z : Pt) (zl : z ∈ L) (w : Pt) (wr : w ∈ (N).erase z) :
    ((N).erase z ∩ neighborhood B w).card ≤ (L).card := by
  let R := (N).erase z ∩ neighborhood B w
  have sub : R ⊆ N := inter_subset_left.trans (erase_subset _ _)
  have s : A ∩ R ⊆ A ∩ neighborhood B w :=
    fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_inter.mp (mem_inter.mp h).2).2⟩
  have t : L ∩ R ⊆ (L).erase z := by
    intro u hu
    obtain ⟨ul,ur⟩ := mem_inter.mp hu
    exact mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp ur).1).1,ul⟩
  change R.card ≤ (L).card
  rw [splitDegree B x R sub]
  have zsize := card_erase_add_one zl
  by_cases wa : w ∈ A
  · have da := (card_le_card s).trans (localMatch B size linear degree x tri w wa)
    have dl := card_le_card t
    omega
  · have wl : w ∈ (L).erase z :=
      mem_erase.mpr ⟨(mem_erase.mp wr).1,mem_sdiff.mpr ⟨(mem_erase.mp wr).2,wa⟩⟩
    have no : w ∉ L ∩ R := fun h =>
      missIrr B degree w (mem_filter.mp (mem_inter.mp (mem_inter.mp h).2).2).2
    have ul := card_le_card (subset_erase.mpr ⟨t,no⟩)
    have wsize := card_erase_add_one wl
    have da := (card_le_card s).trans
      (localTwo B size linear degree x tri w (mem_erase.mp wr).2)
    omega


include size linear degree in
private theorem neighborDegree (z : Pt) (zl : z ∈ L)
    (y : Pt) (hy : y ∈ A) (yz : missed B y z)
    (zero : (A ∩ neighborhood B y).card = 0) :
    (N ∩ neighborhood B z).card ≤ (L).card := by
  let S := N ∩ neighborhood B z
  have zn := (mem_sdiff.mp zl).1
  have zy := missSym B y z yz
  have only : A ∩ S ⊆ {y} := by
    intro w hw
    obtain ⟨wa,ws⟩ := mem_inter.mp hw
    apply mem_singleton.mpr
    by_contra ne
    have yw := localLink B size linear degree x z zn y hy w wa (Ne.symm ne) zy
      (mem_filter.mp (mem_inter.mp ws).2).2
    exact (card_ne_zero.mpr ⟨w,mem_inter.mpr ⟨wa,mem_filter.mpr ⟨mem_univ _,yw⟩⟩⟩) zero
  have no : z ∉ S := fun h => missIrr B degree z (mem_filter.mp (mem_inter.mp h).2).2
  have lim : L ∩ S ⊆ (L).erase z :=
    fun _ h => mem_erase.mpr
      ⟨fun eq => no (eq ▸ (mem_inter.mp h).2),(mem_inter.mp h).1⟩
  have sm := card_le_card only
  rw [card_singleton] at sm
  have ls := card_le_card lim
  have := card_erase_add_one zl
  change S.card ≤ (L).card
  rw [splitDegree B x S inter_subset_left]
  omega


include size linear degree hx tri in
theorem unmatchedBound (i : Ix) (four : (N ∩ B i).card = 4)
    (y : Pt) (hy : y ∈ A) (one : (N ∩ neighborhood B y).card = 1)
    (zero : (A ∩ neighborhood B y).card = 0) :
    cut B N N ≤ 4 * (L).card := by
  have six := sizeSix B size linear x hx
  obtain ⟨z,eq⟩ := card_eq_one.mp one
  have zy : z ∈ N ∩ neighborhood B y := eq.symm ▸ mem_singleton_self z
  obtain ⟨zn,zym⟩ := mem_inter.mp zy
  have yz := (mem_filter.mp zym).2
  have zl : z ∈ L := mem_sdiff.mpr ⟨zn,fun za =>
    (card_ne_zero.mpr ⟨z,mem_inter.mpr ⟨za,zym⟩⟩) zero⟩
  have zu := neighborDegree B size linear degree x z zl y hy yz zero
  let J := N \ B i
  let K := (J.erase z).erase y
  let R := (N).erase z
  have two : J.card = 2 := by
    have t := card_sdiff_add_card_inter (N) (B i)
    unfold J
    omega
  have small : K.card ≤ 1 := by
    by_cases zj : z ∈ J
    · have h := card_le_card (erase_subset y (J.erase z))
      rw [card_erase_of_mem zj,two] at h
      exact h
    · have yj : y ∈ J := by
        have yi : y ∉ B i := fun h => zj (mem_sdiff.mpr ⟨zn,
          fun zi => meeting B i h zi yz⟩)
        exact mem_sdiff.mpr ⟨(mem_inter.mp hy).2,yi⟩
      unfold K
      rw [erase_eq_of_notMem zj,card_erase_of_mem yj,two]
  have inside : K ⊆ R := by
    intro u hu
    obtain ⟨ne,uj⟩ := mem_erase.mp (mem_erase.mp hu).2
    exact mem_erase.mpr ⟨ne,(mem_sdiff.mp uj).1⟩
  have representative : ∃ w ∈ R, K ⊆ {w} := by
    rcases K.eq_empty_or_nonempty with none|⟨w,hw⟩
    · obtain ⟨w,hw⟩ := card_pos.mp (show 0 < R.card by
        unfold R
        rw [card_erase_of_mem zn,six]
        decide)
      exact ⟨w,hw,none ▸ empty_subset _⟩
    · exact ⟨w,inside hw,fun u hu => mem_singleton.mpr (card_le_one.mp small u hu w hw)⟩
  obtain ⟨w,wr,kw⟩ := representative
  have main : ∀ u ∈ R.erase w, u ≠ y → u ∈ B i := by
    intro u hu ne
    obtain ⟨uw,ur⟩ := mem_erase.mp hu
    obtain ⟨uz,un⟩ := mem_erase.mp ur
    by_contra bad
    have uk : u ∈ K := mem_erase.mpr ⟨ne,mem_erase.mpr ⟨uz,mem_sdiff.mpr ⟨un,bad⟩⟩⟩
    exact uw (mem_singleton.mp (kw uk))
  have no : ∀ u ∈ R.erase w, ¬ missed B y u := by
    intro u hu h
    obtain ⟨uz,un⟩ := mem_erase.mp (mem_erase.mp hu).2
    have yn : u ∈ N ∩ neighborhood B y :=
      mem_inter.mpr ⟨un,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    rw [eq] at yn
    exact uz (mem_singleton.mp yn)
  have empty : cut B (R.erase w) (R.erase w) = 0 := by
    refine sum_eq_zero fun u hu => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro v hv
    obtain ⟨vr,vm⟩ := mem_inter.mp hv
    have uv := (mem_filter.mp vm).2
    have uy : u ≠ y := fun e => no v vr (e ▸ uv)
    have vy : v ≠ y := fun e => no u hu (e ▸ missSym B u v uv)
    exact meeting B i (main u hu uy) (main v vr vy) uv
  have wu := remainingDegree B size linear degree x tri z zl w wr
  rw [cutErase B degree N z zn,cutErase B degree R w wr,empty]
  change (R ∩ neighborhood B w).card ≤ (L).card at wu
  omega

#print axioms unmatchedBound
end Packing43.Low

