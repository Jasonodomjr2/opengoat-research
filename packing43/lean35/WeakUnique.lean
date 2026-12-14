import WeakMore
import WeakTriangle

/- Jasonodomjr2 with ChatGPT.
   Two isolated regular neighbors would exhaust the two low mates.
   This leaves too few edges outside the four-point independent set. -/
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

include size linear degree in
theorem mateAlone (y : Pt) (hy : y ∈ isolatedLowMate B x) :
    ∃ z ∈ L, A ∩ neighborhood B z = {y} := by
  obtain ⟨ya,one,zero⟩ := mem_filter.mp hy
  obtain ⟨z,eq⟩ := card_eq_one.mp one
  have zy : z ∈ N ∩ neighborhood B y := eq.symm ▸ mem_singleton_self z
  obtain ⟨zn,zym⟩ := mem_inter.mp zy
  have yz := missSym B y z (mem_filter.mp zym).2
  have zl : z ∈ L := mem_sdiff.mpr ⟨zn,fun za =>
    (card_ne_zero.mpr ⟨z,mem_inter.mpr ⟨za,zym⟩⟩) zero⟩
  refine ⟨z,zl,Subset.antisymm ?_ (singleton_subset_iff.mpr
    (mem_inter.mpr ⟨ya,mem_filter.mpr ⟨mem_univ _,yz⟩⟩))⟩
  intro w hw
  obtain ⟨wa,wm⟩ := mem_inter.mp hw
  apply mem_singleton.mpr
  by_contra ne
  have yw := localLink B size linear degree x z zn y ya w wa (Ne.symm ne) yz
    (mem_filter.mp wm).2
  exact (card_ne_zero.mpr ⟨w,mem_inter.mpr ⟨wa,mem_filter.mpr ⟨mem_univ _,yw⟩⟩⟩) zero

include size linear degree hx tri in
theorem uniqueIsolated (low : h B x ≤ 2) (tight : h B x + delta B x ≤ 5)
    (i : Ix) (ji : j B x i = 3) : (isolatedLowMate B x).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  by_contra yz
  obtain ⟨u,ul,un⟩ := mateAlone B size linear degree x y hy
  obtain ⟨v,vl,vn⟩ := mateAlone B size linear degree x z hz
  have uv : u ≠ v := by
    intro e
    rw [e,vn] at un
    exact yz (singleton_inj.mp un.symm)
  have lc := lowCount B size linear degree x hx
  have both : ({u,v} : Finset Pt) ⊆ L := insert_subset ul (singleton_subset_iff.mpr vl)
  have two : ({u,v} : Finset Pt).card = 2 := by simp [uv]
  have all : L = {u,v} := (eq_of_subset_of_card_le both (by omega)).symm
  have ll : (L).card = 2 := by rw [all,two]
  have lowReg (a : Pt) (al : a ∈ L) : (A ∩ neighborhood B a).card ≤ 1 := by
    rw [all,mem_insert,mem_singleton] at al
    rcases al with rfl|rfl <;> simp [un,vn]
  have regDeg (a : Pt) (aa : a ∈ A) : (N ∩ neighborhood B a).card ≤ 1 := by
    by_cases ay : a = y
    · subst a
      exact (mem_filter.mp hy).2.1.le
    by_cases az : a = z
    · subst a
      exact (mem_filter.mp hz).2.1.le
    have sub : N ∩ neighborhood B a ⊆ A ∩ neighborhood B a := by
      intro w hw
      obtain ⟨wn,wm⟩ := mem_inter.mp hw
      refine mem_inter.mpr ⟨?_,wm⟩
      by_contra bad
      have wl : w ∈ L := mem_sdiff.mpr ⟨wn,bad⟩
      have am : a ∈ A ∩ neighborhood B w := mem_inter.mpr
        ⟨aa,mem_filter.mpr ⟨mem_univ _,missSym B a w (mem_filter.mp wm).2⟩⟩
      rw [all,mem_insert,mem_singleton] at wl
      rcases wl with rfl|rfl
      · exact ay (mem_singleton.mp (un ▸ am))
      · exact az (mem_singleton.mp (vn ▸ am))
    exact (card_le_card sub).trans (localMatch B size linear degree x tri a aa)
  have anyDeg (a : Pt) (an : a ∈ N) : (N ∩ neighborhood B a).card ≤ 2 := by
    by_cases aa : a ∈ A
    · exact (regDeg a aa).trans (by decide)
    have al : a ∈ L := mem_sdiff.mpr ⟨an,aa⟩
    have s : N ∩ neighborhood B a ⊆ (A ∩ neighborhood B a) ∪ (L).erase a := by
      intro w hw
      obtain ⟨wn,wm⟩ := mem_inter.mp hw
      by_cases wa : w ∈ A
      · exact mem_union_left _ (mem_inter.mpr ⟨wa,wm⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨fun e =>
        missIrr B degree a (e ▸ (mem_filter.mp wm).2),mem_sdiff.mpr ⟨wn,wa⟩⟩)
    have t := (card_le_card s).trans (card_union_le _ _)
    have := lowReg a al
    have := card_erase_add_one al
    omega
  let P := N ∩ B i
  let J := N \ P
  have p : P.card = 4 := by unfold P; unfold j at ji; omega
  have pn : P ⊆ N := inter_subset_left
  have jn : J ⊆ N := sdiff_subset
  have jc : J.card = 2 := by
    rw [show J = N \ P from rfl,card_sdiff_of_subset pn,sizeSix B size linear x hx,p]
  have pp : cut B P P = 0 := by
    refine sum_eq_zero fun a ha => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro b hb
    obtain ⟨bp,bm⟩ := mem_inter.mp hb
    exact meeting B i (mem_inter.mp ha).2 (mem_inter.mp bp).2 (mem_filter.mp bm).2
  have sep : Disjoint P J := disjoint_sdiff
  have union : P ∪ J = N := union_sdiff_of_subset pn
  have split := cutSplit B N P J sep union
  rw [pp,swapCut B P J] at split
  have bound := pairEq B size linear degree x hx
  rw [tightPrice B x i ji (by omega)] at bound
  by_cases ja : ∃ a ∈ J, a ∈ A
  · obtain ⟨a,aj,aa⟩ := ja
    have s := cutSum B N P J sep union J
    rw [swapCut B N J,swapCut B P J] at s
    have lim : cut B J N ≤ 3 := by
      have t := cutBound B (J.erase a) N 2 fun b hb => anyDeg b (jn (mem_erase.mp hb).2)
      rw [card_erase_of_mem aj,jc] at t
      unfold cut at t ⊢
      rw [←sum_erase_add J _ aj]
      exact Nat.add_le_add t (regDeg a aa)
    omega
  have jl : J ⊆ L := fun a ha => mem_sdiff.mpr ⟨jn ha,fun aa => ja ⟨a,ha,aa⟩⟩
  have eq := eq_of_subset_of_card_le jl (by omega)
  have pa : P ⊆ A := by
    intro a ha
    by_contra na
    have al : a ∈ L := mem_sdiff.mpr ⟨pn ha,na⟩
    exact disjoint_left.mp sep ha (eq.symm ▸ al)
  have cross := cutBound B J P 1 fun a ha =>
    (card_le_card (inter_subset_inter pa (Subset.refl _))).trans (lowReg a (jl ha))
  have inner := cutSimple B degree J
  rw [jc] at cross inner
  omega

#print axioms uniqueIsolated
end Packing43.Low
