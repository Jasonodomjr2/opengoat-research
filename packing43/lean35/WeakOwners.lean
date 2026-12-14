import WeakLow
import WeakFinish
import WeakMore

/- Jasonodomjr2 with ChatGPT.
   Sharpen the owner count to nine and isolate the only possible
   exception to the four-neighbor bound. -/
namespace Packing43.Weak
open Finset
variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
  (few : (exc B).card ≤ 2)
  (eitherKind : ∀ x ∈ reg B, nearHi B x ∨ nearLo5 B x)

instance lowWitnessDec (x : Pt) (i : Ix) : Decidable (lowWitness B x i) := by
  unfold lowWitness
  infer_instance

def owners5 (i : Ix) := (low B).filter fun x => lowWitness B x i
def picked (x : Pt) (i : Ix) := (reg B ∩ neighborhood B x) ∩ B i

theorem pickedSub (x : Pt) (i : Ix) : picked B x i ⊆ reg B ∩ B i :=
  inter_subset_inter inter_subset_left (Subset.refl _)

include size linear in
theorem smallOverlap (x y : Pt) (ne : x ≠ y) (i : Ix) :
    (picked B x i ∩ picked B y i).card ≤ 1 := by
  by_contra bad
  obtain ⟨u,v,hu,hv,uv⟩ := one_lt_card_iff.mp (lt_of_not_ge bad)
  obtain ⟨ux,uy⟩ := mem_inter.mp hu
  obtain ⟨vx,vy⟩ := mem_inter.mp hv
  have m (z : Pt) (v : Pt) (p : v ∈ picked B z i) : missed B z v :=
    (mem_filter.mp (mem_inter.mp (mem_inter.mp p).1).2).2
  have miss := commonMiss B size linear u (mem_inter.mp (pickedSub B x i ux)).1
    v (mem_inter.mp (pickedSub B x i vx)).1 uv x y ne
    (m _ _ ux) (m _ _ vx) (m _ _ uy) (m _ _ vy)
  exact Low.meeting B i (mem_inter.mp ux).2 (mem_inter.mp vx).2 miss


include size linear in
theorem pairBudget (x y : Pt) (ne : x ≠ y) (i : Ix) :
    (picked B x i).card + (picked B y i).card ≤ (reg B ∩ B i).card + 1 := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card (union_subset (pickedSub B x i) (pickedSub B y i)))
    (smallOverlap B size linear x y ne i)

include size linear in
theorem countOwnerPairs (i : Ix) : (owners5 B i).card ≤ (reg B ∩ B i).card.choose 2 := by
  have pair : ∀ x : ↥(owners5 B i), ∃ P : Finset Pt, P ⊆ picked B x.val i ∧ P.card = 2 := by
    intro x
    apply exists_subset_card_eq
    have t := (mem_filter.mp x.property).2
    unfold lowWitness at t
    unfold picked
    omega
  choose p hp using pair
  let pick : ↥(owners5 B i) → ↥((reg B ∩ B i).powersetCard 2) := fun x =>
    ⟨p x, mem_powersetCard.mpr ⟨(hp x).1.trans (pickedSub B _ _), (hp x).2⟩⟩
  rw [← card_powersetCard]
  apply card_le_card_of_injective (f := pick)
  intro x y he
  have e : p x = p y := congrArg Subtype.val he
  apply Subtype.ext
  by_contra ne
  have le := (card_le_card (subset_inter (hp x).1 (e.symm ▸ (hp y).1))).trans
    (smallOverlap B size linear _ _ ne i)
  rw [(hp x).2] at le
  omega


include size linear in
theorem jUpper (x : Pt) (hx : x ∈ low B) (i : Ix) : j B x i ≤ disjointCount B i := by
  by_cases hi : i ∈ off B x
  · have hr := (mem_filter.mp hx).1
    rw [jCount B size linear x hr i hi]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  rw [outsideZero B x i hi]
  omega

include size linear degree few in
theorem ownerPrice (i : Ix) : (owners5 B i).card ≤
    (exc B ∩ B i).card + if (exc B ∩ B i).card = 2 then 1 else 0 := by
  rcases (owners5 B i).eq_empty_or_nonempty with e | ⟨x,hx⟩
  · simp [e]
  have bal := blockBalance B size linear degree i
  have cap := (card_le_card (inter_subset_left (s₁ := exc B) (s₂ := B i))).trans few
  have own (z : Pt) (hz : z ∈ owners5 B i) :
      (3 ≤ disjointCount B i ∧ 2 ≤ (picked B z i).card) ∨
      (2 ≤ disjointCount B i ∧ 3 ≤ (picked B z i).card) := by
    obtain ⟨hl, witness⟩ := mem_filter.mp hz
    have up := jUpper B size linear z hl i
    unfold lowWitness at witness
    unfold picked
    omega
  have px := own x hx
  have sub := card_le_card (pickedSub B x i)
  by_cases heavy : 3 ≤ disjointCount B i
  · have t := countOwnerPairs B size linear i
    have rr : (reg B ∩ B i).card = 2 ∨ (reg B ∩ B i).card = 3 := by omega
    rcases rr with hr|hr <;> rw [hr] at t
    · have : Nat.choose 2 2 = 1 := by decide
      omega
    · have : Nat.choose 3 2 = 3 := by decide
      split <;> omega
  have single : (owners5 B i).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ne
    have sp := pairBudget B size linear a b ne i
    have pa := own a ha
    have pb := own b hb
    omega
  omega


include linear few in
theorem doubleUnique (i k : Ix) (hi : (exc B ∩ B i).card = 2)
    (hk : (exc B ∩ B k).card = 2) : i = k := by
  by_contra ne
  have ei : exc B ∩ B i = exc B := eq_of_subset_of_card_le inter_subset_left (by omega)
  have ek : exc B ∩ B k = exc B := eq_of_subset_of_card_le inter_subset_left (by omega)
  have both : exc B ⊆ B i ∩ B k := subset_inter (inter_eq_left.mp ei) (inter_eq_left.mp ek)
  have le := (card_le_card both).trans (linear i k ne)
  rw [ei] at hi
  omega

include eitherKind in
theorem owner5Detail (x : Pt) (hx : x ∈ low B) :
    ∃ i, lowWitness B x i ∧
      ((reg B ∩ neighborhood B x).card = 4 → 0 < (isolatedLowMate B x).card →
      j B x i = 3 ∧ 3 ≤ (picked B x i).card) := by
  obtain ⟨r,h⟩ := mem_filter.mp hx
  have small := (eitherKind x r).resolve_left (fun a => by have := a.1; omega)
  exact small.2.2.2

include size linear degree few eitherKind in
theorem lowCard5 : (low B).card ≤ 9 := by
  have sub : low B ⊆ univ.biUnion (owners5 B) := by
    intro x hx
    obtain ⟨i,hi,_⟩ := owner5Detail B eitherKind x hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,hi⟩⟩
  have hi := (card_le_card sub).trans card_biUnion_le
  have bound := sum_le_sum (s := univ) fun i _ => ownerPrice B size linear degree few i
  rw [sum_add_distrib, constantDegreeIncidences (exc B) B 4 (fun x hx => (mem_filter.mp hx).2),
    ← card_filter] at bound
  have extra : (univ.filter fun i => (exc B ∩ B i).card = 2).card ≤ 1 :=
    card_le_one.mpr fun i h k t =>
      doubleUnique B linear few i k (mem_filter.mp h).2 (mem_filter.mp t).2
  simp only [Ix] at bound hi
  omega


include size linear degree few eitherKind in
theorem onlyOne :
    ((low B).filter fun x => (reg B ∩ neighborhood B x).card = 4 ∧
      0 < (isolatedLowMate B x).card).card ≤ 1 := by
  have special (x : Pt) (xl : x ∈ low B) (four : (reg B ∩ neighborhood B x).card = 4)
      (any : 0 < (isolatedLowMate B x).card) :
      ∃ i, (exc B ∩ B i).card = 2 ∧ 3 ≤ (picked B x i).card ∧ (reg B ∩ B i).card ≤ 3 := by
    obtain ⟨i,_,hi⟩ := owner5Detail B eitherKind x xl
    obtain ⟨j3,sel⟩ := hi four any
    have bal := blockBalance B size linear degree i
    have g := jUpper B size linear x xl i
    have reg := card_le_card (pickedSub B x i)
    have cap := (card_le_card (inter_subset_left (s₁ := exc B) (s₂ := B i))).trans few
    exact ⟨i,by omega,sel,by omega⟩
  refine card_le_one.mpr ?_
  intro x hx y hy
  by_contra ne
  obtain ⟨xl,f,p⟩ := mem_filter.mp hx
  obtain ⟨yl,g,q⟩ := mem_filter.mp hy
  obtain ⟨i,hi,xi,ri⟩ := special x xl f p
  obtain ⟨k,hk,yk,_⟩ := special y yl g q
  have ik := doubleUnique B linear few i k hi hk
  subst k
  have := pairBudget B size linear x y ne i
  omega

end Packing43.Weak

