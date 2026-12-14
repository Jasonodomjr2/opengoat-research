import RunMasksProof
import SparsePrune

/- Jasonodomjr2 with ChatGPT. In a completion with repeated zeroes all
   extra rows share one zero column. For that column, each first symbol
   is available at most once. Ordinary permutation classes of size at
   least two cannot use the reserved first symbol at all. -/
namespace Packing43.Run
open Finset Seeds Sparse

namespace ZeroColumn

def zeroAt (P : Finset T) (a : Fin 6) := P.filter fun w => w a = 0

def repeated (P : Finset T) (g : T → Fin 6) :=
  P.filter fun w => 2 ≤ (P.filter fun v => g v = g w).card

structure Slots (U X : Finset T) (g : T → Fin 6) (a : Fin 6) : Prop where
  common : ∀ x ∈ X, x a = 0
  all : ∀ A ⊆ U, Disjoint A X → (zeroAt A a).card + X.card ≤ 5
  active : ∀ A ⊆ U, Disjoint A X →
    (zeroAt (repeated A g) a).card + X.card ≤ 4

variable {U P Q X : Finset T} {g : T → Fin 6}

theorem slots (lab : Labeled U g) (four : FourCase U g)
    (extras : X = U.filter fun w => ¬Function.Injective w) :
    ∃ a : Fin 6, Slots U X g a := by
  obtain ⟨a,v,vn,small,ex,_⟩ := restrict lab four
  have xprop (x : T) (hx : x ∈ X) : x ∈ U ∧ x a = 0 ∧ g x ≠ v := by
    rw [extras] at hx
    obtain ⟨h,n⟩ := mem_filter.mp hx
    exact ⟨h,(ex x h n).2⟩
  let L := univ.erase (0 : Fin 6)
  have count : L.card = 5 := by decide
  have lv : v ∈ L := mem_erase.mpr ⟨vn,mem_univ _⟩
  have bound (A : Finset T) (sub : A ⊆ U) (dis : Disjoint A X)
      (K : Finset (Fin 6))
      (labels : ∀ w ∈ zeroAt A a ∪ X, g w ∈ K) :
      (zeroAt A a).card + X.card ≤ K.card := by
    let D := zeroAt A a ∪ X
    have prop (w : T) (hw : w ∈ D) : w ∈ U ∧ w a = 0 := by
      rcases mem_union.mp hw with h|h
      · exact ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
      exact ⟨(xprop w h).1,(xprop w h).2.1⟩
    have inj : Set.InjOn g ↑D := by
      intro w hw x hx eq
      exact sameAt lab (prop w hw).1 (prop x hx).1 eq a
        ((prop w hw).2.trans (prop x hx).2.symm)
    rw [← card_union_of_disjoint (dis.mono_left (show zeroAt A a ⊆ A from filter_subset _ _)),
      ← card_image_of_injOn inj]
    exact card_le_card (image_subset_iff.mpr labels)
  refine ⟨a,fun x hx => (xprop x hx).2.1,?_,?_⟩
  · intro A sub dis
    rw [← count]
    refine bound A sub dis L fun w hw => mem_erase.mpr ⟨lab.labels w ?_,mem_univ _⟩
    exact (mem_union.mp hw).elim (fun h => sub (mem_filter.mp h).1)
      (fun h => (xprop w h).1)
  · intro A sub dis
    have count' : (L.erase v).card = 4 := by rw [card_erase_of_mem lv,count]
    rw [← count']
    have rsub : repeated A g ⊆ A := filter_subset _ _
    refine bound _ (Subset.trans rsub sub) (dis.mono_left rsub) (L.erase v) ?_
    intro w hw
    have prop : w ∈ U ∧ g w ≠ v := by
      rcases mem_union.mp hw with h|h
      · have hr := (mem_filter.mp h).1
        refine ⟨sub (rsub hr), fun eq => ?_⟩
        obtain ⟨_,large⟩ := mem_filter.mp hr
        rw [eq] at large
        have t := card_le_card (filter_subset_filter (fun u => g u = v) sub)
        exact Nat.not_succ_le_self 1 (large.trans (t.trans small))
      exact ⟨(xprop w h).1,(xprop w h).2.2⟩
    exact mem_erase.mpr ⟨prop.2,mem_erase.mpr ⟨lab.labels w prop.1,mem_univ _⟩⟩


/-- Filter an extra-row pool once per column. Bit positions are the
    original positions, so an intersection is enough at every node. -/
def mask (a : Fin 6) : List T → ℕ
  | [] => 0
  | w :: ws => mask a ws * 2 + if w a = 0 then 1 else 0

private theorem maskBit (a : Fin 6) (pool : List T) (w : T) (i : ℕ)
    (atI : pool[i]? = some w) (zero : w a = 0) :
    (mask a pool).testBit i = true := by
  induction pool generalizing i with
  | nil => simp at atI
  | cons v vs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atI
      subst v
      rw [mask,Nat.testBit_zero,ite_eq_left zero]
      exact decide_eq_true (by omega)
    | succ i =>
      rw [List.getElem?_cons_succ] at atI
      rw [mask,Nat.testBit_succ,
        show (mask a vs * 2 + if v a = 0 then 1 else 0) / 2 = mask a vs by
          split <;> omega]
      exact ih i atI

@[inline] def freeIn (bits : ℕ) (m : Masks) : ℕ :=
  cappedCount 4 ((m.earlier ||| m.current ||| m.later) &&& bits)

variable {pool : List T} {m : Masks} {k : ℕ} {a : Fin 6}

theorem freeIn_ok (ok : MaskOK pool m P X g k)
    (slot : Slots U X g a) (small : X.card ≤ 4) :
    (X.filter fun w => misses P g w = 0).card ≤ freeIn (mask a pool) m := by
  let Y := X.filter fun w => misses P g w = 0
  let n := (m.earlier ||| m.current ||| m.later) &&& mask a pool
  have sub : Y ⊆ selected pool n := by
    intro w hw
    obtain ⟨hx,free⟩ := mem_filter.mp hw
    have h := ok.union w hx free
    simp only [mem_union,selected,mem_filter] at h
    have inPool : w ∈ pool := by
      rw [← List.mem_toFinset]
      exact h.elim (fun z => z.elim And.left And.left) And.left
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr inPool,?_⟩
    simp only [n,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨?_,maskBit a pool w _ (List.getElem?_idxOf inPool) (slot.common w hx)⟩
    exact h.imp (fun z => z.imp And.right And.right) And.right
  have bound : Y.card ≤ 4 := (card_le_card (filter_subset _ _)).trans small
  exact (le_min bound (card_le_card sub)).trans (cappedBound pool _ _)

theorem extraRebate (ok : MaskOK pool m P X g k)
    (slot : Slots U X g a) (small : X.card ≤ 4) :
    X.card ≤ freeIn (mask a pool) m + ∑ w ∈ X, misses P g w := by
  have f := freeIn_ok ok slot small
  have c : X.card ≤ (X.filter fun w => misses P g w = 0).card + ∑ w ∈ X, misses P g w :=
    nonfreeBound (fun w hw z => mem_filter.mpr ⟨hw,z⟩)
  exact c.trans (Nat.add_le_add_right f _)

end ZeroColumn
end Packing43.Run
#print axioms Packing43.Run.ZeroColumn.slots
#print axioms Packing43.Run.ZeroColumn.extraRebate

