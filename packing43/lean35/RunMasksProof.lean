import RunBasics
import RunMasks
import SparseCost

/- Jasonodomjr2 with ChatGPT. Soundness of the bit masks for extra rows.
   A bit records the position of a tail in the pool. The pool may contain
   duplicates, since each admissible tail can use its first position. -/
namespace Packing43.Run
open Finset Seeds Sparse

variable {pool : List T} {m : Masks} {P X Y : Finset T} {g : T → Fin 6} {k : Nat} {v : T}

/- Every populated slot in the cache contains the direct computation
   at that slot's key. Missing slots use the direct computation as well. -/
private theorem filledOK (pool rows : List T) (table : MaskTable) (v : T)
    (before : ∀ p, table[key v]? = some (some p) → p = packMasks v pool) :
    ∀ p, (rows.foldl (fillMasks pool) table)[key v]? = some (some p) →
      p = packMasks v pool := by
  induction rows generalizing table with
  | nil => exact before
  | cons u us ih =>
    rw [List.foldl_cons]
    apply ih
    intro p hp
    rw [fillMasks,Array.getElem?_setIfInBounds] at hp
    split at hp
    · next eq =>
      have uv := key_inj eq
      subst u
      split at hp
      · exact (Option.some.inj (Option.some.inj hp)).symm
      contradiction
    exact before p hp

private theorem readOK (pool rows : List T) (n : Nat) (v : T) :
    readMasks pool (rows.foldl (fillMasks pool) (Array.replicate n none)) v = packMasks v pool := by
  unfold readMasks
  split
  · next p h =>
      exact filledOK pool rows (Array.replicate n none) v
        (by intro t ht; rw [Array.getElem?_replicate] at ht; split at ht <;> simp at ht) p h
  · rfl

theorem storeOK (pool : List T) (v : T) : storeMasks pool v = packMasks v pool := by
  unfold storeMasks cacheMasks
  dsimp only
  exact readOK pool perms 46656 v

/- The low bit is the head of the list. Shifting by one recovers
   the mask computed for the remaining list. -/
private theorem packedBits (v : T) (pool : List T) (w : T) (i : Nat) (atI : pool[i]? = some w) :
    ((packMasks v pool).1.testBit i = true ↔ agr w v = 0) ∧
    ((packMasks v pool).2.testBit i = true ↔ agr w v = 1) := by
  induction pool generalizing i with
  | nil => simp at atI
  | cons u us ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atI
      subst u
      simp only [packMasks,Nat.testBit_zero,decide_eq_true_eq]
      split_ifs <;> omega
    | succ i =>
      rw [List.getElem?_cons_succ] at atI
      have bits (n : Nat) (p : Prop) [Decidable p] :
          (n * 2 + if p then 1 else 0) / 2 = n := by split <;> omega
      simp only [packMasks,Nat.testBit_succ,bits]
      exact ih i atI

def selected (pool : List T) (n : Nat) : Finset T :=
  pool.toFinset.filter fun w => n.testBit (pool.idxOf w)

private theorem mem_selected (pool : List T) (n : Nat) (w : T) :
    w ∈ selected pool n ↔ w ∈ pool ∧ n.testBit (pool.idxOf w) = true := by
  simp [selected]

private theorem selectedAll (pool : List T) :
    selected pool ((1 <<< pool.length) - 1) = pool.toFinset := by
  ext w
  rw [mem_selected,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq,List.idxOf_lt_length_iff,List.mem_toFinset,and_self]

private theorem selectedOr (pool : List T) (m n : Nat) :
    selected pool (m ||| n) = selected pool m ∪ selected pool n := by
  ext w
  simp only [mem_selected,mem_union,Nat.testBit_or,Bool.or_eq_true,and_or_left]


private theorem selectedNone (pool : List T) (n : Nat) (v : T) :
    selected pool (n &&& (storeMasks pool v).1) =
      (selected pool n).filter fun w => overlap w v = 0 := by
  rw [storeOK]
  ext w
  simp only [mem_filter,mem_selected,Nat.testBit_and,Bool.and_eq_true,← agr_eq]
  by_cases hw : w ∈ pool
  · simp only [hw,true_and,(packedBits v pool w _ (List.getElem?_idxOf hw)).1]
  simp [hw]

private theorem selectedOnce (pool : List T) (n : Nat) (v : T) :
    selected pool (n &&& (storeMasks pool v).2) =
      (selected pool n).filter fun w => overlap w v = 1 := by
  rw [storeOK]
  ext w
  simp only [mem_filter,mem_selected,Nat.testBit_and,Bool.and_eq_true,← agr_eq]
  by_cases hw : w ∈ pool
  · simp only [hw,true_and,(packedBits v pool w _ (List.getElem?_idxOf hw)).2]
  simp [hw]

def MaskOK (pool : List T) (m : Masks) (P X : Finset T) (g : T → Fin 6) (k : Nat) : Prop :=
  Covers P X g k (selected pool m.earlier) (selected pool m.current) (selected pool m.later)

theorem initOK (sub : ∀ w ∈ X, w ∈ pool) : MaskOK pool (init pool) ∅ X g 1 := by
  unfold MaskOK init
  simp only [selectedAll]
  constructor <;> exact fun w hw _ _ => List.mem_toFinset.mpr (sub w hw)

theorem advOK (ok : MaskOK pool m P X g k) : MaskOK pool (adv m) P X g (k+1) := by
  unfold MaskOK at *
  simp only [adv,selectedOr]
  exact ok.next

theorem addOK (ok : MaskOK pool m P X g k) (cls : (g v).val = k)
    (dis : Disjoint (insert v P) X) (lab : Labeled (insert v P ∪ X) g) :
    MaskOK pool (add m (storeMasks pool v)) (insert v P) X g k := by
  unfold MaskOK at *
  simp only [add,selectedNone,selectedOnce]
  exact ok.add cls dis lab

theorem widenOK (ok : MaskOK pool m P X g k)
    (sub : ∀ w ∈ Y, misses P g w = 0 → w ∈ X) : MaskOK pool m P Y g k := by
  unfold MaskOK at *
  exact ⟨fun w hw z => ok.earlier w (sub w hw z) z,
    fun w hw z => ok.current w (sub w hw z) z,
    fun w hw z => ok.later w (sub w hw z) z⟩


/- Decrementing a word can unset only its least significant set bit.
   Thus one iteration of cappedCount discards at most one stored tail. -/
private theorem belowDropped (n i : Nat) (present : n.testBit i = true)
    (absent : (n-1).testBit i = false) :
    ∀ j < i, n.testBit j = false := by
  induction i generalizing n with
  | zero => intro j lt; omega
  | succ i ih =>
    rw [Nat.testBit_succ] at present absent
    have ne : n / 2 ≠ (n-1) / 2 := by
      intro e
      rw [e,absent] at present
      contradiction
    have eq : (n-1)/2 = n/2 - 1 := by omega
    rw [eq] at absent
    intro j lt
    cases j with
    | zero =>
      rw [Nat.testBit_zero]
      exact decide_eq_false (by omega)
    | succ j =>
      rw [Nat.testBit_succ]
      exact ih _ present absent j (by omega)

private theorem dropUnique (pool : List T) (n : Nat) :
    (selected pool n \ selected pool (n &&& (n-1))).card ≤ 1 := by
  have dropped (w : T) (h : w ∈ selected pool n \ selected pool (n &&& (n-1))) :
      w ∈ pool ∧ n.testBit (pool.idxOf w) = true ∧ (n-1).testBit (pool.idxOf w) = false := by
    simp only [mem_sdiff,mem_selected,Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨⟨hw,yes⟩,no⟩ := h
    exact ⟨hw,yes,Bool.eq_false_iff.mpr (fun e => no ⟨hw,yes,e⟩)⟩
  apply card_le_one.mpr
  intro w hw v hv
  obtain ⟨wp,wy,wn⟩ := dropped w hw
  obtain ⟨vp,vy,vn⟩ := dropped v hv
  rcases lt_trichotomy (pool.idxOf w) (pool.idxOf v) with lt | eq | gt
  · rw [belowDropped _ _ vy vn _ lt] at wy
    contradiction
  · have h := List.getElem?_idxOf wp
    rw [eq,List.getElem?_idxOf vp] at h
    exact (Option.some.inj h).symm
  · rw [belowDropped _ _ wy wn _ gt] at vy
    contradiction

theorem cappedBound (pool : List T) (fuel n : Nat) :
    min fuel (selected pool n).card ≤ cappedCount fuel n := by
  induction fuel generalizing n with
  | zero => simp
  | succ k ih =>
    rw [cappedCount]
    by_cases hn : n = 0
    · simp [hn,selected]
    rw [ite_eq_right hn]
    have le := ih (n &&& (n-1))
    have unique := dropUnique pool n
    have card := card_sdiff_add_card_inter (selected pool n) (selected pool (n &&& (n-1)))
    have sub := card_le_card
      (inter_subset_right (s₁ := selected pool n) (s₂ := selected pool (n &&& (n-1))))
    omega

theorem freeOK (ok : MaskOK pool m P X g k) (small : X.card ≤ 4) :
    (X.filter fun w => misses P g w = 0).card ≤ free m := by
  unfold MaskOK at ok
  let f := X.filter fun w => misses P g w = 0
  have bound : f.card ≤ 4 := (card_le_card (filter_subset _ _)).trans small
  have sub : f ⊆ selected pool (m.earlier ||| m.current ||| m.later) := by
    rw [selectedOr,selectedOr]
    intro w hw
    exact ok.union w (mem_filter.mp hw).1 (mem_filter.mp hw).2
  exact (le_min bound (card_le_card sub)).trans (cappedBound pool 4 _)

end Packing43.Run
#print axioms Packing43.Run.initOK
#print axioms Packing43.Run.advOK
#print axioms Packing43.Run.addOK
#print axioms Packing43.Run.freeOK
#print axioms Packing43.Run.widenOK

namespace Packing43.Run
open Finset Sparse

variable {pool : List T} {m : Masks} {P X : Finset T} {g : T → Fin 6} {k : Nat}

theorem emptyOK : MaskOK pool m P ∅ g k := by
  unfold MaskOK
  constructor <;> intro w hw <;> exact (notMem_empty _ hw).elim

theorem foldOK {E : List T} (sub : ∀ w ∈ X, w ∈ pool)
    (cls : ∀ v ∈ E, (g v).val = 1) (dis : Disjoint E.toFinset X)
    (lab : Labeled (E.toFinset ∪ X) g) :
    MaskOK pool (E.foldl (fun a v => add a ((cacheMasks pool).lookup v)) (init pool))
      E.toFinset X g 1 := by
  induction E using List.reverseRecOn with
  | nil => simpa using (initOK (g := g) sub)
  | append_singleton E v ih =>
    simp only [List.toFinset_append,show [v].toFinset = {v} by simp,union_singleton] at dis lab ⊢
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    have inc : E.toFinset ∪ X ⊆ insert v E.toFinset ∪ X :=
      union_subset_union (subset_insert _ _) Subset.rfl
    have base : Labeled (E.toFinset ∪ X) g :=
      ⟨fun w hw => lab.labels w (inc hw),
       fun w hw u hu => lab.sparse w (inc hw) u (inc hu)⟩
    have ok := ih (fun w hw => cls w (List.mem_append_left _ hw))
      (dis.mono_left (subset_insert _ _)) base
    exact addOK ok (cls v (by simp)) dis lab

end Packing43.Run
#print axioms Packing43.Run.foldOK
