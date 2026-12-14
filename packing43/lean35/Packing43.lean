import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

/- Jasonodomjr2, with ChatGPT. Fixed-cell separation 13, width 48.
   The theorem isolates the extremal problem. It makes no assumption
   about which of 32 or 33 is attainable. -/
namespace Packing43
open Finset

def HasBlocks (m : ℕ) : Prop :=
  ∃ B : Fin m → Finset (Fin 43), (∀ i, (B i).card = 7) ∧
    ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1

def Bound (q : ℕ) : Prop :=
  ∀ (n N k : ℕ) (F : Finset (Fin n)) (R : Fin k → Fin n → Fin 65536)
    (A : Fin n → Fin 65536),
    (∀ i j, i ≠ j → 13 ≤ (F.filter fun t => R i t ≠ R j t).card) →
    N ≤ (univ.filter fun j => (F.filter fun t => A t ≠ R j t).card ≤ 31).card +
      (univ.filter fun j => (F.filter fun t => A t ≠ R j t).card ≤ 7).card +
      (univ.filter fun j => (F.filter fun t => A t ≠ R j t).card = 0).card →
    F.card = 43 → N ≤ k + q

private theorem reindex {n m : ℕ} (F : Finset (Fin n)) (hF : F.card = 43)
    (P : Fin m → Finset (Fin n)) (sub : ∀ i, P i ⊆ F) (size : ∀ i, (P i).card = 7)
    (hu : ∀ i j, i ≠ j → 13 ≤ (P i ∪ P j).card) : HasBlocks m := by
  let e := (equivFinOfCardEq hF).symm
  let pull := fun S : Finset (Fin n) => univ.filter (fun x : Fin 43 => (e x).val ∈ S)
  have count : ∀ S : Finset (Fin n), S ⊆ F → (pull S).card = S.card := by
    intro S hS
    apply card_bij (fun x _ => (e x).val)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ h => e.injective (Subtype.ext h)
    · intro y hy
      refine ⟨e.symm ⟨y,hS hy⟩, ?_, ?_⟩
      · simp [pull,hy]
      · simp
  refine ⟨fun i => pull (P i), fun i => (count _ (sub i)).trans (size i), ?_⟩
  intro i j hij
  have heq : pull (P i) ∩ pull (P j) = pull (P i ∩ P j) := by
    ext x
    simp [pull]
  rw [heq, count _ (fun _ h => sub i (mem_inter.mp h).1)]
  have h := card_union_add_card_inter (P i) (P j)
  rw [size i, size j] at h
  have := hu i j hij
  omega

theorem upper {q : ℕ} (hq : 2 ≤ q) (no : ¬ HasBlocks (q+1)) : Bound q := by
  intro n N k F R A sep cap hF
  let S (i : Fin k) := F.filter fun t => A t ≠ R i t
  let C := univ.filter fun i => (S i).card ≤ 7
  let Z := univ.filter fun i => (S i).card = 0
  have apart : ∀ i j, i ≠ j → 13 ≤ (S i ∪ S j).card := by
    intro i j hij
    refine (sep i j hij).trans (card_le_card ?_)
    intro t ht
    obtain ⟨tF, hne⟩ := mem_filter.mp ht
    by_cases h : A t = R i t
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨tF,fun he => hne (h.symm.trans he)⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨tF,h⟩))
  have main : C.card + Z.card ≤ q := by
    by_cases hz : Z.Nonempty
    · obtain ⟨z,hz⟩ := hz
      have ez : (S z).card = 0 := (mem_filter.mp hz).2
      have only : ∀ i ∈ C, i = z := by
        intro i hi
        have hi' : (S i).card ≤ 7 := (mem_filter.mp hi).2
        by_contra h
        have a := apart i z h
        have b := card_union_add_card_inter (S i) (S z)
        omega
      have c1 : C.card ≤ 1 := card_le_one.mpr (fun a ha b hb => (only a ha).trans (only b hb).symm)
      have zc : Z ⊆ C := by
        intro i hi
        have hi' : (S i).card = 0 := (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨mem_univ _, by simp [hi']⟩
      have := card_le_card zc
      omega
    · have z0 : Z.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hz)
      by_contra bad
      have big : q+1 ≤ C.card := by omega
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
        (α := Fin (q+1)) (β := ↥C) (by simpa using big)
      let idx (i : Fin (q+1)) := (f i).val
      have pad : ∀ i, ∃ T, S (idx i) ⊆ T ∧ T ⊆ F ∧ T.card = 7 := by
        intro i
        exact exists_subsuperset_card_eq (filter_subset _ _) (mem_filter.mp (f i).property).2 (by omega)
      let P i := (pad i).choose
      have spec := fun i => (pad i).choose_spec
      apply no
      refine reindex F hF P (fun i => (spec i).2.1) (fun i => (spec i).2.2) ?_
      intro i j hij
      have ne : idx i ≠ idx j := fun h => hij (f.injective (Subtype.ext h))
      exact (apart _ _ ne).trans (card_le_card (union_subset_union (spec i).1 (spec j).1))
  have c31 : (univ.filter fun i => (S i).card ≤ 31).card ≤ k :=
    (card_filter_le _ _).trans_eq (card_fin k)
  change N ≤ (univ.filter fun i => (S i).card ≤ 31).card + C.card + Z.card at cap
  omega

theorem lower {m : ℕ} (hm : m < 65536) (has : HasBlocks m) :
    ∀ q, Bound q → m ≤ q := by
  obtain ⟨B, size, cap⟩ := has
  intro q bound
  let tag (i : Fin m) : Fin 65536 := ⟨i.val+1, by omega⟩
  have nz (i : Fin m) : tag i ≠ 0 := by
    intro he
    have : i.val+1 = 0 := congrArg Fin.val he
    omega
  have inj : Function.Injective tag := by
    intro i j h
    have : i.val+1 = j.val+1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  let R := fun (i : Fin m) (x : Fin 43) => if x ∈ B i then tag i else 0
  let A := fun (_ : Fin 43) => (0 : Fin 65536)
  have supp (i : Fin m) : (univ.filter fun t => A t ≠ R i t) = B i := by
    ext t
    by_cases ht : t ∈ B i <;> simp [A,R,ht,Ne.symm (nz i)]
  have sep : ∀ i j, i ≠ j → 13 ≤ (univ.filter fun t => R i t ≠ R j t).card := by
    intro i j hij
    have eq : (univ.filter fun t => R i t ≠ R j t) = B i ∪ B j := by
      ext t
      have neq : tag i ≠ tag j := fun h => hij (inj h)
      by_cases u : t ∈ B i <;> by_cases v : t ∈ B j <;>
        simp [R,u,v,nz i,Ne.symm (nz j),neq]
    rw [eq]
    have h := card_union_add_card_inter (B i) (B j)
    rw [size i, size j] at h
    have := cap i j hij
    omega
  have result := bound 43 (m+m) m univ R A sep (by simp [supp, size]) (card_fin _)
  omega

theorem exact_threshold (q : ℕ) (small : 2 ≤ q) (large : q+1 < 65536) :
    Bound q ↔ ¬ HasBlocks (q+1) := by
  exact ⟨fun bound has => Nat.not_succ_le_self q (lower large has q bound),upper small⟩

theorem threshold32 : Bound 32 ↔ ¬ HasBlocks 33 := exact_threshold 32 (by decide) (by decide)
theorem threshold33 : Bound 33 ↔ ¬ HasBlocks 34 := exact_threshold 33 (by decide) (by decide)
end Packing43

theorem packing43_threshold :
  ∀ q : ℕ, 2 ≤ q → q ≤ 43 →
  ((∀ (n N k : ℕ) (F : Finset (Fin n)) (R : Fin k → Fin n → Fin 65536)
    (A : Fin n → Fin 65536),
    (∀ i j, i ≠ j → 13 ≤ (F.filter fun t => R i t ≠ R j t).card) →
    N ≤ (Finset.univ.filter fun j => (F.filter fun t => A t ≠ R j t).card ≤ 31).card +
      (Finset.univ.filter fun j => (F.filter fun t => A t ≠ R j t).card ≤ 7).card +
      (Finset.univ.filter fun j => (F.filter fun t => A t ≠ R j t).card = 0).card →
    F.card = 43 → N ≤ k + q) ↔
  ¬ ∃ B : Fin (q+1) → Finset (Fin 43), (∀ i, (B i).card = 7) ∧
    (∀ i j, i ≠ j → ((B i).filter fun t => t ∈ B j).card ≤ 1)) := by
  intro q hq hq'
  have h (S T : Finset (Fin 43)) : (S.filter fun t => t ∈ T) = S ∩ T := by
    ext x
    simp
  simp only [h]
  exact Packing43.exact_threshold q hq (by omega)
#print axioms packing43_threshold

namespace Packing43

-- Stinson's two-point deletion, with labels from verification/packing32.csv.
def witness : Fin 32 → Finset (Fin 43) := fun i => match i.val with
  | 0 => {3,8,14,20,26,32,38}
  | 1 => {4,9,15,21,27,33,39}
  | 2 => {1,8,11,21,23,31,35}
  | 3 => {2,9,12,19,24,32,36}
  | 4 => {5,8,17,19,29,33,41}
  | 5 => {6,9,18,20,30,31,42}
  | 6 => {1,3,6,19,22,27,28}
  | 7 => {2,4,7,20,23,25,29}
  | 8 => {3,10,18,21,25,36,41}
  | 9 => {4,11,16,19,26,34,42}
  | 10 => {1,13,16,20,24,39,41}
  | 11 => {2,14,17,21,22,37,42}
  | 12 => {0,15,18,19,23,38,40}
  | 13 => {5,11,15,20,28,36,37}
  | 14 => {6,12,13,21,29,34,38}
  | 15 => {7,10,14,19,30,35,39}
  | 16 => {0,3,7,9,11,13,17}
  | 17 => {4,8,13,22,30,36,40}
  | 18 => {0,8,12,25,28,39,42}
  | 19 => {1,9,10,26,29,37,40}
  | 20 => {5,9,16,22,25,35,38}
  | 21 => {7,8,18,24,27,34,37}
  | 22 => {2,3,5,31,34,39,40}
  | 23 => {0,4,6,32,35,37,41}
  | 24 => {3,12,16,23,30,33,37}
  | 25 => {4,10,17,24,28,31,38}
  | 26 => {2,13,18,26,28,33,35}
  | 27 => {0,14,16,27,29,31,36}
  | 28 => {1,15,17,25,30,32,34}
  | 29 => {5,10,13,23,27,32,42}
  | 30 => {6,11,14,24,25,33,40}
  | 31 => {7,12,15,22,26,31,41}
  | _ => ∅

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem exists32 : HasBlocks 32 := by
  refine ⟨witness, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem bound31_false : ¬ Bound 31 := fun h => by
  have := lower (by decide : 32 < 65536) exists32 31 h
  omega
end Packing43
#print axioms Packing43.bound31_false
