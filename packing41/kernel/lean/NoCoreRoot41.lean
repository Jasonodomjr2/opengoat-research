import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.Tuple.Sort
import NoCoreChart41
/-
  NoCoreRoot41: a configuration whose class 0 is a classified third class with the largest number of
  core rows cannot exist: the other four classes are sorted (by size, then by largest row) and the
  chart theorem `sorted_false` applies.  (Jasonodomjr2 / Claude.)
-/
namespace C41
open Finset

theorem length_le_sum_of_one_le (f : Nat → Nat) : ∀ l : List Nat, (∀ T ∈ l, 1 ≤ f T) →
    l.length ≤ (l.map f).sum
  | [], _ => Nat.le_refl _
  | T :: l, h => by
    have h1 := h T List.mem_cons_self
    have h2 := length_le_sum_of_one_le f l fun T' hT' => h T' (List.mem_cons_of_mem _ hT')
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- At least 13 core rows. -/
theorem CfgOK.core_sum {c : Cfg} (hc : CfgOK c) :
    13 ≤ (c.R 0).card + (c.R 1).card + (c.R 2).card + (c.R 3).card + (c.R 4).card := by
  have hb := hc.budget
  have hs := hc.cap_sum
  rw [Fin.sum_univ_five] at hb hs
  have l0 := length_le_sum_of_one_le (c.miss 0) (c.D 0) (hc.miss1 0)
  have l1 := length_le_sum_of_one_le (c.miss 1) (c.D 1) (hc.miss1 1)
  have l2 := length_le_sum_of_one_le (c.miss 2) (c.D 2) (hc.miss1 2)
  have l3 := length_le_sum_of_one_le (c.miss 3) (c.D 3) (hc.miss1 3)
  have l4 := length_le_sum_of_one_le (c.miss 4) (c.D 4) (hc.miss1 4)
  have q0 := hc.cap_eq 0
  have q1 := hc.cap_eq 1
  have q2 := hc.cap_eq 2
  have q3 := hc.cap_eq 3
  have q4 := hc.cap_eq 4
  omega

theorem CfgOK.card_le_four {c : Cfg} (hc : CfgOK c) (k : Fin 5) : (c.R k).card ≤ 4 := by
  have := hc.cap_eq k
  rcases hc.cap34 k with h | h <;> omega

/-- Not four classes with four core rows. -/
theorem CfgOK.not_four {c : Cfg} (hc : CfgOK c) :
    ¬ ((c.R 0).card = 4 ∧ (c.R 1).card = 4 ∧ (c.R 2).card = 4 ∧ (c.R 3).card = 4) := by
  rintro ⟨h0, h1, h2, h3⟩
  have hs := hc.cap_sum
  rw [Fin.sum_univ_five] at hs
  have q0 := hc.cap_eq 0
  have q1 := hc.cap_eq 1
  have q2 := hc.cap_eq 2
  have q3 := hc.cap_eq 3
  have a0 := hc.cap34 0
  have a1 := hc.cap34 1
  have a2 := hc.cap34 2
  have a3 := hc.cap34 3
  have a4 := hc.cap34 4
  omega

theorem CfgOK.sup_le {c : Cfg} (hc : CfgOK c) (k : Fin 5) : (c.R k).sup (· + 1) ≤ 1944 :=
  Finset.sup_le fun r hr => hc.lt k r hr

/-- Sorting key: class 0 first, then decreasing size, then decreasing largest row. -/
def sortKey (c : Cfg) (k : Fin 5) : Nat :=
  if k = 0 then 0 else 1 + (4 - (c.R k).card) * 4000 + (2000 - (c.R k).sup (· + 1))

theorem noCore_root (plan : Plan) (n0 : Nat)
    (hplanok : ∀ n1 n2 n3 n4 : Nat, n4 ≤ n3 → n3 ≤ n2 → n2 ≤ n1 → n1 ≤ n0 →
      13 ≤ n0 + n1 + n2 + n3 + n4 → ¬ (n0 = 4 ∧ n1 = 4 ∧ n2 = 4 ∧ n3 = 4) →
      planOK plan 0 ([n1, n2, n3, n4].filter (fun s => s != 0)) = true)
    (rows : List Nat) (L : List (List (List Nat)))
    (hcl : classify L plan rows = true) (hdl : DelAll L)
    (c : Cfg) (hc : CfgOK c) (hroot : c.R 0 = rows.toFinset) (hnd : rows.Nodup)
    (hlen : rows.length = n0) (hmax : ∀ k, (c.R k).card ≤ n0) : False := by
  have hσ := Tuple.monotone_sort (sortKey c)
  have key0 : sortKey c 0 = 0 := by simp [sortKey]
  have keypos : ∀ k : Fin 5, k ≠ 0 → 1 ≤ sortKey c k := by
    intro k hk
    simp only [sortKey, hk, ite_false]
    omega
  -- class 0 stays in place
  have h0 : Tuple.sort (sortKey c) 0 = 0 := by
    by_contra hne
    have h1 := keypos _ hne
    have h2 := hσ (Fin.zero_le ((Tuple.sort (sortKey c)).symm 0))
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h2
    omega
  have hne0 : ∀ i : Fin 5, 0 < i → Tuple.sort (sortKey c) i ≠ 0 := by
    intro i hi he
    have := (Tuple.sort (sortKey c)).injective (he.trans h0.symm)
    exact absurd this (ne_of_gt hi)
  have hc' := hc.reindex (Tuple.sort (sortKey c))
  have hsort : ∀ i j : Fin 5, 0 < i → i < j →
      ((c.reindex (Tuple.sort (sortKey c))).R j).card ≤ ((c.reindex (Tuple.sort (sortKey c))).R i).card ∧
      (((c.reindex (Tuple.sort (sortKey c))).R j).card = ((c.reindex (Tuple.sort (sortKey c))).R i).card →
        ((c.reindex (Tuple.sort (sortKey c))).R j).sup (· + 1) ≤
          ((c.reindex (Tuple.sort (sortKey c))).R i).sup (· + 1)) := by
    intro i j hi hij
    have hk := hσ (le_of_lt hij)
    simp only [Function.comp_apply, sortKey, hne0 i hi, hne0 j (lt_trans hi hij), ite_false] at hk
    have a1 := hc.card_le_four (Tuple.sort (sortKey c) i)
    have a2 := hc.card_le_four (Tuple.sort (sortKey c) j)
    have b1 := hc.sup_le (Tuple.sort (sortKey c) i)
    have b2 := hc.sup_le (Tuple.sort (sortKey c) j)
    show (c.R (Tuple.sort (sortKey c) j)).card ≤ (c.R (Tuple.sort (sortKey c) i)).card ∧
      ((c.R (Tuple.sort (sortKey c) j)).card = (c.R (Tuple.sort (sortKey c) i)).card →
        (c.R (Tuple.sort (sortKey c) j)).sup (· + 1) ≤ (c.R (Tuple.sort (sortKey c) i)).sup (· + 1))
    constructor
    · omega
    · intro he
      omega
  have hroot' : (c.reindex (Tuple.sort (sortKey c))).R 0 = rows.toFinset := by
    show c.R (Tuple.sort (sortKey c) 0) = _
    rw [h0, hroot]
  have hcard0 : ((c.reindex (Tuple.sort (sortKey c))).R 0).card = n0 := by
    rw [hroot', List.toFinset_card_of_nodup hnd, hlen]
  have hsum := hc'.core_sum
  have hnf := hc'.not_four
  rw [hcard0] at hsum hnf
  have s12 := (hsort 1 2 (by decide) (by decide)).1
  have s23 := (hsort 2 3 (by decide) (by decide)).1
  have s34 := (hsort 3 4 (by decide) (by decide)).1
  have hplan := hplanok _ _ _ _ s34 s23 s12 (hmax _) hsum hnf
  exact sorted_false plan rows L hcl hdl _ hc' hroot' hnd hplan hsort

end C41
