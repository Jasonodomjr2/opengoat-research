import Bridge
import Degree

namespace Packing43
open Finset
variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ y, (pencil B y).card ≤ 6)

include size linear in
theorem crossLower (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B) :
    12 ≤ (∑ i ∈ pencil B y, (neighborhood B x ∩ B i).card) +
      (cls B (kept B x) y).card + 2 * (pencil B x ∩ pencil B y).card := by
  have px : (pencil B y).card = 6 := (mem_filter.mp hy).2
  have hsum :
      ∑ _i ∈ pencil B y, (2 : ℕ) ≤
        ∑ i ∈ pencil B y, ((neighborhood B x ∩ B i).card +
          (if i ∈ kept B x then 1 else 0) + 2 * (if i ∈ pencil B x then 1 else 0)) := by
    refine sum_le_sum ?_
    intro i _
    by_cases hi : i ∈ pencil B x
    · rw [ite_eq_left hi]; omega
    rw [ite_eq_right hi]
    have ho : i ∈ off B x := mem_sdiff.mpr ⟨mem_univ _, hi⟩
    have hl := offPencil B size linear x hx i (fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩))
    by_cases hj : j B x i = 0
    · rw [ite_eq_left (show i ∈ kept B x from mem_filter.mpr ⟨ho, hj⟩)]
      omega
    unfold j at hj
    omega
  have hcls : (pencil B y).filter (fun i => i ∈ kept B x) = cls B (kept B x) y := by
    ext i
    simp [pencil, cls, and_comm]
  have hboth : (pencil B y).filter (fun i => i ∈ pencil B x) = pencil B x ∩ pencil B y := by
    ext i
    simp [and_comm]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← card_filter, ← card_filter,
    hcls, hboth, sum_const, px] at hsum
  exact hsum

include size linear cap in
theorem activePair (test : lemmaB) (x : Pt) (hx : x ∈ reg B) (nx : 21 ≤ (kept B x).card)
    (y : Pt) (hy : y ∈ reg B) (xy : x ≠ y) (ny : 21 ≤ (kept B y).card) :
    (neighborhood B x ∩ neighborhood B y).card ≤ 3 ∧
    (0 < (neighborhood B x ∩ neighborhood B y).card → missed B x y) := by
  have total := disjointDefectIdentity B size linear cap
  have bd := keptEdges B size linear cap total x hx
  have forbid := forbidKey B size linear cap test x hx _ (Subset.refl _) bd nx y
  have small := activeClass B size linear _ nx y hy ny forbid
  have lower := crossLower B size linear x hx y hy
  have count := pencilCount B linear y hy (neighborhood B x)
  rw [filterMiss, sizeSix B size linear x hx] at count
  have overlap := dualLinear B linear x y xy
  by_cases hxy : missed B x y
  · refine ⟨?_, fun _ => hxy⟩
    unfold missed at hxy
    split at count <;> omega
  · rw [ite_eq_right (show y ∉ neighborhood B x from fun hm => hxy (mem_filter.mp hm).2)] at count
    omega

include size linear cap in
theorem highPair (test : lemmaB) (x : Pt) (hx : x ∈ reg B) (hx' : 3 ≤ h B x)
    (y : Pt) (hy : y ∈ reg B) (xy : x ≠ y) (hy' : 3 ≤ h B y) :
    (neighborhood B x ∩ neighborhood B y).card ≤ 3 ∧
    (0 < (neighborhood B x ∩ neighborhood B y).card → missed B x y) := by
  have a := keptCard B size linear cap x hx
  have b := keptCard B size linear cap y hy
  exact activePair B size linear cap test x hx (by omega) y hy xy (by omega)

include size linear cap in
theorem highCommon (test : lemmaB) (x : Pt) (hx : x ∈ reg B)
    (y : Pt) (hy : y ∈ reg B) (m : missed B x y) (ax : 3 ≤ h B x) (ay : 3 ≤ h B y) :
    (neighborhood B x ∩ neighborhood B y).card ≤ 3 := by
  have xy : x ≠ y := by
    rintro rfl
    have p : (pencil B x).card = 6 := (mem_filter.mp hx).2
    simp [missed, p] at m
  exact (highPair B size linear cap test x hx ax y hy xy ay).1

end Packing43
