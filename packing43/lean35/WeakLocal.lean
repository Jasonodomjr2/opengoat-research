import WeakHigh
import WeakHub
import HighClique
import WeakWider
import WeakWeight
import WeakTriangle

/- Jasonodomjr2 with ChatGPT.
   Local structural deductions using only the common-miss restriction
   on pairs of missed regular points. -/
namespace Packing43
open Finset
variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ x, (pencil B x).card ≤ 6)
  (bound : ∀ x ∈ reg B, (kept B x).card ≤ 24 ∧
     ((kept B x).card = 24 → 5 ≤ h B x))
  (spare : ∀ x ∈ reg B, 21 ≤ (kept B x).card → ∀ y ∈ reg B, missed B x y →
     (neighborhood B x ∩ neighborhood B y).card ≤ 3)


include size linear cap bound spare in
theorem weakNoThree (pos : ∀ y, 1 ≤ (pencil B y).card) (x : Pt) (hx : x ∈ reg B) :
    h B x ≠ 3 := by
  intro three
  have c := keptCard B size linear cap x hx
  obtain ⟨small,ti⟩ := bound x hx
  have le : (kept B x).card ≤ 23 := by omega
  have pair := spare x hx (by omega)
  have tiny : ∀ i, j B x i ≤ 2 := by
    intro i
    by_contra bad
    have := deltaPoint B x i
    exact excludeHub B size linear cap pos x hx three (by omega) pair ⟨i,by omega⟩
  exact High.noThree B size linear cap x hx pair tiny three pos (by omega)
    (excludeHighClique B size linear cap spare x hx three)

include size linear cap bound spare in
theorem weakShape (pos : ∀ y, 1 ≤ (pencil B y).card) (x : Pt) (hx : x ∈ reg B) :
    h B x ≤ 2 ∨ nearHi B x := by
  by_cases small : h B x ≤ 2
  · exact Or.inl small
  have := weakNoThree B size linear cap bound spare pos x hx
  have c := keptCard B size linear cap x hx
  obtain ⟨le,ti⟩ := bound x hx
  have short : delta B x ≤ 1 := by omega
  have tiny (i : Ix) : j B x i ≤ 2 := (deltaPoint B x i).trans (by omega)
  exact Or.inr (High.high B size linear cap x hx (spare x hx (by omega)) tiny (by omega) pos short)


include size linear cap bound spare in
theorem weakPositive (z : Pt) : 1 ≤ (pencil B z).card := by
  by_contra bad
  have vz : (pencil B z).card = 0 := by omega
  have fz : deficit B z = 6 := by simp [deficit, vz]
  have count := Large.regLower B size cap
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (reg B).card by omega)
  have zn : z ∈ neighborhood B x := by simp [neighborhood, missed, card_eq_zero.mp vz]
  have large : 6 ≤ h B x :=
    fz.symm.le.trans (single_le_sum (f := deficit B) (fun _ _ => Nat.zero_le _) zn)
  have c := keptCard B size linear cap x hx
  have le := (bound x hx).1
  have tiny (i : Ix) : j B x i ≤ 2 := (deltaPoint B x i).trans (by omega)
  have one := (High.leaf B size linear cap x hx (spare x hx (by omega)) tiny (by omega)).2.1
  have sf : (∑ y ∈ (neighborhood B x).erase z, deficit B y) + 6 = h B x := by
    rw [← fz]
    exact sum_erase_add _ _ zn
  have rg := High.regDef B cap ((neighborhood B x).erase z)
  rw [card_erase_of_mem zn, sizeSix B size linear x hx, inter_comm] at rg
  have sm := (card_le_card (inter_subset_inter (Subset.refl _) (erase_subset z _))).trans one
  simp only [Pt] at rg sf
  omega


include size linear cap bound spare in
theorem weakDefectBound : defect B ≤ 2 := by
  by_contra bad
  have large : 3 ≤ defect B := by omega
  have pos := weakPositive B size linear cap bound spare
  refine manyImpossible' B size linear cap large
    (weakShape B size linear cap bound spare pos) ?_ (General.weightLower B size linear cap large)
  intro x hx
  have := (bound x hx).1
  have c := keptCard B size linear cap x hx
  omega

include size linear cap bound spare in
theorem localQuadBound (x : Pt) (hx : x ∈ reg B) (tri : regTriAt B x) : h B x ≤ 3 := by
  by_contra bad
  have c := keptCard B size linear cap x hx
  obtain ⟨le,ti⟩ := bound x hx
  have short : delta B x ≤ 1 := by omega
  have tiny (i : Ix) : j B x i ≤ 2 := (deltaPoint B x i).trans (by omega)
  exact High.noTri B size linear cap x hx (spare x hx (by omega)) tiny (by omega) tri


end Packing43
