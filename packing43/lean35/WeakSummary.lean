import SparseCases
import BoundKept13
import WeakLo5
import WeakLocal
import WeakFinish5
import FourFifteen
import FiveCommon
import FiveNew
import Four

/- Jasonodomjr2 with ChatGPT.
   Structural reduction using the restricted ordinary row cases only. -/
namespace Packing43
open Finset
variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ x, (pencil B x).card ≤ 6)
  (bound : ∀ x ∈ reg B, (kept B x).card ≤ 24 ∧
     ((kept B x).card = 24 → 5 ≤ h B x))
  (testA : M5A) (testB : M5B) (test4 : FifteenSearch)

include size linear cap testA testB test4 in
theorem sparsePencils (x : Pt) (hx : x ∈ reg B)
    (n : 21 ≤ (kept B x).card) (y : Pt) (hy : y ∈ reg B) (m : missed B x y) :
    (neighborhood B x ∩ neighborhood B y).card ≤ 3 := by
  have := noFiveCommon B size linear cap testA testB x hx n y hy m
  by_contra bad
  exact M4Fifteen B size linear cap test4 x hx y hy m (by omega) (by omega)

include size linear cap bound testA testB test4 in
theorem weakAssembly :
    (∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6) ∧
    (exc B).card ≤ 2 ∧ noQuad B ∧ (∀ x ∈ reg B, h B x ≤ 2 ∨ nearHi B x) := by
  have sp := sparsePencils B size linear cap testA testB test4
  have small := weakDefectBound B size linear cap bound sp
  have deg (y : Pt) : 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6 := by
    have t := single_le_sum (f := fun y => (deficit B y).choose 2)
      (fun _ _ => Nat.zero_le _) (mem_univ y)
    have two : (deficit B y).choose 2 ≤ 2 := t.trans small
    have tab : ∀ n : Fin 7, (6 - n.val).choose 2 ≤ 2 → 4 ≤ n.val := by decide
    exact ⟨tab ⟨_,Nat.lt_succ_of_le (cap y)⟩ two,cap y⟩

  have few : (exc B).card ≤ 2 := by
    have t : (∑ y : Pt, if (pencil B y).card = 4 then 1 else 0) ≤ defect B := by
      refine sum_le_sum ?_
      intro y _
      split
      · rename_i hy; rw [deficit, hy]; decide
      · exact Nat.zero_le _
    rw [← card_filter] at t
    exact t.trans small
  have high : ∀ x ∈ reg B, ∀ y ∈ reg B, missed B x y →
      3 ≤ h B x → 3 ≤ h B y → (neighborhood B x ∩ neighborhood B y).card ≤ 3 := by
    intro x hx y hy m h3 _
    have c := keptCard B size linear cap x hx
    exact sp x hx (by omega) y hy m
  refine ⟨deg,few,?_,weakShape B size linear cap bound sp (weakPositive B size linear cap bound sp)⟩
  apply noQuadOfNoFive B size linear deg few high
  intro C cl five
  apply excludeFiveNew B size linear deg high _ C cl five
  intro x hx y hy m x2 _ four _
  have c := keptCard B size linear cap x hx
  exact M4Fifteen B size linear cap test4 x hx y hy m four (by omega)

include size linear cap bound testA testB test4 in
theorem weakViaLow
    (lo : ∀ (_degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6),
      (exc B).card ≤ 2 → ∀ x ∈ reg B, ¬regTriAt B x →
      h B x ≤ 2 → h B x + delta B x ≤ 5 → nearLo5 B x) : False := by
  obtain ⟨degree,few,quad,alt⟩ := weakAssembly B size linear cap bound testA testB test4
  apply Weak.finish5 B size linear degree quad _ few
  intro x hx
  rcases alt x hx with small | hi
  · have e := keptCard B size linear cap x hx
    obtain ⟨le,lt⟩ := bound x hx
    refine Or.inr (lo degree few x hx ?_ small (by omega))
    rintro ⟨y,hy,z,hz,w,hw,yz,yw,zw⟩
    obtain ⟨yr,yn⟩ := mem_inter.mp hy
    obtain ⟨zr,zn⟩ := mem_inter.mp hz
    obtain ⟨wr,wn⟩ := mem_inter.mp hw
    exact quad x hx y yr z zr w wr (mem_filter.mp yn).2 (mem_filter.mp zn).2
      (mem_filter.mp wn).2 yz yw zw
  · exact Or.inl hi


include size linear cap bound testA testB test4 in
theorem weakFinish : False :=
  weakViaLow B size linear cap bound testA testB test4
    (nearLoOfFive B size linear)

include size linear cap testA testB test4 in
theorem weakFinish13 (test : No13) : False :=
  weakFinish B size linear cap (boundKept13 B size linear cap test) testA testB test4

include size linear cap in
theorem weakSparse (sparse : Sparse.Check) (test : No13) : False :=
  weakFinish13 B size linear cap
    (Sparse.fiveA sparse) (Sparse.fiveB sparse) (Sparse.four sparse) test

end Packing43
#print axioms Packing43.weakSparse
