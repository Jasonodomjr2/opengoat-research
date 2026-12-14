import MixedDefs

/- Jasonodomjr2 with ChatGPT. The disjoint pairs outside two
   regular pencils have a budget controlled by the four common
   missed points. Count each pair in both directions. -/
namespace Packing43.Mixed
open Finset

variable (B : Blocks) (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ y, (pencil B y).card ≤ 6)
  {x y u v : Pt}
  (hx : x ∈ reg B) (hy : y ∈ reg B) (m : missed B x y)
  (four : (neighborhood B x ∩ neighborhood B y).card = 4)
  (spec : Special B x y u v)

theorem charge (u v : Pt) (ne : u ≠ v) :
    deficit B u + deficit B v ≤ 2 + defect B := by
  have h : ∀ n : Fin 7, n.val ≤ 1 + n.val.choose 2 := by decide
  have hu : deficit B u ≤ 1 + (deficit B u).choose 2 :=
    h ⟨deficit B u,by unfold deficit; omega⟩
  have hv : deficit B v ≤ 1 + (deficit B v).choose 2 :=
    h ⟨deficit B v,by unfold deficit; omega⟩
  have sub : (∑ a ∈ ({u,v} : Finset Pt), (deficit B a).choose 2) ≤ defect B :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_pair ne] at sub
  omega

include hx hy spec in
theorem coreH :
    h B x = deficit B u + (∑ z ∈ core B x y, deficit B z) ∧
    h B y = deficit B v + (∑ z ∈ core B x y, deficit B z) := by
  have rx := (mem_filter.mp hx).2
  have ry := (mem_filter.mp hy).2
  have nx : x ∉ core B x y := by
    intro hm
    have h := (mem_filter.mp (mem_inter.mp hm).1).2
    simp [missed,rx] at h
  have ny : y ∉ core B x y := by
    intro hm
    have h := (mem_filter.mp (mem_inter.mp hm).2).2
    simp [missed,ry] at h
  have un : u ∉ insert y (core B x y) := by simp [spec.un,spec.uy]
  have vn : v ∉ insert x (core B x y) := by simp [spec.vn,spec.vx]
  have dx : deficit B x = 0 := by simp [deficit,rx]
  have dy : deficit B y = 0 := by simp [deficit,ry]
  unfold h
  rw [spec.left,spec.right,sum_insert un,sum_insert vn,sum_insert nx,sum_insert ny,dx,dy]
  simp

include size linear cap hx hy m four spec in
theorem rowCost :
    edges2 B (rows B x y u v) ≤ 2*(3+2*(∑ z ∈ core B x y, deficit B z)) := by
  have bound := exteriorCost B size linear cap x hx y hy m
  have c := charge B u v spec.ne
  obtain ⟨hxv,hyv⟩ := coreH B hx hy spec
  rw [four,hxv,hyv] at bound
  have mono : edges2 B (rows B x y u v) ≤ edges2 B (off B x \ pencil B y) :=
    edges2Mono B (filter_subset _ _)
  omega

end Packing43.Mixed
#print axioms Packing43.Mixed.rowCost
