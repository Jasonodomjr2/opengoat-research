import WeakExtra
import WeakUnique
import WeakIsolated

/- Jasonodomjr2 with ChatGPT.
   Identify a block accounting for a low-weight pencil, including a
   pencil with 23 retained rows. -/
namespace Packing43
open Finset Low

theorem nearLoOfFive (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
    (few : (exc B).card ≤ 2)
    (x : Pt) (hx : x ∈ reg B)
    (tri : ¬ regTriAt B x)
    (small : h B x ≤ 2) (tight : h B x + delta B x ≤ 5) : nearLo5 B x := by
  have nz := notAllRegular B size linear degree few x hx tri small
  have cnt := lowCount B size linear degree x hx
  refine ⟨small, by omega, ?_⟩
  by_cases high : ∃ i, 3 ≤ j B x i
  · obtain ⟨i, hi⟩ := high
    have ub := rowCap B size linear degree few x hx small i
    have ji : j B x i = 3 := by unfold j at hi ⊢; omega
    refine ⟨uniqueIsolated B size linear degree x hx tri small tight i ji, i,
      .inl ⟨ji,ub.2 ji⟩, ?_⟩
    intro four pos
    refine ⟨ji,?_⟩
    by_contra fewReg
    have := fourIsolated B size linear degree x hx tri small tight i ji four (by omega)
    omega
  · have tiny : ∀ i, j B x i ≤ 2 := fun i => le_of_not_gt fun hi => high ⟨i,hi⟩
    obtain ⟨one,five,i,hi,r⟩ := tripleOwner B size linear degree x hx tri small tight nz tiny
    exact ⟨one,i,.inr ⟨(mem_filter.mp hi).2,r⟩,fun four => (by omega)⟩
end Packing43
#print axioms Packing43.nearLoOfFive
