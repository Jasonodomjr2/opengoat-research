import T5Kernel
import TableFinal41
/-
  T5Chart41: the five-pencil computation for the 438 representatives, stated with the point masks of
  the catalogue rows only (the generated relation tables no longer occur in the statement).
  (Jasonodomjr2 / Claude.)

  `ptsOf r` is the 34-bit point mask of catalogue row `r`; `a &&& b = 0` says the rows are disjoint,
  `Single (a &&& b)` that they share exactly one point.
-/
namespace C41
open Finset

theorem FULL_eq : FULL = 2 ^ 1944 - 1 := by decide +kernel

theorem bits_FULL (i : Nat) : bits FULL i ↔ i < 1944 := by
  unfold bits
  rw [FULL_eq, Nat.testBit_two_pow_sub_one]
  simp

theorem reps_lt : ∀ rows ∈ reps438, ∀ q ∈ rows, q < 1944 := by decide +kernel

theorem t5_chart (rows : List Nat) (hrows : rows ∈ reps438) (S4 S5 : Finset Nat) (x : Nat)
    (hS4 : ∀ r ∈ S4, r < 1944) (hS5 : ∀ r ∈ S5, r < 1944) (hx : x < 1944)
    (h4 : S4.card = 4) (h5 : S5.card = 4)
    (d4 : ∀ r ∈ S4, ∀ r' ∈ S4, r ≠ r' → ptsOf r &&& ptsOf r' = 0)
    (d5 : ∀ r ∈ S5, ∀ r' ∈ S5, r ≠ r' → ptsOf r &&& ptsOf r' = 0)
    (m34 : ∀ r ∈ S4, ∀ q ∈ rows, Single (ptsOf r &&& ptsOf q))
    (m35 : ∀ r ∈ S5, ∀ q ∈ rows, Single (ptsOf r &&& ptsOf q))
    (m45 : ∀ r ∈ S5, ∀ r' ∈ S4, Single (ptsOf r &&& ptsOf r'))
    (mx3 : ∀ q ∈ rows, Single (ptsOf x &&& ptsOf q))
    (mx4 : ∀ r ∈ S4, Single (ptsOf x &&& ptsOf r))
    (mx5 : ∀ r ∈ S5, Single (ptsOf x &&& ptsOf r)) : False := by
  have hq : ∀ q ∈ rows, q < 1944 := reps_lt rows hrows
  have base : ∀ r, r < 1944 → (∀ q ∈ rows, Single (ptsOf r &&& ptsOf q)) →
      bits (baseOf rows FULL) r := by
    intro r hr h
    rw [bits_baseOf]
    exact ⟨(bits_FULL r).mpr hr, fun q hq' => (table_spec r q hr (hq q hq')).2.mpr (h q hq')⟩
  refine t5_readable rows hrows S4 S5 x h4 h5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun r hr => base r (hS4 r hr) (m34 r hr)
  · intro r hr r' hr' hne
    exact (table_spec r' r (hS4 r' hr') (hS4 r hr)).1.mpr (d4 r' hr' r hr (fun e => hne e.symm))
  · exact fun r hr => base r (hS5 r hr) (m35 r hr)
  · intro r hr r' hr'
    exact (table_spec r r' (hS5 r hr) (hS4 r' hr')).2.mpr (m45 r hr r' hr')
  · intro r hr r' hr' hne
    exact (table_spec r' r (hS5 r' hr') (hS5 r hr)).1.mpr (d5 r' hr' r hr (fun e => hne e.symm))
  · exact base x hx mx3
  · intro r hr
    exact (table_spec x r hx (hS4 r hr)).2.mpr (mx4 r hr)
  · intro r hr
    exact (table_spec x r hx (hS5 r hr)).2.mpr (mx5 r hr)

#print axioms t5_chart

end C41
