import CoverFinal41
/-
  T5Final41: the five-pencil computation on the chart, for EVERY third class, with point masks only.
  (Jasonodomjr2 / Claude.)

  There are no catalogue rows forming three classes `A`, `S4`, `S5` of four pairwise disjoint rows each
  and one further row `x` such that any two rows from different classes, and `x` with every row, share
  exactly one point.  (`ptsOf r` is the 34-bit point mask of catalogue row `r`; `Single m` means that
  `m` has exactly one bit, see `single_iff`.)  Together with `cat_complete` this is the complete
  chart-level content of the five-pencil lemma; what remains for `FivePencil` is the passage from a
  packing to the chart (obligation O3).
-/
namespace C41
open Finset

theorem five_pencil_chart (A S4 S5 : Finset Nat) (x : Nat)
    (hA : ∀ a ∈ A, a < 1944) (hS4 : ∀ r ∈ S4, r < 1944) (hS5 : ∀ r ∈ S5, r < 1944) (hx : x < 1944)
    (cA : A.card = 4) (c4 : S4.card = 4) (c5 : S5.card = 4)
    (dA : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ptsOf a &&& ptsOf a' = 0)
    (d4 : ∀ r ∈ S4, ∀ r' ∈ S4, r ≠ r' → ptsOf r &&& ptsOf r' = 0)
    (d5 : ∀ r ∈ S5, ∀ r' ∈ S5, r ≠ r' → ptsOf r &&& ptsOf r' = 0)
    (mA4 : ∀ r ∈ S4, ∀ a ∈ A, Single (ptsOf r &&& ptsOf a))
    (mA5 : ∀ r ∈ S5, ∀ a ∈ A, Single (ptsOf r &&& ptsOf a))
    (m45 : ∀ r ∈ S5, ∀ r' ∈ S4, Single (ptsOf r &&& ptsOf r'))
    (mxA : ∀ a ∈ A, Single (ptsOf x &&& ptsOf a))
    (mx4 : ∀ r ∈ S4, Single (ptsOf x &&& ptsOf r))
    (mx5 : ∀ r ∈ S5, Single (ptsOf x &&& ptsOf r)) : False := by
  refine t5_all_classes repsCover A S4 S5 x cA hA ?_ hS4 hS5 hx c4 c5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a ha a' ha' hne
    exact (table_spec a' a (hA a' ha') (hA a ha)).1.mpr (dA a' ha' a ha (fun e => hne e.symm))
  · intro r hr r' hr' hne
    exact (table_spec r' r (hS4 r' hr') (hS4 r hr)).1.mpr (d4 r' hr' r hr (fun e => hne e.symm))
  · intro r hr r' hr' hne
    exact (table_spec r' r (hS5 r' hr') (hS5 r hr)).1.mpr (d5 r' hr' r hr (fun e => hne e.symm))
  · intro r hr a ha
    exact (table_spec r a (hS4 r hr) (hA a ha)).2.mpr (mA4 r hr a ha)
  · intro r hr a ha
    exact (table_spec r a (hS5 r hr) (hA a ha)).2.mpr (mA5 r hr a ha)
  · intro r hr r' hr'
    exact (table_spec r r' (hS5 r hr) (hS4 r' hr')).2.mpr (m45 r hr r' hr')
  · intro a ha
    exact (table_spec x a hx (hA a ha)).2.mpr (mxA a ha)
  · intro r hr
    exact (table_spec x r hx (hS4 r hr)).2.mpr (mx4 r hr)
  · intro r hr
    exact (table_spec x r hx (hS5 r hr)).2.mpr (mx5 r hr)

#print axioms five_pencil_chart

end C41
