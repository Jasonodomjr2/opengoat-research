import ColourCheck
import ColoringLanguage

/-!
Pointwise comparison of the public verifiers for OpenGoat task a9ce2d6a1840.
The graph word x and the supplied certificate w stay fixed throughout.

Dependencies on OpenGoat main at 4db4bf951404b36631eab8311508cfb712268273:
* ColourCheck.lean from jkivilin's gist 4b90903305dbdaec6067aa475ec1b724,
  revision 21942c304fdff0da06f6478048a261f92ac8d95d.
* CompactColoring.lean and ColoringLanguage.lean from the compact-coloring
  directory of Jasonodomjr2/opengoat-research at
  a8cc4e24b1a06935360ac4e663593ca70375cec0.
Build the imported modules first, then compile this file with Lean 4.36.0.
-/
namespace ExactColoringComparison

open OpenGoat.CompactColoring

private theorem recoverHeader (x : Word) (hd : false ∈ x) :
    header (count x) (edges x) = x := by
  induction x with
  | nil => simp at hd
  | cons b x ih =>
    cases b with
    | false => simp [header, count, edges]
    | true =>
      simp only [List.mem_cons, Bool.false_eq_true, false_or] at hd
      simpa [header, count, edges, List.replicate_succ] using
        congrArg (true :: ·) (ih hd)

/-- The two relations agree on every pair of bitstrings. -/
theorem sameSuppliedColoring (x w : Word) :
    Accepts x w ↔ PEqualNP.ColourCheck.Colours (x, w) := by
  constructor
  · rintro ⟨⟨hd, hlen, hw⟩, hp, he⟩
    refine ⟨count x, edges x, (recoverHeader x hd).symm, hlen, hw, ?_, ?_⟩
    · simpa only [Palette, color, ne_eq, Prod.mk.injEq] using hp
    · simpa only [Proper, color, slots, PEqualNP.ColourCheck.pairs, ne_eq, Prod.mk.injEq] using he
  · rintro ⟨n, e, hx, hlen, hw, hp, he⟩
    change x = header n e at hx
    subst x
    refine ⟨⟨by simp [header], by simpa only [edges_header, count_header, slots, PEqualNP.ColourCheck.pairs] using hlen,
      by simpa only [count_header] using hw⟩, ?_, ?_⟩
    · simpa only [Palette, color, count_header, ne_eq, Prod.mk.injEq] using hp
    · simpa only [Proper, color, slots, PEqualNP.ColourCheck.pairs, count_header, edges_header, ne_eq, Prod.mk.injEq] using he

/-- Both executable checks return the same Boolean, including on malformed words. -/
theorem sameDecision (x w : Word) :
    check x w = PEqualNP.ColourCheck.check (x, w) :=
  Bool.eq_iff_iff.mpr <|
    (check_spec x w).trans ((sameSuppliedColoring x w).trans
      (PEqualNP.ColourCheck.check_iff (x, w)).symm)

/-- The polynomial-time theorems concern the identical set of ordered pairs. -/
theorem sameRelation :
    {p : Word × Word | Accepts p.1 p.2} = {p | PEqualNP.ColourCheck.Colours p} :=
  Set.ext fun p => sameSuppliedColoring p.1 p.2

/-- A single edge on two vertices. Changing only the supplied bits flips the result. -/
example :
    check [true, true, false, true] [false, false, false, true] = true ∧
    check [true, true, false, true] [false, false, false, false] = false := by
  decide

/-- Both main verifiers accept the empty graph with its empty certificate. -/
example : check [false] [] = true ∧ PEqualNP.ColourCheck.check ([false], []) = true := by
  decide

#print axioms sameSuppliedColoring
#print axioms sameDecision
#print axioms sameRelation
#print axioms OpenGoat.CompactColoring.verifier_in_polytime
#print axioms PEqualNP.ColourCheck.colours_polyTime

end ExactColoringComparison
