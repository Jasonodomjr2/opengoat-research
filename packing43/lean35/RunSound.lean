import RunTake
import RunAdvance
import RunClose
import SparseExact

/- Jasonodomjr2 with ChatGPT.
   The finite test is sufficient. This proof is independent of how the
   forty closed Boolean computations are discharged. -/
namespace Packing43.Run
open Finset Seeds Sparse

theorem sound : Sound := by
  intro U P Q X g env k b lo cur L R xs cand m fuel
  induction fuel generalizing P Q k b lo cur L R xs cand m with
  | zero => intro s test; rw [dfs] at test; contradiction
  | succ fuel ih =>
    intro s test
    cases L with
    | cons x L =>
      obtain ⟨D,b',out,mm,st,t⟩ := takeOne s test
      exact ih st t
    | nil =>
      cases R with
      | cons L R =>
        obtain ⟨st,t⟩ := advance s test
        exact ih st t
      | nil =>
        have eq : k = 5 := by simpa using s.len
        have empty : Q = ∅ := by simpa using s.rest.symm
        have done : P = U.filter Function.Injective := by simpa [empty] using s.perm
        rw [dfs,ite_eq_left (by rfl : ([] : List T).length = 0),ite_eq_left eq] at test
        split at test
        · contradiction
        · rename_i pos
          exact finish_ok s.lab (s.four (Nat.pos_of_ne_zero pos)) s.unique (s.value.trans done)
            s.labels s.pool (s.ex.trans (congrArg Finset.card s.extras))
            (by rw [← done]; exact s.priceBound) test

theorem exact_of_cases (ok : ∀ E ∈ stage53, check E = true) :
    HasBlocks 32 ∧ ¬HasBlocks 33 ∧ Bound 32 ∧ ¬Bound 31 :=
  exact32_of_minimal (close sound ok)

end Packing43.Run
#print axioms Packing43.Run.sound
#print axioms Packing43.Run.exact_of_cases
