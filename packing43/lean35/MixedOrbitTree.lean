import MixedOrbitCheck

/- Jasonodomjr2 with ChatGPT. Balanced lookups for larger tables.
   Every leaf is checked against the target array once. The choices
   of numerical cutoffs affect speed only. -/
namespace Packing43.Mixed.Orbit
open Seeds

inductive Tree where
  | leaf (row : List TRow)
  | fork (cut : ℕ) (l r : Tree)

namespace Tree

def lookup (i : ℕ) : Tree → List TRow
  | .leaf row => row
  | .fork cut l r => if i < cut then lookup i l else lookup i r

def leaves : Tree → List (List TRow)
  | .leaf row => [row]
  | .fork _ l r => leaves l ++ leaves r

theorem mem (i : ℕ) (t : Tree) : lookup i t ∈ t.leaves := by
  induction t with
  | leaf row => simp [lookup,leaves]
  | fork n l r il ir =>
    rw [lookup,leaves,List.mem_append]
    split
    · exact .inl il
    · exact .inr ir

def Fits (t : Tree) (a : Array (List TRow)) := t.leaves = a.toList

theorem join {t u : Tree} {a b : Array (List TRow)} {n : ℕ}
    (h : t.Fits a) (k : u.Fits b) : (fork n t u).Fits (a ++ b) := by
  rw [Fits,leaves,Array.toList_append,h,k]

def validAt (k : Fin 3) (D : List TRow) (t : Tree) (c : SymCert) : Bool :=
  let E := t.lookup c.e
  permTest c.f && permTest c.p && ((c.f 0).val == 0) && ((c.p 0).val == 0) &&
    decide (E.length ≤ D.length + 1) &&
    ((k,c.w) :: D).all (fun w => E.any (moved c.f c.p w))

def check (k : Fin 3) (D : List TRow) (t : Tree) (cs : List SymCert) : Bool :=
  (candidateBits k D &&& proposed cs == candidateBits k D) &&
    cs.all (validAt k D t)

def batch (k : Fin 3) (t : Tree) (b : Batch) :=
  b.all fun p => check k p.1 t p.2

variable {t : Tree} {src dst : Array (List TRow)} {k : Fin 3} {D : List TRow}

private theorem transport (fit : t.Fits dst) (cs : List SymCert)
    (ok : cs.all (validAt k D t) = true) :
    ∃ ds, proposed ds = proposed cs ∧ ds.all (verify k D dst) = true := by
  induction cs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨ds,masks,check⟩ := ih ok.2
    have member := mem c.e t
    rw [fit] at member
    have im : t.lookup c.e ∈ dst := Array.mem_def.mpr member
    obtain ⟨i,hi,eq⟩ := Array.mem_iff_getElem.mp im
    have look : dst.getD i [] = t.lookup c.e := by
      rw [Array.getD_eq_getD_getElem?,Array.getD_getElem?,dite_eq_left hi,eq]
    refine ⟨{c with e := i} :: ds, ?_, ?_⟩
    · simp only [proposed,masks]
    rw [List.all_cons,Bool.and_eq_true]
    refine ⟨?_,check⟩
    simp only [verify,look]
    exact ok.1

theorem steps {bs : List Batch} (fit : t.Fits dst)
    (index : bs.flatten.map Prod.fst = src.toList)
    (checks : ∀ b ∈ bs, batch k t b = true) : Steps k src dst := by
  intro D hd
  rw [Array.mem_def,← index,List.mem_map] at hd
  obtain ⟨p,hp,rfl⟩ := hd
  obtain ⟨b,hb,hp⟩ := List.mem_flatten.mp hp
  have ok : check k p.1 t p.2 = true := List.all_eq_true.mp (checks b hb) p hp
  rw [check,Bool.and_eq_true] at ok
  obtain ⟨ds,pe,yes⟩ := transport fit _ ok.2
  refine ⟨ds,?_⟩
  rw [step,Bool.and_eq_true,pe]
  exact ⟨ok.1,yes⟩

end Tree
end Packing43.Mixed.Orbit
#print axioms Packing43.Mixed.Orbit.Tree.steps

