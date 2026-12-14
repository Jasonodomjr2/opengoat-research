import MixedOrbitDefs

/- Jasonodomjr2 with ChatGPT. Orbit-step checks for disjoint mixed
   rows. Bit i denotes a six-symbol tail with base-six index i.
   The type of the new row is fixed for an entire step. -/
namespace Packing43.Mixed.Orbit
open Seeds

def position (r : TRow) (i : Fin 6) :=
  if r.1 = 2 then (r.2 i,i) else (i,r.2 i)

def orient (k : Fin 3) (z : Fin 6 × Fin 6) := if k = 2 then z.swap else z

def active (k : Fin 3) (i : Fin 6) : Prop := k = 0 ∨ i ≠ 0

instance (k : Fin 3) (i : Fin 6) : Decidable (active k i) :=
  inferInstanceAs (Decidable (k = 0 ∨ i ≠ 0))

def avoidBit (k : Fin 3) (r : TRow) (i : Fin 6) :=
  let z := orient k (position r i)
  if active r.1 i ∧ active k z.1 then allWords ^^^ M z.1 z.2 else allWords

def noOther (j : Fin 6) :=
  common (fun i => if i = 0 ∨ i = j then allWords else allWords ^^^ M i 0) sixPlaces

def someMask (f : Fin 6 → ℕ) : List (Fin 6) → ℕ
  | [] => 0
  | j :: js => f j ||| someMask f js

def shape (k : Fin 3) : ℕ :=
  if k = 0 then Seeds.allowed false &&& (allWords ^^^ M 0 0)
  else Seeds.allowed true &&& M 0 0 &&& someMask noOther sixPlaces

def candidateBits (k : Fin 3) (D : List TRow) :=
  shape k &&& common (fun r => common (avoidBit k r) sixPlaces) D

def moved (f p : Tail) (w v : TRow) : Bool :=
  w.1 == v.1 && if w.1 = 2 then rowTest p f w.2 v.2 else rowTest f p w.2 v.2

def verify (k : Fin 3) (D : List TRow) (dst : Array (List TRow)) (c : SymCert) : Bool :=
  let E := dst.getD c.e []
  permTest c.f && permTest c.p && ((c.f 0).val == 0) && ((c.p 0).val == 0) &&
    decide (E.length ≤ D.length + 1) &&
    ((k,c.w) :: D).all (fun w => E.any (moved c.f c.p w))

def step (k : Fin 3) (D : List TRow) (dst : Array (List TRow)) (cs : List SymCert) : Bool :=
  (candidateBits k D &&& proposed cs == candidateBits k D) &&
    cs.all (verify k D dst)

def Steps (k : Fin 3) (src dst : Array (List TRow)) : Prop :=
  ∀ D ∈ src, ∃ cs, step k D dst cs = true

abbrev Batch := List (List TRow × List SymCert)
def test (k : Fin 3) (dst : Array (List TRow)) (b : Batch) :=
  b.all fun p => step k p.1 dst p.2

theorem fromBatches {k : Fin 3} {src dst : Array (List TRow)}
    (bs : List Batch) (index : bs.flatten.map Prod.fst = src.toList)
    (checks : ∀ b ∈ bs, test k dst b = true) : Steps k src dst := by
  intro D hd
  rw [Array.mem_def,← index,List.mem_map] at hd
  obtain ⟨p,hp,rfl⟩ := hd
  obtain ⟨b,hb,hp⟩ := List.mem_flatten.mp hp
  exact ⟨p.2,List.all_eq_true.mp (checks b hb) p hp⟩

end Packing43.Mixed.Orbit

