import GridPaintProof
import MixedRows

/- Jasonodomjr2 with ChatGPT. Sharpness of the abstract grid constraints.
   These examples are chart configurations. They need not extend to
   seven-point packings on 43 points. -/
namespace Packing43.Mixed.Examples
open Finset

/-- An explicit version of the grid constraints with variable row count,
    cut and number of colors. -/
def feasible (D T : Finset TRow) (n k q : ℕ) (g : TRow → Fin q) : Prop :=
  Disjoint D T ∧
  D.card + T.card = n ∧
  (∀ w ∈ D ∪ T, allowed w) ∧
  (∀ w ∈ D, ¬ rareRow w) ∧
  (∀ w ∈ D, ∀ v ∈ D, w ≠ v → (chart w ∩ chart v).card = 0) ∧
  (∀ w ∈ D ∪ T, ∀ v ∈ D ∪ T, w ≠ v → (chart w ∩ chart v).card ≤ 1) ∧
  (∑ w ∈ T, gridMiss D w) = k ∧
  (∀ w ∈ T, ∀ v ∈ T, ¬ rareRow w → ¬ rareRow v → w ≠ v →
    g w = g v → (chart w ∩ chart v).card = 0)

def D : Finset TRow := {r120,r267,r424,r599,r703,r2101}
def T17 : Finset TRow :=
  {r11,r151,r484,r2147,r212,r528,r647,r344,r382,r675,r817}
def T18 : Finset TRow :=
  {r11,r151,r382,r647,r212,r300,r2147,r344,r528,r447,r484,r675}

def g3 (w : TRow) : Fin 3 :=
  if w ∈ ({r151,r484,r2147} : Finset TRow) then 0
  else if w ∈ ({r212,r528,r647} : Finset TRow) then 1 else 2
def g4 (w : TRow) : Fin 4 :=
  if w ∈ ({r151,r382,r647} : Finset TRow) then 0
  else if w ∈ ({r212,r300,r2147} : Finset TRow) then 1
  else if w ∈ ({r344,r528} : Finset TRow) then 2 else 3

local instance (w : TRow) : Decidable (allowed w) := by
  unfold allowed Function.Injective
  split <;> infer_instance

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem sizeD : D.card = 6 := by decide +kernel

theorem seventeen : feasible D T17 17 1 3 g3 := by
  unfold feasible rareRow
  repeat' apply And.intro
  all_goals decide +kernel

theorem eighteen : feasible D T18 18 0 4 g4 := by
  unfold feasible rareRow
  repeat' apply And.intro
  all_goals decide +kernel

theorem notThree : ¬ GridSeed D T18 := by
  intro h
  apply paintTest_ok h (L := [r151,r212,r344,r300,r528,r447]) _ [0,1,2,3,4,5]
  all_goals decide +kernel

theorem requiresFour (g : TRow → Fin 3) :
    ¬ (∀ w ∈ T18, ∀ v ∈ T18, ¬ rareRow w → ¬ rareRow v → w ≠ v →
      g w = g v → (chart w ∩ chart v).card = 0) := by
  intro h
  obtain ⟨a,b,c,d,e,f,k,_⟩ := eighteen
  exact notThree ⟨a,b,c,d,e,f,k.le.trans (by decide),g,h⟩

/-- The ordinary intersection graph of T18 contains no complete
    subgraph on four vertices. -/
theorem noFour :
    ∀ w ∈ T18, ¬rareRow w → ∀ x ∈ T18, ¬rareRow x →
    (chart w ∩ chart x).card = 1 → ∀ y ∈ T18, ¬rareRow y →
    (chart w ∩ chart y).card = 1 → (chart x ∩ chart y).card = 1 →
    ∀ z ∈ T18, ¬rareRow z → (chart w ∩ chart z).card = 1 →
    (chart x ∩ chart z).card = 1 → (chart y ∩ chart z).card ≠ 1 := by
  unfold rareRow
  decide +kernel

def attainable (n : ℕ) : Prop :=
  ∃ (A B : Finset TRow) (k : ℕ) (g : TRow → Fin 3),
    (A.card = 5 ∨ A.card = 6) ∧ k ≤ 3 ∧ feasible A B n k 3 g

/-- The upper bound here takes exactly the finite rejection statement
    Paired.ExcludeGrid as its premise. The examples above are unconditional. -/
theorem sharp (reject : ∀ A B : Finset TRow,
    (A.card = 5 ∨ A.card = 6) → GridSeed A B → False) :
    IsGreatest {n : ℕ | attainable n} 17 := by
  refine ⟨⟨D,T17,1,g3,.inr sizeD,by decide,seventeen⟩,?_⟩
  rintro n ⟨A,B,k,g,sz,cut,h⟩
  obtain ⟨dis,count,good,ordinary,deranged,sparse,cost,paint⟩ := h
  by_contra bad
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq
    (show 18 - A.card ≤ B.card by omega)
  have both : A ∪ T ⊆ A ∪ B := union_subset_union Subset.rfl sub
  apply reject A T sz
  refine ⟨dis.mono_right sub,by omega,fun w hw => good w (both hw),
    ordinary,deranged,fun w hw t ht => sparse w (both hw) t (both ht),?_,
    g,fun w hw t ht => paint w (sub hw) t (sub ht)⟩
  exact (sum_le_sum_of_subset sub).trans (cost.le.trans cut)

#print axioms sharp
#print axioms sizeD
#print axioms seventeen
#print axioms eighteen
#print axioms requiresFour
#print axioms noFour
end Packing43.Mixed.Examples
