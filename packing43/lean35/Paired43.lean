import MixedSelect
import MixedGrid
import MixedSeedBridge
import WeakSummary
import Bound13

/- Jasonodomjr2 with ChatGPT. Intersect two regular pencils.
   Five common missed points give a pure permutation instance.
   Four common missed points give a grid with one split cell. -/
namespace Packing43.Paired
open Finset Seeds Sparse Normal Mixed

def ExcludeGrid : Prop := ∀ (D T : Finset TRow),
    (D.card = 5 ∨ D.card = 6) → GridSeed D T → False
def ExcludeFive : Prop :=
  ∀ (U : Finset Tail) (g : Tail → Fin 6), Labeled U g → FiveCase U g → False

theorem noFour (B : Blocks) (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (cap : ∀ x, (pencil B x).card ≤ 6) (test : ExcludeGrid)
    (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B) (m : missed B x y)
    (four : (neighborhood B x ∩ neighborhood B y).card = 4) : False := by
  obtain ⟨u,v,⟨G⟩⟩ := paired B size linear x hx y hy m four
  obtain ⟨z,hz,S,sub,n,card,cut⟩ := chooseCore B size linear cap x hx y hy m four u v G.spec
  obtain ⟨D,T,sz,seed⟩ := toGridSeed B size linear x y u v four G z hz S sub n card cut
  exact test D T sz seed

theorem fiveA (test : ExcludeFive) : M5A := by
  intro a S n norm six cost
  let R := S \ markSet a S
  obtain ⟨c,_,g,good,_,_,p⟩ := stripMarks norm
  have m : R.card = 15 := by
    unfold R
    rw [card_sdiff_of_subset (show markSet a S ⊆ S from filter_subset _ _), n, six]
  have b : (∑ i ∈ R, rowMiss a S i) ≤ leave a S :=
    sum_le_sum_of_subset (show R ⊆ S from sdiff_subset)
  exact test _ g good ⟨allPermutations norm six,
    .inl ⟨c.trans m,p.le.trans ((rowBudget a S).trans (b.trans cost))⟩⟩

theorem fiveB (test : ExcludeFive) : M5B := by
  intro a S n norm six one
  let R := S \ markSet a S
  obtain ⟨c,_,g,good,_,_,p⟩ := stripMarks norm
  have m : R.card = 16 := by
    unfold R
    rw [card_sdiff_of_subset (show markSet a S ⊆ S from filter_subset _ _), n, six]
  have b : (∑ i ∈ R, rowMiss a S i) = 16 := by
    unfold rowMiss R
    rw [sum_congr rfl one,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    exact m
  exact test _ g good ⟨allPermutations norm six,
    .inr ⟨c.trans m,p.le.trans ((rowBudget a S).trans b.le)⟩⟩

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ x, (pencil B x).card ≤ 6)
  (bound : ∀ x ∈ reg B, (kept B x).card ≤ 24 ∧
     ((kept B x).card = 24 → 5 ≤ h B x))
  (testA : M5A) (testB : M5B) (test4 : ExcludeGrid)

include size linear cap testA testB test4 in
theorem sparsePencils (x : Pt) (hx : x ∈ reg B)
    (n : 21 ≤ (kept B x).card) (y : Pt) (hy : y ∈ reg B) (m : missed B x y) :
    (neighborhood B x ∩ neighborhood B y).card ≤ 3 := by
  have := noFiveCommon B size linear cap testA testB x hx n y hy m
  by_contra bad
  exact noFour B size linear cap test4 x hx y hy m (by omega)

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
  exact noFour B size linear cap test4 x hx y hy m four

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


theorem no33 (five : ExcludeFive) (grid : ExcludeGrid) : ¬HasBlocks 33 := by
  rintro ⟨V,sz,lin⟩
  exact weakFinish13 V sz lin (degreeSix V sz lin) (fiveA five) (fiveB five) grid fourteenMisses

theorem exact (five : ExcludeFive) (grid : ExcludeGrid) :
    HasBlocks 32 ∧ ¬HasBlocks 33 ∧ Bound 32 ∧ ¬Bound 31 :=
  ⟨exists32,no33 five grid,threshold32.mpr (no33 five grid),bound31_false⟩

end Packing43.Paired
#print axioms Packing43.Paired.exact
