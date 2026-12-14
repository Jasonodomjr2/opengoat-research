import FiveCommon
import FourFifteen
import Seeds

/- Jasonodomjr2 with ChatGPT.
   The three remaining finite checks on six-letter tails. A label is a
   first symbol in 1..5. The C++ search indexes these labels by 0..4.
   Count each missed pair twice, once at each of its endpoints. -/
namespace Packing43.Sparse
open Finset Normal Seeds

def score (g : Tail → Fin 6) (w v : Tail) : ℕ :=
  overlap w v + if g w = g v then 1 else 0

def misses (U : Finset Tail) (g : Tail → Fin 6) (w : Tail) : ℕ :=
  (U.filter fun v => score g w v = 0).card

def price (U : Finset Tail) (g : Tail → Fin 6) : ℕ :=
  ∑ w ∈ U, misses U g w

structure Labeled (U : Finset Tail) (g : Tail → Fin 6) : Prop where
  labels : ∀ w ∈ U, g w ≠ 0
  sparse : ∀ w ∈ U, ∀ v ∈ U, w ≠ v → score g w v ≤ 1

/-- If five points are missed in common, all tails are permutations. -/
def FiveCase (U : Finset Tail) (g : Tail → Fin 6) : Prop :=
  (∀ w ∈ U, Function.Injective w) ∧
  ((U.card = 15 ∧ price U g ≤ 12) ∨ (U.card = 16 ∧ price U g ≤ 16))

/-- If four are missed in common, one omitted row has a fixed zero
    in five coordinates. Only zeros may repeat. At the larger price
    the missed pairs are disjoint. -/
def FourCase (U : Finset Tail) (g : Tail → Fin 6) : Prop :=
  U.card = 15 ∧ 11 ≤ (U.filter Function.Injective).card ∧
  (∀ w ∈ U, valid true w) ∧
  (∃ α v : Fin 6, v ≠ 0 ∧ ∀ w ∈ U,
    (if g w = v then 1 else 0) + ((univ.erase α).filter fun j => w j = 0).card ≤ 1) ∧
  price U g ≤ 12 ∧ (price U g ≤ 10 ∨ ∀ w ∈ U, misses U g w ≤ 1)

def Check : Prop :=
  ∀ (U : Finset Tail) (g : Tail → Fin 6), Labeled U g → FiveCase U g ∨ FourCase U g → False

variable {a : Table} {S : Finset Ix} (norm : Normalized a S)

include norm in
theorem stripMarks :
    let R := S \ markSet a S
    let U := tails a R
    U.card = R.card ∧ (U.filter Function.Injective).card = (permutations a S).card ∧
    ∃ g : Tail → Fin 6, Labeled U g ∧ (∀ i ∈ R, g (tail (a i)) = a i 0) ∧
      (∀ i ∈ R, misses U g (tail (a i)) = rowMiss a R i) ∧ price U g = leave a R := by
  intro R U
  have sub : R ⊆ S := sdiff_subset
  have inj := (tailInjective norm).mono (show (R : Set Ix) ⊆ S from sub)
  let f : ↥R → Tail := fun i => tail (a i.val)
  have fi : Function.Injective f := fun i j ne => Subtype.ext (inj i.property j.property ne)
  let g := Function.extend f (fun i => a i.val 0) (fun _ => 0)
  have eq (i : Ix) (hi : i ∈ R) : g (tail (a i)) = a i 0 :=
    fi.extend_apply (fun i => a i.val 0) _ ⟨i, hi⟩
  have rel (i : Ix) (hi : i ∈ R) (k : Ix) (hk : k ∈ R) :
      score g (tail (a i)) (tail (a k)) = agreements (a i) (a k) := by
    rw [agreementSplit,score,eq i hi,eq k hk]
  have single (i : Ix) (hi : i ∈ R) : misses U g (tail (a i)) = rowMiss a R i := by
    unfold misses U tails rowMiss
    rw [filter_image,card_image_of_injOn (inj.mono (show _ from filter_subset _ _))]
    exact congrArg Finset.card (filter_congr fun k hk => by rw [rel i hi k hk])
  refine ⟨card_image_of_injOn inj,?_,g,⟨?_,?_⟩,eq,single,?_⟩
  · unfold U tails
    rw [filter_image,card_image_of_injOn (inj.mono (show _ from filter_subset _ _))]
    rfl
  · intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    rw [eq i hi]
    exact fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨sub hi,e⟩)
  · intro w hw v hv ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    rw [rel i hi k hk]
    exact norm.sparse i (sub hi) k (sub hk) (fun e => ne (e ▸ rfl))
  · unfold price U tails
    rw [sum_image inj]
    exact sum_congr rfl single

include norm in
theorem allPermutations (six : (markSet a S).card = 6) :
    ∀ w ∈ tails a (S \ markSet a S), Function.Injective w := by
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  have h : i ∈ permutations a S := by rw [norm.full six]; exact hi
  exact (mem_filter.mp h).2

theorem rowBudget (a : Table) (S : Finset Ix) :
    leave a (S \ markSet a S) ≤ ∑ i ∈ S \ markSet a S, rowMiss a S i := by
  refine sum_le_sum fun i _ => ?_
  exact card_le_card (filter_subset_filter _ sdiff_subset)

theorem fiveA (test : Check) : M5A := by
  intro a S n norm six cost
  let R := S \ markSet a S
  obtain ⟨c,_,g,good,_,_,p⟩ := stripMarks norm
  have m : R.card = 15 := by
    unfold R
    rw [card_sdiff_of_subset (show markSet a S ⊆ S from filter_subset _ _), n, six]
  have b : (∑ i ∈ R, rowMiss a S i) ≤ leave a S :=
    sum_le_sum_of_subset (show R ⊆ S from sdiff_subset)
  exact test _ g good (.inl ⟨allPermutations norm six,
    .inl ⟨c.trans m,p.le.trans ((rowBudget a S).trans (b.trans cost))⟩⟩)

theorem fiveB (test : Check) : M5B := by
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
  exact test _ g good (.inl ⟨allPermutations norm six,
    .inr ⟨c.trans m,p.le.trans ((rowBudget a S).trans b.le)⟩⟩)

theorem four (test : Check) : FifteenSearch := by
  intro a S norm five n q α v vn cell R budget mat
  obtain ⟨c,t,g,good,eq,s,p⟩ := stripMarks norm
  have m : R.card = 15 := by
    unfold R
    rw [card_sdiff_of_subset (show markSet a S ⊆ S from filter_subset _ _), n, five]
  refine test _ g good (.inr ⟨c.trans m,(show 11 ≤ (permutations a S).card by omega).trans t.ge,
    ?_,⟨α,v,vn,?_⟩,p.le.trans budget,?_⟩)
  · intro w hw k j e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact (norm.distinct i hi k j e).imp_right (fun h => ⟨h.1,rfl⟩)
  · intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    rw [eq i hi]
    exact cell i hi
  · rcases mat with h | h
    · exact .inl (p.le.trans h)
    right
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    rw [s i hi]
    exact h i hi

theorem sufficient (test : Check) : M5A ∧ M5B ∧ FifteenSearch :=
  ⟨fiveA test, fiveB test, four test⟩

end Packing43.Sparse
#print axioms Packing43.Sparse.sufficient
