import Degree
import Mathlib.Data.Fintype.EquivFin
import Moments

/- Jasonodomjr2 with ChatGPT.
   Detection of a large class in 23 rows with at most 14 leave edges.
   This uses the ten-complete-outside-row threshold. -/
namespace Packing43.Moments
open Finset

theorem highClasses11 (a : Membership 23)
    (binary : ∀ c i, a c i = 0 ∨ a c i = 1)
    (seven : ∀ i, ∑ c, a c i = 7)
    (sparse : ∀ i j, i ≠ j → ∑ c, a c i * a c j ≤ 1)
    (small : total a ≤ 28) :
    (univ.filter fun c => 11 ≤ shifted a c).card ≤ 4 := by
  by_contra bad
  have hT : 5 ≤ (univ.filter fun c => 11 ≤ shifted a c).card := by omega
  obtain ⟨T, sub, sz⟩ := exists_subset_card_eq hT
  let b := 7 * total a - 69
  let cost (c : Fin 42) := (37 * shifted a c - b)^2
  have low : 5 * (407 - b)^2 ≤ ∑ c, cost c := by
    calc
      _ = ∑ _c ∈ T, (407 - b)^2 := by rw [sum_const, sz, nsmul_eq_mul]; norm_num
      _ ≤ ∑ c ∈ T, cost c := by
        refine sum_le_sum ?_
        intro c hc
        have h : 11 ≤ shifted a c := (mem_filter.mp (sub hc)).2
        unfold cost
        exact pow_le_pow_left₀ (by unfold b; omega) (by omega) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _ => sq_nonneg _)
  have expansion : ∑ c, cost c =
      1369 * (∑ c, shifted a c ^ 2) - 74*b * (∑ c, shifted a c) + 42*b^2 := by
    have e (c : Fin 42) : cost c = 1369 * shifted a c ^ 2 - 74*b * shifted a c + b^2 := by
      unfold cost
      ring
    simp_rw [e]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    norm_num
  rw [expansion, shiftedTotal a seven] at low
  have upper := shiftedSquares a binary seven sparse
  unfold b at low
  norm_num at low upper
  linarith [sq_nonneg (total a - 28)]


variable (a : Table)
  (binary : ∀ c i, a c i = 0 ∨ a c i = 1)
  (seven : ∀ i, ∑ c, a c i = 7)
  (sparse : ∀ i j, i ≠ j → ∑ c, a c i * a c j ≤ 1)
  (col : Fin 42 → Fin 7)
  (width : ∀ j, (column col j).card = 6)
  (cover : ∀ j i, ∑ c ∈ column col j, a c i = 1)
  (cap : ∀ c, size a c ≤ 5)
  (large : ∀ c, size a c = 5 → 9 ≤ incidences a c)
  (small : total a ≤ 28)

include binary seven sparse large small in
theorem fourFives : (∑ c, five a c) ≤ 4 := by
  have high := highClasses11 a binary seven sparse small
  let H := univ.filter (fun c => 11 ≤ shifted a c)
  have low : (∑ c, five a c) ≤ ∑ c : Fin 42, (if c ∈ H then (1 : ℤ) else 0) := by
    refine sum_le_sum ?_
    intro c _
    unfold five
    by_cases eq : size a c = 5
    · have big := large c eq
      have inside : c ∈ H := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [shiftedIdentity]
        unfold deficit
        omega
      simp [eq,inside]
    · simp only [eq,ite_false]
      split <;> omega
  rw [sum_ite_mem _ _ (fun _ => (1 : ℤ)), univ_inter, sum_const, nsmul_eq_mul, mul_one] at low
  change H.card ≤ 4 at high
  omega

include seven in
theorem deficitTotal : ∑ c, deficit a c = 7 := by
  unfold deficit size
  rw [sum_sub_distrib, sum_comm (s:=univ) (t:=univ)]
  norm_num [seven]

include width cover in
theorem deficitColumn (j : Fin 7) : (∑ c ∈ column col j, deficit a c) = 1 := by
  unfold deficit size
  rw [sum_sub_distrib, sum_comm (s:=column col j) (t:=univ)]
  norm_num [width,cover]

include seven width cover cap small in
theorem existsFive : ∃ c, size a c = 5 := by
  by_contra none
  have pos (c : Fin 42) : 0 ≤ deficit a c := by
    unfold deficit
    have := cap c
    have ne : size a c ≠ 5 := fun eq => none ⟨c,eq⟩
    omega
  have bound : (∑ j, ∑ c ∈ column col j, deficit a c ^ 2) ≤ ∑ _j : Fin 7, (1 : ℤ) := by
    apply sum_le_sum
    intro j _
    have sqb := nonnegativeSquares (column col j) (deficit a) (fun c _ => pos c)
    rwa [deficitColumn a col width cover j, one_pow] at sqb
  rw [sumColumns col (fun c => deficit a c ^ 2), deficitSquares a seven,
      sum_const,card_fin,nsmul_eq_mul,mul_one] at bound
  omega

include seven in
theorem deficitRow (i : Fin 23) :
    ∑ c, a c i * deficit a c = deg a i - 1 := by
  have d : deg a i = 29 - ∑ c, a c i * size a c := by
    unfold deg leave size
    rw [sum_sub_distrib,sum_add_distrib,sum_comm (s:=univ) (t:=univ)]
    simp only [mul_sum]
    norm_num
  unfold deficit
  simp only [mul_sub,sum_sub_distrib,← sum_mul,seven]
  omega


/- Two distinct classes have at most one common row. -/
def meet (c d : Fin 42) : ℤ := ∑ i, a c i * a d i
def commonRows (c d : Fin 42) := univ.filter (fun i => a c i = 1 ∧ a d i = 1)

include binary in
theorem entryNonnegative (c : Fin 42) (i : Fin 23) : 0 ≤ a c i := by
  rcases binary c i with eq|eq <;> omega

include binary in
theorem meet_eq (c d : Fin 42) : meet a c d = (commonRows a c d).card := by
  unfold meet commonRows
  have eq (i : Fin 23) : a c i * a d i = if a c i = 1 ∧ a d i = 1 then 1 else 0 := by
    rcases binary c i with e|e <;> rcases binary d i with f|f <;> simp [e,f]
  simp_rw [eq]
  rw [← sum_filter]
  simp

include binary sparse in
theorem meet_le_one (c d : Fin 42) (ne : c ≠ d) : meet a c d ≤ 1 := by
  rw [meet_eq a binary]
  suffices (commonRows a c d).card ≤ 1 by omega
  refine card_le_one.mpr ?_
  intro i hi k hk
  obtain ⟨ci,di⟩ := (mem_filter.mp hi).2
  obtain ⟨ck,dk⟩ := (mem_filter.mp hk).2
  by_contra ik
  have lower : (∑ x ∈ ({c,d} : Finset (Fin 42)), a x i * a x k) ≤ ∑ x, a x i * a x k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
      mul_nonneg (entryNonnegative a binary x i) (entryNonnegative a binary x k))
  simp [ne,ci,di,ck,dk] at lower
  have := sparse i k ik
  omega

include binary cover in
theorem meet_eq_zero (c d : Fin 42) (ne : c ≠ d) (eq : col c = col d) :
    meet a c d = 0 := by
  rw [meet_eq a binary]
  suffices commonRows a c d = ∅ by simp [this]
  refine eq_empty_of_forall_notMem ?_
  intro i hi
  obtain ⟨ci,di⟩ := (mem_filter.mp hi).2
  have sub : ({c,d} : Finset (Fin 42)) ⊆ column col (col d) := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [column,eq]
  have lower : (∑ x ∈ ({c,d} : Finset (Fin 42)), a x i) ≤ ∑ x ∈ column col (col d), a x i :=
    sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => entryNonnegative a binary x i)
  rw [cover] at lower
  simp [ne,ci,di] at lower

def adjusted (c : Fin 42) := deficit a c + five a c
def mult (i : Fin 23) := ∑ c, a c i * five a c

include cap in
theorem adjustedNonneg (c : Fin 42) : 0 ≤ adjusted a c := by
  have := cap c
  unfold adjusted deficit five
  split <;> omega

include binary in
theorem multNonneg (i : Fin 23) : 0 ≤ mult a i := by
  refine sum_nonneg fun c _ => ?_
  apply mul_nonneg (entryNonnegative a binary c i)
  unfold five
  split <;> omega

include binary in
theorem multAtLeastOne (c : Fin 42) (hc : size a c = 5) (i : Fin 23) (hi : a c i = 1) :
    1 ≤ mult a i := by
  have lb : a c i * five a c ≤ mult a i := by
    refine single_le_sum (f := fun d => a d i * five a d) ?_ (mem_univ c)
    intro d _
    apply mul_nonneg (entryNonnegative a binary d i)
    unfold five
    split <;> omega
  simpa [five,hc,hi] using lb

include seven in
theorem meetSum (c : Fin 42) :
    (∑ d, meet a c d * adjusted a d) =
    incidences a c + ∑ i, a c i * (mult a i - 1) := by
  unfold meet
  simp only [sum_mul]
  rw [sum_comm]
  unfold incidences
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  simp only [mul_assoc,← mul_sum]
  unfold adjusted mult
  simp only [mul_add,sum_add_distrib]
  rw [deficitRow a seven i]
  ring


/- Count deficits seen by a five-class. Other columns contribute at most
their full adjusted deficits, and its own column contributes nothing. -/
include binary seven sparse width cover cap in
theorem fiveBound (c : Fin 42) (hc : size a c = 5) :
    incidences a c + (∑ i, a c i * (mult a i - 1)) ≤ 5 + (∑ d, five a d) := by
  let C := column col (col c)
  have cm : c ∈ C := by simp [C,column]
  have bound : ∑ d, meet a c d * adjusted a d ≤
      ∑ d, (adjusted a d - if d ∈ C then adjusted a d else 0) := by
    refine sum_le_sum ?_
    intro d _
    by_cases eq : c = d
    · subst d
      simp [adjusted,deficit,five,hc,cm]
    by_cases dm : d ∈ C
    · have cd : col d = col c := (mem_filter.mp dm).2
      simp [dm,meet_eq_zero a binary col cover c d eq cd.symm]
    · rw [ite_eq_right dm,sub_zero]
      exact mul_le_of_le_one_left (adjustedNonneg a cap d) (meet_le_one a binary sparse c d eq)
  rw [sum_sub_distrib, sum_ite_mem _ _ (fun d => adjusted a d),
    univ_inter, meetSum a seven] at bound
  have colFive : 1 ≤ ∑ d ∈ C, five a d := by
    have aux : five a c ≤ ∑ d ∈ C, five a d := by
      refine single_le_sum (f := five a) ?_ cm
      intro d _
      unfold five
      split <;> omega
    simpa [five,hc] using aux
  unfold adjusted at bound
  rw [sum_add_distrib,sum_add_distrib,deficitTotal a seven,
      deficitColumn a col width cover (col c)] at bound
  omega


include binary in
theorem overNonneg (c : Fin 42) (hc : size a c = 5) (i : Fin 23) :
    0 ≤ a c i * (mult a i - 1) := by
  rcases binary c i with z|one
  · simp [z]
  · rw [one,one_mul]
    exact sub_nonneg.mpr (multAtLeastOne a binary c hc i one)

/- If every five-class sees at least nine leave incidences, equality
   must hold throughout. In particular the five-classes are disjoint. -/
include binary seven sparse width cover cap large small in
theorem disjointFives (i : Fin 23) : mult a i ≤ 1 := by
  by_cases inside : ∃ c, size a c = 5 ∧ a c i = 1
  · obtain ⟨c,hc,hi⟩ := inside
    have h := fiveBound a binary seven sparse col width cover cap c hc
    have hz := fourFives a binary seven sparse large small
    have ht := large c hc
    have lb : a c i * (mult a i - 1) ≤ ∑ j, a c j * (mult a j - 1) :=
      single_le_sum (f := fun j => a c j * (mult a j - 1))
        (fun j _ => overNonneg a binary c hc j) (mem_univ i)
    rw [hi,one_mul] at lb
    omega
  · have z : mult a i = 0 := by
      refine sum_eq_zero fun c _ => ?_
      rcases binary c i with hz|ho
      · simp [hz]
      · have nc : size a c ≠ 5 := fun hc => inside ⟨c,hc,ho⟩
        simp [five,nc]
    omega

theorem countFiveIncidences :
    (∑ c, five a c * incidences a c) = ∑ i, mult a i * deg a i := by
  unfold incidences mult
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => ?_
  ring

include binary seven sparse width cover small in
theorem classDichotomy28 :
    (∃ c, 6 ≤ size a c) ∨ (∃ c, size a c = 5 ∧ incidences a c ≤ 8) := by
  by_contra h
  have cap : ∀ c, size a c ≤ 5 := by
    intro c
    by_contra hc
    exact h (.inl ⟨c,by omega⟩)
  have large : ∀ c, size a c = 5 → 9 ≤ incidences a c := by
    intro c hc
    by_contra bad
    exact h (.inr ⟨c,hc,by omega⟩)
  obtain ⟨c,hc⟩ := existsFive a seven col width cover cap small
  have bound := fiveBound a binary seven sparse col width cover cap c hc
  have extra : 0 ≤ ∑ i, a c i * (mult a i - 1) :=
    sum_nonneg fun i _ => overNonneg a binary c hc i
  have big := large c hc
  have low : 9 * (∑ d, five a d) ≤ total a := by
    calc
      _ = ∑ d, 9 * five a d := by rw [mul_sum]
      _ ≤ ∑ d, five a d * incidences a d := by
        refine sum_le_sum ?_
        intro d _
        by_cases hd : size a d = 5
        · simpa [five,hd] using large d hd
        · simp [five,hd]
      _ = ∑ i, mult a i * deg a i := countFiveIncidences a
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        exact mul_le_of_le_one_left (sum_nonneg fun j _ => nonnegative a binary seven sparse i j)
          (disjointFives a binary seven sparse col width cover cap large small i)
  omega
end Packing43.Moments

#print axioms Packing43.Moments.classDichotomy28


namespace Packing43.Moments
open Finset

/- Translate a collection of blocks into a binary matrix.  Both the
   symbol and row enumerations are arbitrary bijections. -/
variable {n : ℕ} {S : Finset Ix} {x : Pt} (B : Blocks)
  (e : Fin 42 ≃ ↥(univ.erase x)) (r : Fin n ≃ ↥S)
  (avoid : ∀ i ∈ S, x ∉ B i)
  (sz : ∀ i, (B i).card = 7)
  (lin : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)

def tableOf : Membership n := fun c i => if (e c).val ∈ B (r i).val then 1 else 0

theorem reindexSum {α : Type} (T : Finset α) (q : Fin n ≃ ↥T) (f : α → ℤ) :
    (∑ i, f (q i).val) = ∑ j ∈ T, f j :=
  (q.sum_comp (fun j => f j.val)).trans (sum_coe_sort T f)

theorem tableBinary (c : Fin 42) (i : Fin n) :
    tableOf B e r c i = 0 ∨ tableOf B e r c i = 1 := by
  unfold tableOf
  split <;> simp

include avoid in
theorem rowSubset (i : Fin n) : B (r i).val ⊆ univ.erase x :=
  subset_erase.mpr ⟨subset_univ _,avoid _ (r i).property⟩

include avoid sz in
theorem rowOnes (i : Fin n) : ∑ c, tableOf B e r c i = 7 := by
  unfold tableOf
  rw [reindexSum _ e (fun y => if y ∈ B (r i).val then 1 else 0),
      sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (rowSubset B r avoid i),sz]
  norm_num

include avoid in
theorem rowPair (i j : Fin n) : ∑ c, tableOf B e r c i * tableOf B e r c j =
    ((B (r i).val ∩ B (r j).val).card : ℤ) := by
  have both (c : Fin 42) : tableOf B e r c i * tableOf B e r c j =
      if (e c).val ∈ B (r i).val ∩ B (r j).val then (1 : ℤ) else 0 := by
    unfold tableOf
    by_cases h : (e c).val ∈ B (r i).val <;> simp [h]
  simp_rw [both]
  rw [reindexSum _ e (fun y => if y ∈ B (r i).val ∩ B (r j).val then 1 else 0),
      sum_boole,filter_mem_eq_inter,
      inter_eq_right.mpr (inter_subset_left.trans (rowSubset B r avoid i))]

theorem rowDistinct (i j : Fin n) (ne : i ≠ j) : (r i).val ≠ (r j).val :=
  fun heq => ne (r.injective (Subtype.ext heq))

include avoid lin in
theorem rowSparse (i j : Fin n) (ne : i ≠ j) :
    ∑ c, tableOf B e r c i * tableOf B e r c j ≤ 1 := by
  rw [rowPair B e r avoid]
  have := lin _ _ (rowDistinct r i j ne)
  omega

theorem columnWidth (col : Pt → Fin 7)
    (width : ∀ j, (univ.filter fun y => y ≠ x ∧ col y = j).card = 6)
    (j : Fin 7) : (column (fun c => col (e c).val) j).card = 6 := by
  rw [← width j]
  refine card_bij (fun c _ => (e c).val) ?_ ?_ ?_
  · intro c hc
    exact mem_filter.mpr ⟨mem_univ _,(mem_erase.mp (e c).property).1,(mem_filter.mp hc).2⟩
  · exact fun _ _ _ _ heq => e.injective (Subtype.ext heq)
  · intro y hy
    obtain ⟨hy,ne,cj⟩ := mem_filter.mp hy
    obtain ⟨c,hc⟩ := e.surjective ⟨y,mem_erase.mpr ⟨ne,hy⟩⟩
    refine ⟨c,mem_filter.mpr ⟨mem_univ _,?_⟩,congrArg Subtype.val hc⟩
    simpa [hc] using cj

include avoid in
theorem columnCover (col : Pt → Fin 7)
    (cover : ∀ i ∈ S, ∀ j, ((B i).filter fun y => col y = j).card = 1)
    (j : Fin 7) (i : Fin n) :
    ∑ c ∈ column (fun c => col (e c).val) j, tableOf B e r c i = 1 := by
  unfold column tableOf
  rw [sum_filter, reindexSum _ e
    (fun y => if col y = j then (if y ∈ B (r i).val then 1 else 0) else 0)]
  have h (y : Pt) : (if col y = j then (if y ∈ B (r i).val then (1 : ℤ) else 0) else 0) =
      if y ∈ B (r i).val then (if col y = j then 1 else 0) else 0 := by
    by_cases eq : col y = j <;> simp [eq]
  simp_rw [h]
  rw [sum_ite_mem _ _ (fun y => if col y = j then (1 : ℤ) else 0),
      inter_eq_right.mpr (rowSubset B r avoid i),sum_boole,cover _ (r i).property]
  norm_num


theorem classSize (c : Fin 42) : size (tableOf B e r) c = ((cls B S (e c).val).card : ℤ) := by
  unfold size tableOf cls
  rw [reindexSum _ r (fun i => if (e c).val ∈ B i then 1 else 0),sum_boole]

include avoid sz lin in
theorem tableLeave (i j : Fin n) :
    leave (tableOf B e r) i j =
      if (B (r i).val ∩ B (r j).val).card = 0 then 1 else 0 := by
  unfold leave
  rw [rowPair B e r avoid i j]
  by_cases eq : j = i
  · subst j
    simp [sz]
  · have := lin _ _ (rowDistinct r i j (Ne.symm eq))
    rw [ite_eq_right eq]
    split <;> omega

include avoid sz lin in
theorem tableDeg (i : Fin n) :
    deg (tableOf B e r) i = ((S.filter fun k => (B (r i).val ∩ B k).card = 0).card : ℤ) := by
  unfold deg
  simp_rw [tableLeave B e r avoid sz lin]
  rw [reindexSum _ r (fun k => if (B (r i).val ∩ B k).card = 0 then 1 else 0),sum_boole]

include avoid sz lin in
theorem tableTotal : total (tableOf B e r) = ↑(edges2 B S) := by
  unfold total edges2
  simp_rw [tableDeg B e r avoid sz lin]
  rw [reindexSum _ r (fun i => ↑(S.filter fun k => (B i ∩ B k).card = 0).card),Nat.cast_sum]

include avoid sz lin in
theorem classIncidences (c : Fin 42) :
    incidences (tableOf B e r) c =
      ↑(∑ i ∈ cls B S (e c).val, (S.filter fun k => (B i ∩ B k).card = 0).card) := by
  unfold incidences cls
  simp_rw [tableDeg B e r avoid sz lin]
  unfold tableOf
  simp only [ite_mul,one_mul,zero_mul]
  rw [reindexSum _ r (fun i => if (e c).val ∈ B i then
        ↑(S.filter fun k => (B i ∩ B k).card = 0).card else 0),Nat.cast_sum,sum_filter]

/-- Each incomplete outside row is charged to at least one missed
    incidence in the class. -/
theorem completeBound (C : Finset Ix) (sub : C ⊆ S) :
    S.card - C.card - (completeRows B S C).card ≤
    ∑ i ∈ C, (S.filter fun k => (B i ∩ B k).card = 0).card := by
  let bad := (S \ C) \ completeRows B S C
  have count : bad.card = S.card - C.card - (completeRows B S C).card := by
    unfold bad
    have s : completeRows B S C ⊆ S \ C := filter_subset _ _
    rw [card_sdiff_of_subset s,card_sdiff_of_subset sub]
  have covers (k : Ix) (hk : k ∈ bad) : 1 ≤ (C.filter fun i => (B i ∩ B k).card = 0).card := by
    obtain ⟨outside,fail⟩ := mem_sdiff.mp hk
    have miss : ¬ ∀ i ∈ C, (B k ∩ B i).card ≠ 0 :=
      fun yes => fail (mem_filter.mpr ⟨outside,yes⟩)
    push Not at miss
    obtain ⟨i,hi,zero⟩ := miss
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,by rw [inter_comm,zero]⟩⟩
  have ss : bad ⊆ S := by
    intro i hi
    exact (mem_sdiff.mp (mem_sdiff.mp hi).1).1
  calc
    _ = ∑ _k ∈ bad, (1 : ℕ) := by rw [←count,←card_eq_sum_ones]
    _ ≤ ∑ k ∈ bad, (C.filter fun i => (B i ∩ B k).card = 0).card := sum_le_sum covers
    _ ≤ ∑ k ∈ S, (C.filter fun i => (B i ∩ B k).card = 0).card :=
      sum_le_sum_of_subset_of_nonneg ss fun _ _ _ => Nat.zero_le _
    _ = _ := by
      simp only [card_filter]
      rw [sum_comm]


/-- All moment bounds can use the same transfer to the original packing.
    The two natural numbers count directed leave edges and incidences. -/
def ClassBound (n bound t : ℕ) : Prop :=
  ∀ a : Membership n, (∀ c i, a c i = 0 ∨ a c i = 1) → (∀ i, ∑ c, a c i = 7) →
    (∀ i j, i ≠ j → ∑ c, a c i * a c j ≤ 1) →
    ∀ col : Fin 42 → Fin 7, (∀ j, (column col j).card = 6) →
    (∀ j i, ∑ c ∈ column col j, a c i = 1) → total a ≤ bound →
    (∃ c, 6 ≤ size a c) ∨ (∃ c, size a c = 5 ∧ incidences a c ≤ t)

include sz lin in
theorem classTransfer (S : Finset Ix) (x : Pt) {bound t : ℕ} (proof : ClassBound n bound t)
    (rows : S.card = n) (arr : arrayAt B S x) (few : edges2 B S ≤ bound) :
    ∃ y, 6 ≤ (cls B S y).card ∨
      ((cls B S y).card = 5 ∧ n - 5 - t ≤ (completeRows B S (cls B S y)).card) := by
  obtain ⟨avoid,col,width,cover⟩ := arr
  have count : (univ.erase x).card = 42 := by rw [card_erase_of_mem (mem_univ _),card_fin]
  let e := (equivFinOfCardEq count).symm
  let r := (equivFinOfCardEq rows).symm
  have small : total (tableOf B e r) ≤ bound := by
    rw [tableTotal B e r avoid sz lin]
    omega
  have h := proof (tableOf B e r) (tableBinary B e r)
    (rowOnes B e r avoid sz) (rowSparse B e r avoid lin) (fun c => col (e c).val)
    (columnWidth e col width) (columnCover B e r avoid col cover) small
  rcases h with ⟨c,hc⟩|⟨c,hc,inc⟩
  · rw [classSize] at hc
    exact ⟨(e c).val,.inl (by omega)⟩
  · rw [classSize] at hc
    rw [classIncidences B e r avoid sz lin] at inc
    have low := completeBound B (S := S) (cls B S (e c).val) (filter_subset _ _)
    have compare := le_trans low (Int.ofNat_le.mp inc)
    exact ⟨(e c).val,.inr ⟨by omega,by omega⟩⟩
end Packing43.Moments


namespace Packing43
open Finset

variable (B : Blocks) (S : Finset Ix) (x : Pt)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)

include size linear in
theorem highClass (rows : S.card = 23) (arr : arrayAt B S x) (few : edges2 B S ≤ 28) :
    ∃ y, keyClass B S y :=
  Moments.classTransfer B size linear S x (t := 8) Moments.classDichotomy28 rows arr few

include size linear in
theorem highClass22 (rows : S.card = 23) (arr : arrayAt B S x) (few : edges2 B S ≤ 22) :
    ∃ y, 6 ≤ (cls B S y).card ∨
      ((cls B S y).card = 5 ∧ 11 ≤ (completeRows B S (cls B S y)).card) :=
  Moments.classTransfer B size linear S x (t := 7) Moments.classDichotomy rows arr few

include size linear in
theorem highClass24 (rows : S.card = 24) (arr : arrayAt B S x) (few : edges2 B S ≤ 30) :
    ∃ y, 6 ≤ (cls B S y).card ∨
      ((cls B S y).card = 5 ∧ 12 ≤ (completeRows B S (cls B S y)).card) :=
  Moments.classTransfer B size linear S x (t := 7) Moments.classDichotomy24 rows arr few

#print axioms highClass
#print axioms highClass22
#print axioms highClass24


/- The six pencil blocks supply six columns.  The points missed by the
   pencil supply the seventh.  Each retained block uses at most one point
   in any group, hence exactly one by its size. -/
include size linear in
theorem columnsAtKept (x : Pt) (hx : x ∈ reg B) :
    (∀ i ∈ kept B x, x ∉ B i) ∧ ∃ col : Pt → Fin 7,
    (∀ c, (univ.filter fun z => z ≠ x ∧ col z = c).card = 6) ∧
    (∀ i ∈ kept B x, ∀ c, ((B i).filter fun z => col z = c).card = 1) ∧
    (∀ z : Pt, z ≠ x → col z ≠ Fin.last 6 → ∃ i ∈ pencil B x, z ∈ B i) ∧
    (∀ c : Fin 7, c ≠ Fin.last 6 → ∃ i ∈ pencil B x, ∀ z : Pt, z ≠ x → col z = c → z ∈ B i) := by
  have outside : ∀ i ∈ kept B x, x ∉ B i := by
    intro i hi hxi
    exact (mem_sdiff.mp (mem_filter.mp hi).1).2 (mem_filter.mpr ⟨mem_univ i,hxi⟩)
  have hx6 : (pencil B x).card = 6 := (mem_filter.mp hx).2
  have xn : x ∉ neighborhood B x := by
    intro h
    have hm := (mem_filter.mp h).2
    unfold missed at hm
    rw [inter_self,hx6] at hm
    omega
  have hc : (neighborhood B x).card = 6 := by
    have h := pencilCoverage B size linear x (by omega)
    omega
  have covered (y : Pt) (hy : y ∉ neighborhood B x) :
      ∃ i : ↥(pencil B x), y ∈ B i.val := by
    have hn : ¬ missed B x y := fun h => hy (mem_filter.mpr ⟨mem_univ y,h⟩)
    obtain ⟨i,hi⟩ := card_ne_zero.mp hn
    exact ⟨⟨i,(mem_inter.mp hi).1⟩,(mem_filter.mp (mem_inter.mp hi).2).2⟩
  let pick (y : Pt) (hy : y ∉ neighborhood B x) := Classical.choose (covered y hy)
  let e := equivFinOfCardEq hx6
  let col (y : Pt) : Fin 7 :=
    if hy : y ∈ neighborhood B x then Fin.last 6 else (e (pick y hy)).castSucc
  let source (c : Fin 6) := (e.symm c).val
  have source_mem (c : Fin 6) : source c ∈ pencil B x := (e.symm c).property
  have last (y : Pt) : col y = Fin.last 6 ↔ y ∈ neighborhood B x := by
    unfold col
    by_cases hy : y ∈ neighborhood B x
    · simp [hy]
    · rw [dite_eq_right hy]
      exact iff_of_false (Fin.castSucc_ne_last _) hy
  have hcol (y : Pt) (hy : y ≠ x) (c : Fin 6) :
      col y = c.castSucc ↔ y ∈ B (source c) := by
    by_cases hn : y ∈ neighborhood B x
    · rw [(last y).mpr hn]
      have no : y ∉ B (source c) := by
        intro h
        have hm : missed B x y := (mem_filter.mp hn).2
        have pos : 0 < (pencil B x ∩ pencil B y).card := card_pos.mpr
          ⟨source c,mem_inter.mpr ⟨source_mem c,mem_filter.mpr ⟨mem_univ _,h⟩⟩⟩
        exact (Nat.ne_of_gt pos) hm
      exact iff_of_false (Ne.symm (Fin.castSucc_ne_last c)) no
    · have py : y ∈ B (pick y hn).val := Classical.choose_spec (covered y hn)
      unfold col
      rw [dite_eq_right hn,Fin.castSucc_inj]
      constructor
      · intro h
        subst c
        unfold source
        rw [Equiv.symm_apply_apply]
        exact py
      · intro hym
        have key : (pick y hn).val = source c :=
          card_le_one.mp (dualLinear B linear x y hy.symm)
            _ (mem_inter.mpr ⟨(pick y hn).property,mem_filter.mpr ⟨mem_univ _,py⟩⟩)
            _ (mem_inter.mpr ⟨source_mem c,mem_filter.mpr ⟨mem_univ _,hym⟩⟩)
        have h : pick y hn = e.symm c := Subtype.ext key
        rw [h,Equiv.apply_symm_apply]
  refine ⟨outside,col,?_,?_,?_,?_⟩
  · intro c
    refine Fin.lastCases ?_ (fun j => ?_) c
    · have hf : (univ.filter fun y => y ≠ x ∧ col y = Fin.last 6) = neighborhood B x := by
        ext y
        rw [mem_filter,last,and_iff_right (mem_univ _)]
        exact ⟨fun h => h.2,fun h => ⟨fun eq => xn (eq ▸ h),h⟩⟩
      rw [hf,hc]
    · have hf : (univ.filter fun y => y ≠ x ∧ col y = j.castSucc) = (B (source j)).erase x := by
        ext y
        rw [mem_filter,mem_erase,and_iff_right (mem_univ _)]
        exact and_congr_right fun hy => hcol y hy j
      rw [hf,card_erase_of_mem (mem_filter.mp (source_mem j)).2,size]
  · intro i hi
    have bound (c : Fin 7) (_ : c ∈ univ) :
        ((B i).filter fun y => col y = c).card ≤ 1 := by
      refine Fin.lastCases ?_ (fun j => ?_) c
      · have hf : ((B i).filter fun y => col y = Fin.last 6) = neighborhood B x ∩ B i := by
          ext y
          rw [mem_filter,last,mem_inter,and_comm]
        rw [hf]
        have hz : j B x i = 0 := (mem_filter.mp hi).2
        unfold j at hz
        omega
      · have ne : i ≠ source j := by
          intro h
          subst i
          exact outside _ hi (mem_filter.mp (source_mem j)).2
        refine le_trans (card_le_card ?_) (linear i (source j) ne)
        intro y hy
        obtain ⟨hy,hcy⟩ := mem_filter.mp hy
        exact mem_inter.mpr ⟨hy,(hcol y (fun eq => outside _ hi (eq ▸ hy)) j).mp hcy⟩
    have hall := (sum_eq_sum_iff_of_le bound).mp (by
      rw [sum_card_fiberwise_eq_card_filter]
      simp [size])
    exact fun c => hall c (mem_univ _)

  · intro z _ ne
    obtain ⟨i, hi⟩ := covered z (fun hm => ne ((last z).mpr hm))
    exact ⟨i.val, i.property, hi⟩
  · intro c
    refine Fin.lastCases ?_ (fun t => ?_) c
    · exact fun h => False.elim (h rfl)
    · exact fun _ => ⟨source t, source_mem t, fun z hz => (hcol z hz t).mp⟩

include size linear in
theorem arrayAtKept (x : Pt) (hx : x ∈ reg B) : arrayAt B (kept B x) x := by
  obtain ⟨outside,col,width,cover,_⟩ := columnsAtKept B size linear x hx
  exact ⟨outside,col,width,cover⟩

theorem arrayAtSubset {T : Finset Ix} (arr : arrayAt B T x) (sub : S ⊆ T) : arrayAt B S x := by
  obtain ⟨avoid,col,width,cover⟩ := arr
  exact ⟨fun i hi => avoid i (sub hi),col,width,fun i hi => cover i (sub hi)⟩

#print axioms arrayAtKept
end Packing43

