import Base

/- Jasonodomjr2 with ChatGPT.
   Local geometry of a regular point on 43 points. A short second-moment
   argument proves that at least 21 blocks meet every pencil block.
   No array search or upper bound on the number retained is needed here. -/
namespace Packing43
open Finset

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
  (few : (exc B).card ≤ 2)
  (noFour : noQuad B)

private theorem localTranspose (S T : Finset (Fin 43)) :
    (∑ y ∈ S, (T.filter (missed B y)).card) =
      ∑ z ∈ T, (S.filter (missed B z)).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  exact if_congr ⟨missSym B y z, missSym B z y⟩ rfl rfl

/- In a regular point's neighborhood N, its regular subset A induces a
matching. Every vertex of N meets at most two members of A in the missed
graph. If greater than two, they would form a triangle and, with x,
a four-clique. -/
include size linear degree noFour in
theorem regularMatching (x : Fin 43) (hx : x ∈ reg B) (y : Fin 43)
    (hy : y ∈ reg B ∩ neighborhood B x) :
    ((reg B ∩ neighborhood B x).filter (missed B y)).card ≤ 1 := by
  obtain ⟨yr, yn⟩ := mem_inter.mp hy
  have xy := (mem_filter.mp yn).2
  have ne : x ≠ y := fun e => missIrr B degree x (e.symm ▸ xy)
  apply card_le_one.mpr
  intro z hz w hw
  obtain ⟨zm, yz⟩ := mem_filter.mp hz
  obtain ⟨wm, yw⟩ := mem_filter.mp hw
  obtain ⟨zr, zn⟩ := mem_inter.mp zm
  obtain ⟨wr, wn⟩ := mem_inter.mp wm
  have xz := (mem_filter.mp zn).2
  have xw := (mem_filter.mp wn).2
  by_contra zw
  exact noFour x hx y yr z zr w wr xy xz xw yz yw
    (commonMiss B size linear z zr w wr zw x y ne xz xw yz yw)

include size linear degree noFour in
theorem regularNeighbors (x : Fin 43) (hx : x ∈ reg B) (y : Fin 43)
    (hy : y ∈ neighborhood B x) :
    ((reg B ∩ neighborhood B x).filter (missed B y)).card ≤ 2 := by
  let A := reg B ∩ neighborhood B x
  let S := A.filter (missed B y)
  have xy := (mem_filter.mp hy).2
  have ne : x ≠ y := fun e => missIrr B degree x (e.symm ▸ xy)
  change S.card ≤ 2
  by_cases pos : S.Nonempty
  · obtain ⟨z,hz⟩ := pos
    obtain ⟨zm, yz⟩ := mem_filter.mp hz
    obtain ⟨zr, zn⟩ := mem_inter.mp zm
    have xz := (mem_filter.mp zn).2
    have sub : S.erase z ⊆ A.filter (missed B z) := by
      intro w hw
      obtain ⟨wz,ws⟩ := mem_erase.mp hw
      obtain ⟨wm,yw⟩ := mem_filter.mp ws
      obtain ⟨wr,wn⟩ := mem_inter.mp wm
      have xw := (mem_filter.mp wn).2
      exact mem_filter.mpr ⟨wm,
        commonMiss B size linear z zr w wr wz.symm x y ne xz xw yz yw⟩
    have count := (card_le_card sub).trans
      (regularMatching B size linear degree noFour x hx z zm)
    rw [card_erase_of_mem hz] at count
    omega
  · rw [not_nonempty_iff_eq_empty.mp pos]
    simp

include size linear degree noFour in
theorem localWeightUpper (x : Fin 43) (hx : x ∈ reg B) :
    let N := neighborhood B x
    let A := reg B ∩ N
    let L := N \ A
    (∑ y ∈ N, (N.filter (missed B y)).card) ≤
      A.card + 4 * L.card + L.card * (L.card - 1) := by
  intro N A L
  have sub : A ⊆ N := inter_subset_right
  have cover : L ∪ A = N := sdiff_union_of_subset sub
  have separate : Disjoint L A := sdiff_disjoint
  have split (S : Finset (Fin 43)) :
      (∑ y ∈ S, (N.filter (missed B y)).card) ≤
      (∑ y ∈ S, (L.filter (missed B y)).card) +
        ∑ y ∈ S, (A.filter (missed B y)).card := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have h := card_union_le (L.filter (missed B y)) (A.filter (missed B y))
    rw [← filter_union, cover] at h
    exact h
  have aa : (∑ y ∈ A, (A.filter (missed B y)).card) ≤ A.card := by
    have := sum_le_card_nsmul A (fun y => (A.filter (missed B y)).card) 1
      (regularMatching B size linear degree noFour x hx)
    simpa using this
  have la : (∑ y ∈ L, (A.filter (missed B y)).card) ≤ L.card * 2 := by
    have := sum_le_card_nsmul L (fun y => (A.filter (missed B y)).card) 2
      (fun y hy => regularNeighbors B size linear degree noFour x hx y (mem_sdiff.mp hy).1)
    simpa using this
  have ll : (∑ y ∈ L, (L.filter (missed B y)).card) ≤ L.card * (L.card-1) := by
    have bound (y : Fin 43) (hy : y ∈ L) : (L.filter (missed B y)).card ≤ L.card-1 := by
      have sub' : L.filter (missed B y) ⊆ L.erase y := by
        intro z hz
        obtain ⟨zl,yz⟩ := mem_filter.mp hz
        exact mem_erase.mpr ⟨fun e => missIrr B degree y (e ▸ yz), zl⟩
      simpa [card_erase_of_mem hy] using card_le_card sub'
    simpa using sum_le_card_nsmul L (fun y => (L.filter (missed B y)).card) _ bound
  have partA := split A
  rw [localTranspose B A L] at partA
  have partL := split L
  have eq := sum_union (f := fun y => (N.filter (missed B y)).card) separate
  rw [cover] at eq
  omega


/- A block meeting the missed set in t points is disjoint from at least t−1
members of the pencil. Counting directly here needs only an inequality. -/
include size linear in
private theorem localDisjoint (x : Pt) (hx : x ∈ reg B) (k : Ix) :
    (neighborhood B x ∩ B k).card ≤ disjointCount B k + 1 := by
  by_cases hk : x ∈ B k
  · rw [onPencil B x k hk]
    exact Nat.zero_le _
  have t := pencilCount B linear x hx (B k)
  rw [filterMiss, inter_comm (B k) (neighborhood B x), ite_eq_right hk, size] at t
  have eq : (∑ _i ∈ pencil B x, (1 : ℕ)) ≤ ∑ i ∈ pencil B x,
      ((B k ∩ B i).card + if (B k ∩ B i).card = 0 then 1 else 0) := by
    refine sum_le_sum fun i _ => ?_
    split <;> omega
  rw [sum_add_distrib, ← card_filter] at eq
  have px : (pencil B x).card = 6 := (mem_filter.mp hx).2
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, px] at eq
  have le : ((pencil B x).filter fun i => (B k ∩ B i).card = 0).card ≤ disjointCount B k := by
    apply card_le_card
    exact fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  omega

include size linear degree in
theorem localMoments (x : Pt) (hx : x ∈ reg B) :
    let N := neighborhood B x
    let c := fun i => (N ∩ B i).card
    ((∑ i, c i) + (exc B ∩ N).card = 30 + (reg B ∩ N).card) ∧
    ((∑ i, c i * c i) + (∑ y ∈ N, (N.filter (missed B y)).card) = 30 + ∑ i, c i) := by
  intro N c
  have six : N.card = 6 := sizeSix B size linear x hx
  have count : (∑ i, c i) = ∑ y ∈ N, (pencil B y).card := by
    have eq := weightedIncidences N univ B (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at eq
    exact eq.symm
  constructor
  · rw [count, degreeEquation B degree N, six]
  have total : (∑ y ∈ N, ((∑ i ∈ pencil B y, c i) +
      (N.filter (missed B y)).card + 1)) = ∑ y ∈ N, (N.card + (pencil B y).card) := by
    refine sum_congr rfl fun y hy => ?_
    simpa only [missIrr B degree y, ite_false, add_zero] using localIncidences B linear N y hy
  have double : (∑ y ∈ N, ∑ i ∈ pencil B y, c i) = ∑ i, c i * c i :=
    weightedIncidences N univ B c
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, double, ← count] at total
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, six] at total
  omega

include size linear in
theorem firstMomentBound (x : Pt) (hx : x ∈ reg B) :
    let c := fun i => (neighborhood B x ∩ B i).card
    54 + 2 * (univ.filter fun i => 4 ≤ c i).card ≤ (∑ i, c i) + (kept B x).card := by
  intro c
  have px : (pencil B x).card = 6 := (mem_filter.mp hx).2
  have bound : (∑ i, (2 + if 4 ≤ c i then 2 else 0)) ≤ ∑ i,
      (c i + (if i ∈ pencil B x then 2 else 0) + if i ∈ kept B x then 1 else 0) := by
    refine sum_le_sum fun i _ => ?_
    by_cases onP : i ∈ pencil B x
    · have z : c i = 0 := onPencil B x i (mem_filter.mp onP).2
      simp [onP,z]
    have lo : 1 ≤ c i := offPencil B size linear x hx i (by simpa [pencil] using onP)
    by_cases one : c i = 1
    · have kp : i ∈ kept B x :=
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,onP⟩, by change c i - 1 = 0; omega⟩
      simp [one,kp,onP]
    · split <;> split <;> omega
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter,
      sum_ite_mem _ _ (fun _ => 2), sum_ite_mem _ _ (fun _ => 1)] at bound
  simp only [sum_const, univ_inter, card_fin, nsmul_eq_mul, Nat.cast_id, px] at bound
  omega


/- A pencil retaining at most twenty rows would need at least four regular
neighbors. A block meeting four missed points would even force all six
regular, contradicting the degree balance on that block. -/
include size linear degree few in
theorem shortPencil (x : Pt) (hx : x ∈ reg B) (short : (kept B x).card ≤ 20) :
    4 ≤ (reg B ∩ neighborhood B x).card ∧
    (∀ i, (neighborhood B x ∩ B i).card ≤ 3) := by
  let N := neighborhood B x
  let c := fun i => (N ∩ B i).card
  have six : N.card = 6 := sizeSix B size linear x hx
  have deg : (∑ i, c i) + (exc B ∩ N).card = 30 + (reg B ∩ N).card :=
    (localMoments B size linear degree x hx).1
  have t : 54 + 2 * (univ.filter fun i => 4 ≤ c i).card ≤ (∑ i, c i) + (kept B x).card :=
    firstMomentBound B size linear x hx
  constructor
  · change 4 ≤ (reg B ∩ N).card
    omega
  intro k
  change c k ≤ 3
  by_contra bad
  have pos : 0 < (univ.filter fun i => 4 ≤ c i).card :=
    card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  have sub : N ⊆ reg B := by
    have e : reg B ∩ N = N := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact fun y hy => (mem_inter.mp (e.symm ▸ hy : y ∈ reg B ∩ N)).1
  have ri : c k ≤ (reg B ∩ B k).card := card_le_card (inter_subset_inter sub (Subset.refl _))
  have gi : c k ≤ disjointCount B k + 1 := localDisjoint B size linear x hx k
  have z : (exc B ∩ B k).card ≤ (exc B).card := card_le_card inter_subset_left
  have balance := blockBalance B size linear degree k
  omega

include size linear degree few in
theorem shortWeight (x : Pt) (hx : x ∈ reg B) (short : (kept B x).card ≤ 20) :
    let N := neighborhood B x
    32 + 4 * (exc B ∩ N).card ≤
      (∑ y ∈ N, (N.filter (missed B y)).card) + 4 * (reg B ∩ N).card := by
  intro N
  let c := fun i => (N ∩ B i).card
  have px : (pencil B x).card = 6 := (mem_filter.mp hx).2
  have small : ∀ i, c i ≤ 3 := (shortPencil B size linear degree few x hx short).2
  have bound : (∑ i, (c i * c i + 6)) ≤ ∑ i,
      (5*c i + (if i ∈ pencil B x then 6 else 0) + if i ∈ kept B x then 2 else 0) := by
    refine sum_le_sum fun i _ => ?_
    by_cases onP : i ∈ pencil B x
    · have z : c i = 0 := onPencil B x i (mem_filter.mp onP).2
      simp [onP,z]
    have lo : 1 ≤ c i := offPencil B size linear x hx i (by simpa [pencil] using onP)
    by_cases one : c i = 1
    · have kp : i ∈ kept B x :=
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,onP⟩, by change c i - 1 = 0; omega⟩
      simp [one,kp,onP]
    · have := small i
      have cases : c i = 2 ∨ c i = 3 := by omega
      rcases cases with e | e <;> simp [e,onP]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
      sum_ite_mem _ _ (fun _ => 6), sum_ite_mem _ _ (fun _ => 2)] at bound
  simp only [sum_const, univ_inter, card_fin, nsmul_eq_mul, Nat.cast_id, px] at bound
  have deg : (∑ i, c i) + (exc B ∩ N).card = 30 + (reg B ∩ N).card :=
    (localMoments B size linear degree x hx).1
  have sq : (∑ i, c i * c i) + (∑ y ∈ N, (N.filter (missed B y)).card) = 30 + ∑ i, c i :=
    (localMoments B size linear degree x hx).2
  omega

include size linear degree few noFour in
theorem keptLower (x : Pt) (hx : x ∈ reg B) : 21 ≤ (kept B x).card := by
  by_contra bad
  have short : (kept B x).card ≤ 20 := by omega
  let N := neighborhood B x
  let A := reg B ∩ N
  let L := N \ A
  have six : N.card = 6 := sizeSix B size linear x hx
  have large : 4 ≤ A.card := (shortPencil B size linear degree few x hx short).1
  have lo : 32 + 4 * (exc B ∩ N).card ≤
      (∑ y ∈ N, (N.filter (missed B y)).card) + 4 * A.card :=
    shortWeight B size linear degree few x hx short
  have up : (∑ y ∈ N, (N.filter (missed B y)).card) ≤
      A.card + 4 * L.card + L.card * (L.card - 1) :=
    localWeightUpper B size linear degree noFour x hx
  have total : L.card + A.card = N.card := card_sdiff_add_card_eq_card (show A ⊆ N from inter_subset_right)
  have cases : L.card = 0 ∨ L.card = 1 ∨ L.card = 2 := by omega
  rcases cases with e | e | e <;> rw [e] at up <;> omega

end Packing43
#print axioms Packing43.keptLower

