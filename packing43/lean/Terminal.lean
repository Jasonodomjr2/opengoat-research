import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/- Jasonodomjr2 with ChatGPT.
   Terminal counting argument for linear packings on 43 points.
   The inputs encode the structural conclusions prior to the final count.
   No computational search is assumed to be kernel-verified here. -/
namespace Packing43
open Finset

/-- Count the same weighted incidences first by points, then by blocks. -/
theorem weightedIncidences {α ι : Type*} [DecidableEq α]
    (P : Finset α) (I : Finset ι) (B : ι → Finset α) (w : ι → ℕ) :
    (∑ x ∈ P, ∑ i ∈ I with x ∈ B i, w i) =
      ∑ i ∈ I, (P ∩ B i).card * w i := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_ite_mem P (B i) (fun _ => w i), sum_const, nsmul_eq_mul, Nat.cast_id]

/-- A partition into triples implies an exact cardinality equation. -/
theorem triangleCount {α : Type*} [DecidableEq α]
    (P : Finset α) (T : Finset (Finset α))
    (triples : ∀ t ∈ T, t ⊆ P ∧ t.card = 3)
    (partition : ∀ x ∈ P, (T.filter fun t => x ∈ t).card = 1) :
    P.card = T.card * 3 := by
  calc
    P.card = ∑ _x ∈ P, (1 : ℕ) := by simp
    _ = ∑ x ∈ P, ∑ t ∈ T with x ∈ t, (1 : ℕ) := by
      refine sum_congr rfl ?_
      intro x hx
      simp [partition x hx]
    _ = ∑ t ∈ T, (P ∩ t).card * 1 :=
      weightedIncidences P T (fun t => t) (fun _ => 1)
    _ = ∑ _t ∈ T, (3 : ℕ) := by
      refine sum_congr rfl ?_
      intro t ht
      rw [inter_eq_right.mpr (triples t ht).1, (triples t ht).2, mul_one]
    _ = T.card * 3 := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]

/-- Each block with r regular and z exceptional points has disjointness
degree g. The inequality is the natural-number form of (g-z)(g-1) ≥ 0. -/
theorem terminalBlockInequality (r g z : ℕ) (hz : z ≤ 2) (h : r + g = 4 + z) :
    r * g ≤ 3 * g + z := by
  by_cases hr : r ≤ 3
  · exact (Nat.mul_le_mul_right g hr).trans (Nat.le_add_right _ _)
  have cases : g = 0 ∨ g = 1 ∨ g = 2 := by omega
  rcases cases with h0 | h1 | h2
  · simp [h0]
  · rw [h1, mul_one, mul_one]
    omega
  · rw [h2, Nat.mul_two, Nat.mul_two]
    omega

/-- Abstract terminal obstruction. P contains the regular points and
T is the family of triangles on P. B gives block incidences, g denotes
disjointness degrees, and z counts exceptional points on each block.
The weighted sum is derived here directly from the pencil hypothesis. -/
theorem terminalCount {α : Type*} [DecidableEq α]
    (D : ℕ) (P : Finset α) (T : Finset (Finset α))
    (B : Fin 33 → Finset α) (g z : Fin 33 → ℕ)
    (deficit : D ≤ 2) (regular : P.card = 16 + D)
    (triples : ∀ t ∈ T, t ⊆ P ∧ t.card = 3)
    (partition : ∀ x ∈ P, (T.filter fun t => x ∈ t).card = 1)
    (pencils : ∀ x ∈ P, (∑ i : Fin 33 with x ∈ B i, g i) = 6)
    (balance : ∀ i, (P ∩ B i).card + g i = 4 + z i)
    (small : ∀ i, z i ≤ D) (totalZ : (∑ i, z i) = 4 * D)
    (totalG : (∑ i, g i) = 36 - 2 * D) : False := by
  have count := triangleCount P T triples partition
  have D2 : D = 2 := by omega
  have weighted : P.card * 6 = ∑ i, (P ∩ B i).card * g i := by
    rw [← weightedIncidences P univ B g]
    calc
      P.card * 6 = ∑ _x ∈ P, (6 : ℕ) := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
      _ = _ := sum_congr rfl fun x hx => (pencils x hx).symm
  have upper : (∑ i, (P ∩ B i).card * g i) ≤ 3 * (∑ i, g i) + ∑ i, z i := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ =>
      terminalBlockInequality _ _ _ ((small i).trans deficit) (balance i)
  rw [← weighted, totalG, totalZ] at upper
  omega

/-- Unweighted counts for points of a fixed degree. -/
theorem constantDegreeIncidences {α : Type*} [DecidableEq α]
    (P : Finset α) (B : Fin 33 → Finset α) (d : ℕ)
    (degree : ∀ x ∈ P, (univ.filter fun i => x ∈ B i).card = d) :
    (∑ i, (P ∩ B i).card) = P.card * d := by
  have hc := weightedIncidences P univ B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at hc
  rw [← hc]
  calc
    _ = ∑ _x ∈ P, d := sum_congr rfl degree
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]

/-- The terminal obstruction from incidence data. P and Z are the regular
and exceptional points. All three totals are derived by summation. -/
theorem terminalIncidence {α : Type*} [DecidableEq α]
    (P Z : Finset α) (T : Finset (Finset α))
    (B : Fin 33 → Finset α) (g : Fin 33 → ℕ)
    (deficit : Z.card ≤ 2) (regular : P.card = 16 + Z.card)
    (triples : ∀ t ∈ T, t ⊆ P ∧ t.card = 3)
    (partition : ∀ x ∈ P, (T.filter fun t => x ∈ t).card = 1)
    (degreeP : ∀ x ∈ P, (univ.filter fun i => x ∈ B i).card = 6)
    (degreeZ : ∀ x ∈ Z, (univ.filter fun i => x ∈ B i).card = 4)
    (pencils : ∀ x ∈ P, (∑ i : Fin 33 with x ∈ B i, g i) = 6)
    (balance : ∀ i, (P ∩ B i).card + g i = 4 + (Z ∩ B i).card) : False := by
  have totalP := constantDegreeIncidences P B 6 degreeP
  have totalZ := constantDegreeIncidences Z B 4 degreeZ
  have hsum : (∑ i, ((P ∩ B i).card + g i)) = ∑ i, (4 + (Z ∩ B i).card) :=
    sum_congr rfl fun i _ => balance i
  rw [sum_add_distrib, sum_add_distrib, totalP, totalZ, sum_const, card_fin,
    nsmul_eq_mul, Nat.cast_id] at hsum
  exact terminalCount Z.card P T B g (fun i => (Z ∩ B i).card)
    deficit regular triples partition pencils balance
    (fun _ => card_le_card inter_subset_left)
    (totalZ.trans (Nat.mul_comm _ _)) (by omega)

end Packing43
#print axioms Packing43.terminalCount
#print axioms Packing43.terminalIncidence

/- Jasonodomjr2 with ChatGPT.
   The regular points form a graph for the missed-pair relation. We prove
   the triangle partition from conditions on the induced neighborhoods. -/
namespace Packing43
open Finset

/-- In a matching on three vertices every edge has the same two ends. -/
private theorem matchingEnd (N : Finset (Fin 43)) (miss : Fin 43 → Fin 43 → Prop)
    (irr : ∀ x, ¬ miss x x) (symm : ∀ x y, miss x y → miss y x)
    (degree : N.card = 3)
    (matching : ∀ y ∈ N, ∀ z ∈ N, ∀ w ∈ N, miss y z → miss y w → z = w)
    {a b c d : Fin 43} (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N) (hd : d ∈ N)
    (ab : miss a b) (cd : miss c d) : c = a ∨ c = b := by
  by_cases ca : c = a
  · exact Or.inl ca
  by_cases cb : c = b
  · exact Or.inr cb
  have neq : ∀ x y, miss x y → x ≠ y := by
    intro x y h eq
    subst y
    exact irr x h
  have ad : a ≠ d := by
    intro eq
    subst d
    exact cb (matching a ha c hc b hb (symm c a cd) ab)
  have bd : b ≠ d := by
    intro eq
    subst d
    exact ca (matching b hb c hc a ha (symm c b cd) (symm a b ab))
  have hsub : ({a,b,c,d} : Finset (Fin 43)) ⊆ N :=
    insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
  have four : ({a,b,c,d} : Finset (Fin 43)).card = 4 := by
    rw [card_insert_of_notMem (by simp [neq _ _ ab, Ne.symm ca, ad]),
        card_insert_of_notMem (by simp [Ne.symm cb, bd]),
        card_insert_of_notMem (by simp [neq _ _ cd]), card_singleton]
  have := card_le_card hsub
  omega

/-- Each three-point neighborhood has an edge and induces a matching.
The distinct triangles partition the regular points into triples. -/
theorem partitionFromMatching
    (P : Finset (Fin 43)) (miss : Fin 43 → Fin 43 → Prop) [DecidableRel miss]
    (irr : ∀ x, ¬ miss x x) (symm : ∀ x y, miss x y → miss y x)
    (degree : ∀ x ∈ P, (P.filter (miss x)).card = 3)
    (edge : ∀ x ∈ P, ∃ y ∈ P.filter (miss x), ∃ z ∈ P.filter (miss x), miss y z)
    (matching : ∀ x ∈ P, ∀ y ∈ P.filter (miss x), ∀ z ∈ P.filter (miss x),
      ∀ w ∈ P.filter (miss x), miss y z → miss y w → z = w) :
    ∃ T : Finset (Finset (Fin 43)), (∀ t ∈ T, t ⊆ P ∧ t.card = 3) ∧
      (∀ x ∈ P, (T.filter fun t => x ∈ t).card = 1) := by
  classical
  let T := P.powerset.filter fun t => t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → miss a b
  have spec (t : Finset (Fin 43)) : t ∈ T ↔
      t ⊆ P ∧ t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → miss a b := by
    simp only [T, mem_filter, mem_powerset]
  refine ⟨T, ?_, ?_⟩
  · intro t ht
    exact ⟨((spec t).mp ht).1, ((spec t).mp ht).2.1⟩
  intro x hx
  obtain ⟨y,hy,z,hz,yz⟩ := edge x hx
  obtain ⟨yp,xy⟩ := mem_filter.mp hy
  obtain ⟨zp,xz⟩ := mem_filter.mp hz
  have neq : ∀ a b, miss a b → a ≠ b := by
    intro a b h eq
    subst b
    exact irr a h
  have sz : ({x,y,z} : Finset (Fin 43)).card = 3 := by
    rw [card_insert_of_notMem (by simp [neq _ _ xy, neq _ _ xz]),
        card_insert_of_notMem (by simp [neq _ _ yz]), card_singleton]
  apply card_eq_one.mpr
  refine ⟨{x,y,z}, eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · refine mem_filter.mpr ⟨(spec _).mpr ⟨?_,sz,?_⟩, by simp⟩
    · exact insert_subset hx (insert_subset yp (singleton_subset_iff.mpr zp))
    · intro a ha b hb hne
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact xy
      · exact xz
      · exact symm _ _ xy
      · exact (hne rfl).elim
      · exact yz
      · exact symm _ _ xz
      · exact symm _ _ yz
      · exact (hne rfl).elim
  · intro t ht
    obtain ⟨htT,xt⟩ := mem_filter.mp ht
    obtain ⟨sub,size,paired⟩ := (spec t).mp htT
    refine eq_of_subset_of_card_le ?_ (by rw [sz,size])
    intro a ha
    by_cases ax : a = x
    · exact mem_insert.mpr (Or.inl ax)
    have pairSmall : ({x,a} : Finset (Fin 43)).card < t.card := by
      rw [size]
      exact Nat.lt_succ_of_le card_le_two
    obtain ⟨b,hb,hne⟩ := exists_mem_notMem_of_card_lt_card pairSmall
    have xb : x ≠ b := fun he => hne (by simp [he])
    have ab : a ≠ b := fun he => hne (by simp [he])
    have an : a ∈ P.filter (miss x) :=
      mem_filter.mpr ⟨sub ha, paired x xt a ha (Ne.symm ax)⟩
    have bn : b ∈ P.filter (miss x) :=
      mem_filter.mpr ⟨sub hb, paired x xt b hb xb⟩
    have e := matchingEnd _ miss irr symm (degree x hx) (matching x hx)
      hy hz an bn yz (paired a ha b hb ab)
    simp only [mem_insert, mem_singleton]
    exact Or.inr e

end Packing43
#print axioms Packing43.partitionFromMatching

/- Jasonodomjr2 with ChatGPT.
   How six missed points force the regular neighbors to contain an edge.
   The input weight counts both orientations of each edge. -/
namespace Packing43
open Finset

/-- Reverse a sum of adjacency counts across two finite vertex sets. -/
private theorem missTranspose (U V : Finset (Fin 43))
    (miss : Fin 43 → Fin 43 → Prop) [DecidableRel miss]
    (symm : ∀ x y, miss x y → miss y x) :
    (∑ y ∈ U, (V.filter (miss y)).card) = ∑ z ∈ V, (U.filter (miss z)).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  exact if_congr ⟨symm y z, symm z y⟩ rfl rfl

/-- For each regular x, exactly three of the six points it misses are
regular. Their induced graph has an edge and is a matching. The common
neighbor and four-clique hypotheses are stated separately. -/
theorem localConstraints
    (P : Finset (Fin 43)) (miss : Fin 43 → Fin 43 → Prop) [DecidableRel miss]
    (irr : ∀ x, ¬ miss x x) (symm : ∀ x y, miss x y → miss y x)
    (degree : ∀ x ∈ P, (P.filter (miss x)).card = 3)
    (size : ∀ x ∈ P, (univ.filter (miss x)).card = 6)
    (weight : ∀ x ∈ P, 18 ≤ ∑ y ∈ univ.filter (miss x),
      ((univ.filter (miss x)).filter (miss y)).card)
    (common : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ∀ x y, x ≠ y →
      miss x a → miss x b → miss y a → miss y b → miss a b)
    (noFour : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, ∀ w ∈ P,
      miss x y → miss x z → miss x w → miss y z → miss y w → miss z w → False) :
    (∀ x ∈ P, ∃ y ∈ P.filter (miss x), ∃ z ∈ P.filter (miss x), miss y z) ∧
    (∀ x ∈ P, ∀ y ∈ P.filter (miss x), ∀ z ∈ P.filter (miss x),
      ∀ w ∈ P.filter (miss x), miss y z → miss y w → z = w) := by
  constructor
  · intro x hx
    by_contra noedge
    let N := univ.filter (miss x)
    let S := P.filter (miss x)
    let L := N \ S
    have sub : S ⊆ N := by
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
    have nsize : N.card = 6 := size x hx
    have lsize : L.card = 3 := by
      rw [show L = N \ S from rfl, card_sdiff_of_subset sub, nsize, degree x hx]
    -- With no edge in S, nobody in N can see two members of S.
    have one : ∀ y ∈ N, (S.filter (miss y)).card ≤ 1 := by
      intro y hy
      have xy : x ≠ y := by
        intro he
        subst y
        exact irr x (mem_filter.mp hy).2
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨as',ya⟩ := mem_filter.mp ha
      obtain ⟨bs',yb⟩ := mem_filter.mp hb
      obtain ⟨ap,xa⟩ := mem_filter.mp as'
      obtain ⟨bp,xb⟩ := mem_filter.mp bs'
      by_contra ab
      exact noedge ⟨a,as',b,bs', common a ap b bp ab x y xy xa xb ya yb⟩
    have split (y : Fin 43) : (N.filter (miss y)).card ≤
        (L.filter (miss y)).card + (S.filter (miss y)).card := by
      have e : L ∪ S = N := sdiff_union_of_subset sub
      have h := card_union_le (L.filter (miss y)) (S.filter (miss y))
      rw [← filter_union, e] at h
      exact h
    -- A member of L can see only two others in L and at most one in S.
    have three : ∀ y ∈ L, (N.filter (miss y)).card ≤ 3 := by
      intro y hy
      have hs : L.filter (miss y) ⊆ L.erase y := by
        intro a ha
        obtain ⟨al,ya⟩ := mem_filter.mp ha
        exact mem_erase.mpr ⟨fun e => irr y (e ▸ ya), al⟩
      have h := card_le_card hs
      rw [card_erase_of_mem hy, lsize] at h
      have := one y (mem_sdiff.mp hy).1
      have := split y
      omega
    have small := sum_le_card_nsmul N (fun y => (S.filter (miss y)).card) 1 one
    have low := sum_le_card_nsmul L (fun y => (N.filter (miss y)).card) 3 three
    rw [nsize, nsmul_eq_mul, Nat.cast_id] at small
    rw [lsize, nsmul_eq_mul, Nat.cast_id] at low
    have total : (∑ y ∈ N, (N.filter (miss y)).card) ≤
        ∑ y ∈ N, ((L.filter (miss y)).card + (S.filter (miss y)).card) :=
      sum_le_sum fun y _ => split y
    rw [sum_add_distrib, missTranspose N L miss symm] at total
    have heavy : 18 ≤ ∑ y ∈ N, (N.filter (miss y)).card := weight x hx
    omega
  · intro x hx y hy z hz w hw yz yw
    obtain ⟨yp,xy⟩ := mem_filter.mp hy
    obtain ⟨zp,xz⟩ := mem_filter.mp hz
    obtain ⟨wp,xw⟩ := mem_filter.mp hw
    have ne : x ≠ y := fun e => irr x (e.symm ▸ xy)
    by_contra zw
    exact noFour x hx y yp z zp w wp xy xz xw yz yw
      (common z zp w wp zw x y ne xz xw yz yw)

end Packing43
#print axioms Packing43.localConstraints

namespace Packing43
open Finset

abbrev Blocks := Fin 33 → Finset (Fin 43)
def pencil (B : Blocks) (x : Fin 43) := univ.filter (fun i => x ∈ B i)
def reg (B : Blocks) := univ.filter (fun x => (pencil B x).card = 6)
def exc (B : Blocks) := univ.filter (fun x => (pencil B x).card = 4)
def disjointCount (B : Blocks) (i : Fin 33) :=
  (univ.filter fun j => (B i ∩ B j).card = 0).card
def missed (B : Blocks) (x y : Fin 43) : Prop := (pencil B x ∩ pencil B y).card = 0
instance (B : Blocks) : DecidableRel (missed B) := fun _ _ => Nat.decEq _ _

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (degree : ∀ x, 4 ≤ (pencil B x).card ∧ (pencil B x).card ≤ 6)

include degree in
theorem degreeEquation (S : Finset (Fin 43)) :
    (∑ x ∈ S, (pencil B x).card) + (exc B ∩ S).card =
    5 * S.card + (reg B ∩ S).card := by
  have eq : (∑ x ∈ S, ((pencil B x).card + if x ∈ exc B then 1 else 0)) =
      ∑ x ∈ S, (5 + if x ∈ reg B then 1 else 0) := by
    refine sum_congr rfl ?_
    intro x _
    have := degree x
    simp only [exc, reg, mem_filter, mem_univ, true_and]
    split <;> split <;> omega
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem S (exc B) (fun _ => 1),
    sum_ite_mem S (reg B) (fun _ => 1), inter_comm S (exc B), inter_comm S (reg B)] at eq
  simpa [Nat.mul_comm] using eq

include size degree in
theorem regularCount : (reg B).card = 16 + (exc B).card := by
  have h := weightedIncidences (univ : Finset (Fin 43)) univ B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, univ_inter, size,
    card_fin] at h
  have c := degreeEquation B degree univ
  rw [inter_univ, inter_univ, card_fin] at c
  unfold pencil at c
  omega

include size linear degree in
theorem blockBalance (i : Fin 33) :
    (reg B ∩ B i).card + disjointCount B i = 4 + (exc B ∩ B i).card := by
  have h := weightedIncidences (B i) univ B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h
  have c := degreeEquation B degree (B i)
  unfold pencil at c
  rw [h, size] at c
  have totals : (∑ j : Fin 33, ((B i ∩ B j).card +
      if (B i ∩ B j).card = 0 then 1 else 0)) = ∑ j : Fin 33, (1 + if j = i then 6 else 0) := by
    refine sum_congr rfl ?_
    intro j _
    by_cases hij : i = j
    · subst j
      simp [size]
    · have := linear i j hij
      rw [ite_eq_right (Ne.symm hij)]
      split <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter] at totals
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_fin, sum_ite_eq',
    mem_univ, ite_true] at totals
  unfold disjointCount
  omega


include linear in
theorem dualLinear (x y : Fin 43) (hne : x ≠ y) :
    (pencil B x ∩ pencil B y).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro i hi j hj
  by_contra hij
  simp only [pencil, mem_inter, mem_filter, mem_univ, true_and] at hi hj
  have xij : x ∈ B i ∩ B j := mem_inter.mpr ⟨hi.1, hj.1⟩
  have yij : y ∈ B i ∩ B j := mem_inter.mpr ⟨hi.2, hj.2⟩
  exact hne (card_le_one.mp (linear i j hij) x xij y yij)

/- A pencil sees each other non-missed point once and its center six times. -/
include linear in
theorem pencilCount (x : Fin 43) (hx : x ∈ reg B) (S : Finset (Fin 43)) :
    (∑ i ∈ pencil B x, (S ∩ B i).card) + (S.filter (missed B x)).card =
    S.card + if x ∈ S then 5 else 0 := by
  have px : (pencil B x).card = 6 := (mem_filter.mp hx).2
  have h := weightedIncidences S (pencil B x) B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h
  have a : (∑ y ∈ S, ((pencil B x ∩ pencil B y).card +
      if missed B x y then 1 else 0)) = ∑ y ∈ S, (1 + if y = x then 5 else 0) := by
    refine sum_congr rfl ?_
    intro y _
    by_cases hxy : x = y
    · subst y
      simp [missed, px]
    · have := dualLinear B linear x y hxy
      rw [ite_eq_right (Ne.symm hxy)]
      unfold missed
      split <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter] at a
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, sum_ite_eq'] at a
  have m : ∀ y, (pencil B x).filter (fun i => y ∈ B i) = pencil B x ∩ pencil B y := by
    intro y
    ext i
    simp [pencil]
  simp only [m] at h
  rw [← h]
  exact a

/- Three missed regular points and no missed exceptional point
force the pencil's total disjointness degree to equal six. -/
include size linear degree in
theorem pencilSix (x : Fin 43) (hx : x ∈ reg B)
    (three : ((reg B).filter (missed B x)).card = 3)
    (noneExc : ((exc B).filter (missed B x)).card = 0) :
    (∑ i ∈ pencil B x, disjointCount B i) = 6 := by
  have px : (pencil B x).card = 6 := (mem_filter.mp hx).2
  have nx : x ∉ exc B := by simp [exc, px]
  have r := pencilCount B linear x hx (reg B)
  have z := pencilCount B linear x hx (exc B)
  rw [three, ite_eq_left hx, regularCount B size degree] at r
  rw [noneExc, ite_eq_right nx] at z
  have h : (∑ i ∈ pencil B x, ((reg B ∩ B i).card + disjointCount B i)) =
      ∑ i ∈ pencil B x, (4 + (exc B ∩ B i).card) :=
    sum_congr rfl fun i _ => blockBalance B size linear degree i
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, px] at h
  omega

include size linear degree in
theorem noTerminalPacking
    (few : (exc B).card ≤ 2)
    (three : ∀ x ∈ reg B, ((reg B).filter (missed B x)).card = 3)
    (noneExc : ∀ x ∈ reg B, ((exc B).filter (missed B x)).card = 0)
    (T : Finset (Finset (Fin 43)))
    (triples : ∀ t ∈ T, t ⊆ reg B ∧ t.card = 3)
    (partition : ∀ x ∈ reg B, (T.filter fun t => x ∈ t).card = 1) : False :=
  terminalIncidence (reg B) (exc B) T B (disjointCount B)
    few (regularCount B size degree) triples partition
    (fun _ hx => (mem_filter.mp hx).2)
    (fun _ hx => (mem_filter.mp hx).2)
    (fun x hx => pencilSix B size linear degree x hx (three x hx) (noneExc x hx))
    (blockBalance B size linear degree)
end Packing43
#print axioms Packing43.noTerminalPacking


namespace Packing43
open Finset

def neighborhood (B : Blocks) (x : Fin 43) := univ.filter (missed B x)
variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (degree : ∀ x, 4 ≤ (pencil B x).card ∧ (pencil B x).card ≤ 6)

theorem missSym (x y : Fin 43) (h : missed B x y) : missed B y x := by
  unfold missed at *
  rwa [inter_comm]

include degree in
theorem missIrr (x : Fin 43) : ¬ missed B x x := by
  have := (degree x).1
  simp only [missed, inter_self]
  omega

theorem filterMiss (S : Finset (Fin 43)) (x : Fin 43) :
    S.filter (missed B x) = S ∩ neighborhood B x := by
  ext y
  simp [neighborhood]

include size linear in
theorem sizeSix (x : Fin 43) (hx : x ∈ reg B) : (neighborhood B x).card = 6 := by
  have px : (pencil B x).card = 6 := (mem_filter.mp hx).2
  have h := pencilCount B linear x hx univ
  simp only [univ_inter, size, sum_const, nsmul_eq_mul, Nat.cast_id, px,
    mem_univ, ite_true, card_fin] at h
  unfold neighborhood
  omega

theorem onPencil (x : Fin 43) (i : Fin 33) (h : x ∈ B i) :
    (neighborhood B x ∩ B i).card = 0 := by
  rw [card_eq_zero]
  refine eq_empty_of_forall_notMem ?_
  intro y hy
  obtain ⟨hn, hi⟩ := mem_inter.mp hy
  have m := (mem_filter.mp hn).2
  have hj : i ∈ pencil B x ∩ pencil B y := by simp [pencil, h, hi]
  rw [card_eq_zero.mp m] at hj
  exact notMem_empty i hj

include size linear in
theorem offPencil (x : Fin 43) (hx : x ∈ reg B) (i : Fin 33) (h : x ∉ B i) :
    1 ≤ (neighborhood B x ∩ B i).card := by
  have t := pencilCount B linear x hx (B i)
  rw [filterMiss, inter_comm (B i) (neighborhood B x), ite_eq_right h, size] at t
  have px : (pencil B x).card = 6 := (mem_filter.mp hx).2
  have bound : (∑ j ∈ pencil B x, (B i ∩ B j).card) ≤ ∑ _j ∈ pencil B x, (1 : ℕ) := by
    refine sum_le_sum ?_
    intro j hj
    apply linear
    intro heq
    subst j
    exact h (mem_filter.mp hj).2
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, px] at bound
  omega


include size linear in
theorem commonMiss (a : Fin 43) (ha : a ∈ reg B) (b : Fin 43) (hb : b ∈ reg B)
    (ab : a ≠ b) (x y : Fin 43) (xy : x ≠ y)
    (xa : missed B x a) (xb : missed B x b)
    (ya : missed B y a) (yb : missed B y b) : missed B a b := by
  by_contra h
  have outside : b ∉ neighborhood B a := by simp [neighborhood, h]
  have t := pencilCount B linear b hb (neighborhood B a)
  rw [sizeSix B size linear a ha, ite_eq_right outside] at t
  have bound : (∑ _i ∈ pencil B b, (1 : ℕ)) ≤ ∑ i ∈ pencil B b,
      ((neighborhood B a ∩ B i).card + if i ∈ pencil B a then 1 else 0) := by
    refine sum_le_sum ?_
    intro i _
    by_cases hi : i ∈ pencil B a
    · rw [ite_eq_left hi]
      omega
    · rw [ite_eq_right hi, add_zero]
      exact offPencil B size linear a ha i (by simpa [pencil] using hi)
  have pb : (pencil B b).card = 6 := (mem_filter.mp hb).2
  rw [sum_add_distrib, sum_ite_mem _ _ (fun _ => 1)] at bound
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, pb] at bound
  have pair := dualLinear B linear b a ab.symm
  have c : ((neighborhood B a).filter (missed B b)).card ≤ 1 := by omega
  apply xy
  apply card_le_one.mp c
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, missSym B _ _ xa⟩, missSym B _ _ xb⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, missSym B _ _ ya⟩, missSym B _ _ yb⟩

end Packing43
#print axioms Packing43.commonMiss

namespace Packing43
open Finset
variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (degree : ∀ x, 4 ≤ (pencil B x).card ∧ (pencil B x).card ≤ 6)

/- Sum the numbers of blocks shared with y over all points of S.
Every point other than y contributes zero or one. -/
include linear in
theorem localIncidences (S : Finset (Fin 43)) (y : Fin 43) (hy : y ∈ S) :
    (∑ i ∈ pencil B y, (S ∩ B i).card) + (S.filter (missed B y)).card + 1 =
    S.card + (pencil B y).card + (if missed B y y then 1 else 0) := by
  have h := weightedIncidences S (pencil B y) B (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  have m : ∀ z, (pencil B y).filter (fun i => z ∈ B i) = pencil B y ∩ pencil B z := by
    intro z
    ext i
    simp [pencil]
  simp only [m] at h
  have a : (∑ z ∈ S, ((pencil B y ∩ pencil B z).card +
      (if missed B y z then 1 else 0) + if z = y then 1 else 0)) =
      ∑ z ∈ S, (1 + if z = y then ((pencil B y).card + if missed B y y then 1 else 0) else 0) := by
    refine sum_congr rfl ?_
    intro z _
    by_cases yz : y = z
    · subst z
      simp [Nat.add_comm]
    · have := dualLinear B linear y z yz
      rw [ite_eq_right (Ne.symm yz), ite_eq_right (Ne.symm yz)]
      unfold missed
      split <;> omega
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter] at a
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, sum_ite_eq',hy,ite_true] at a
  rw [← h]
  simpa only [Nat.add_assoc] using a

/- For a regular x with three missed regulars and no missed exceptions,
there are 33 incidences on its six missed points. If no block takes three
of them, the sum of squares of block intersections is 45. -/
include size linear degree in
theorem neighborhoodWeight (x : Fin 43) (hx : x ∈ reg B)
    (three : ((reg B).filter (missed B x)).card = 3)
    (noneExc : ((exc B).filter (missed B x)).card = 0)
    (tiny : ∀ i, (neighborhood B x ∩ B i).card ≤ 2) :
    18 ≤ ∑ y ∈ neighborhood B x, ((neighborhood B x).filter (missed B y)).card := by
  let S := neighborhood B x
  let c := fun i => (S ∩ B i).card
  have six : S.card = 6 := sizeSix B size linear x hx
  have px : (pencil B x).card = 6 := (mem_filter.mp hx).2
  rw [filterMiss] at three noneExc
  have deg : (∑ y ∈ S, (pencil B y).card) = 33 := by
    have := degreeEquation B degree S
    change (reg B ∩ S).card = 3 at three
    change (exc B ∩ S).card = 0 at noneExc
    omega
  have count : (∑ i, c i) = 33 := by
    have h := weightedIncidences S univ B (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h
    exact h.symm.trans deg
  have squares : (∑ i, c i * c i) = 45 := by
    have eq : (∑ i, (c i * c i + 2)) = ∑ i, (3*c i + if i ∈ pencil B x then 2 else 0) := by
      refine sum_congr rfl ?_
      intro i _
      by_cases hi : i ∈ pencil B x
      · have z : c i = 0 := onPencil B x i (mem_filter.mp hi).2
        simp [hi,z]
      · have lo : 1 ≤ c i := offPencil B size linear x hx i (by simpa [pencil] using hi)
        have up : c i ≤ 2 := tiny i
        have cases : c i = 1 ∨ c i = 2 := by omega
        rcases cases with h | h <;> simp [hi,h]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, count,
        sum_ite_mem _ _ (fun _ => 2), univ_inter] at eq
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_fin, px] at eq
    omega
  have total : (∑ y ∈ S, ((∑ i ∈ pencil B y, c i) +
      (S.filter (missed B y)).card + 1)) = ∑ y ∈ S, (S.card + (pencil B y).card) := by
    refine sum_congr rfl ?_
    intro y hy
    simpa only [missIrr B degree y, ite_false, add_zero] using localIncidences B linear S y hy
  have double : (∑ y ∈ S, ∑ i ∈ pencil B y, c i) = ∑ i, c i * c i :=
    weightedIncidences S univ B c
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, double, squares, deg] at total
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, six] at total
  change 18 ≤ ∑ y ∈ S, (S.filter (missed B y)).card
  omega
end Packing43
#print axioms Packing43.neighborhoodWeight

namespace Packing43
open Finset

/-- Conditional obstruction. The degree, exceptional-point, local incidence
and no-four hypotheses below are mathematical inputs from the paper.
This theorem does not verify the array searches or derive those inputs. -/
theorem terminalObstruction (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (degree : ∀ x, 4 ≤ (pencil B x).card ∧ (pencil B x).card ≤ 6)
    (few : (exc B).card ≤ 2)
    (three : ∀ x ∈ reg B, ((reg B).filter (missed B x)).card = 3)
    (noneExc : ∀ x ∈ reg B, ((exc B).filter (missed B x)).card = 0)
    (tiny : ∀ x ∈ reg B, ∀ i, (neighborhood B x ∩ B i).card ≤ 2)
    (noFour : ∀ x ∈ reg B, ∀ y ∈ reg B, ∀ z ∈ reg B, ∀ w ∈ reg B,
      missed B x y → missed B x z → missed B x w →
      missed B y z → missed B y w → missed B z w → False) : False := by
  have irr := missIrr B degree
  have symm := missSym B
  obtain ⟨edge,matching⟩ := localConstraints (reg B) (missed B) irr symm
    three (sizeSix B size linear)
    (fun x hx => neighborhoodWeight B size linear degree x hx (three x hx)
      (noneExc x hx) (tiny x hx)) (commonMiss B size linear) noFour
  obtain ⟨T,triples,partition⟩ := partitionFromMatching (reg B) (missed B)
    irr symm three edge matching
  exact noTerminalPacking B size linear degree few three noneExc T triples partition

end Packing43
#print axioms Packing43.terminalObstruction
