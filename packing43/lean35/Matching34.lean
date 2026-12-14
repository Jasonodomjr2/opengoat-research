import By23

/- Jasonodomjr2 with ChatGPT. Structural constraints for a putative family of
   34 in which each block is disjoint from at most one other block. -/
namespace Packing43.Upgrade.ThirtyFour.Matching
open Finset
variable (B : Idx → Finset Pt)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (cap : ∀ x, (pen B x).card ≤ 6)
  (pos : ∀ x, 1 ≤ (pen B x).card)
  (matchg : ∀ i, g B i ≤ 1)
  (x : Pt) (hx : x ∈ good B)

include linear in
theorem dualLinear (x y : Pt) (hne : x ≠ y) :
    (pen B x ∩ pen B y).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro i hi j hj
  by_contra hij
  simp only [pen, mem_inter, mem_filter, mem_univ, true_and] at hi hj
  have xij : x ∈ B i ∩ B j := mem_inter.mpr ⟨hi.1, hj.1⟩
  have yij : y ∈ B i ∩ B j := mem_inter.mpr ⟨hi.2, hj.2⟩
  exact hne (card_le_one.mp (linear i j hij) x xij y yij)

/- A pencil sees each covered point once and its center six times. -/
include linear in
theorem pencilCount (x : Pt) (hx : x ∈ good B) (S : Finset Pt) :
    (∑ i ∈ pen B x, (S ∩ B i).card) + (S.filter (free B x)).card =
    S.card + if x ∈ S then 5 else 0 := by
  have px : (pen B x).card = 6 := (mem_filter.mp hx).2
  have h := weightedIncidences S (pen B x) B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h
  have a : (∑ y ∈ S, ((pen B x ∩ pen B y).card +
      if free B x y then 1 else 0)) = ∑ y ∈ S, (1 + if y = x then 5 else 0) := by
    refine sum_congr rfl ?_
    intro y _
    by_cases hxy : x = y
    · subst y
      simp [free, px]
    · have := dualLinear B linear x y hxy
      rw [ite_eq_right (Ne.symm hxy)]
      unfold free
      split <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter] at a
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, sum_ite_eq'] at a
  have m : ∀ y, (pen B x).filter (fun i => y ∈ B i) = pen B x ∩ pen B y := by
    intro y
    ext i
    simp [pen]
  simp only [m] at h
  rw [← h]
  exact a

theorem missSym (x y : Pt) (h : free B x y) : free B y x := by
  unfold free at *
  rwa [inter_comm]

include pos in
theorem missIrr (x : Pt) : ¬ free B x x := by
  have := pos x
  simp only [free, inter_self]
  omega

theorem filterMiss (S : Finset Pt) (x : Pt) :
    S.filter (free B x) = S ∩ near B x := by
  ext y
  simp [near]

theorem onPencil (x : Pt) (i : Idx) (h : x ∈ B i) :
    (near B x ∩ B i).card = 0 := by
  rw [card_eq_zero]
  refine eq_empty_of_forall_notMem ?_
  intro y hy
  obtain ⟨hn, hi⟩ := mem_inter.mp hy
  have m := (mem_filter.mp hn).2
  have hj : i ∈ pen B x ∩ pen B y := by simp [pen, h, hi]
  rw [card_eq_zero.mp m] at hj
  exact notMem_empty i hj

include size linear in
theorem offPencil (x : Pt) (hx : x ∈ good B) (i : Idx) (h : x ∉ B i) :
    1 ≤ (near B x ∩ B i).card := by
  have t := pencilCount B linear x hx (B i)
  rw [filterMiss, inter_comm (B i) (near B x), ite_eq_right h, size] at t
  have px : (pen B x).card = 6 := (mem_filter.mp hx).2
  have bound : (∑ j ∈ pen B x, (B i ∩ B j).card) ≤ ∑ _j ∈ pen B x, (1 : ℕ) := by
    refine sum_le_sum ?_
    intro j hj
    apply linear
    intro heq
    subst j
    exact h (mem_filter.mp hj).2
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, px] at bound
  omega

include size linear in
theorem commonMiss (a : Pt) (ha : a ∈ good B) (b : Pt) (hb : b ∈ good B)
    (ab : a ≠ b) (x y : Pt) (xy : x ≠ y)
    (xa : free B x a) (xb : free B x b)
    (ya : free B y a) (yb : free B y b) : free B a b := by
  by_contra h
  have outside : b ∉ near B a := by simp [near, h]
  have t := pencilCount B linear b hb (near B a)
  rw [cover B size linear a ha, ite_eq_right outside] at t
  have bound : (∑ _i ∈ pen B b, (1 : ℕ)) ≤ ∑ i ∈ pen B b,
      ((near B a ∩ B i).card + if i ∈ pen B a then 1 else 0) := by
    refine sum_le_sum ?_
    intro i _
    by_cases hi : i ∈ pen B a
    · rw [ite_eq_left hi]
      omega
    · rw [ite_eq_right hi, add_zero]
      exact offPencil B size linear a ha i (by simpa [pen] using hi)
  have pb : (pen B b).card = 6 := (mem_filter.mp hb).2
  rw [sum_add_distrib, sum_ite_mem _ _ (fun _ => 1)] at bound
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, pb] at bound
  have pair := dualLinear B linear b a ab.symm
  have c : ((near B a).filter (free B b)).card ≤ 1 := by omega
  apply xy
  apply card_le_one.mp c
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, missSym B _ _ xa⟩, missSym B _ _ xb⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, missSym B _ _ ya⟩, missSym B _ _ yb⟩

include linear in
theorem localIncidences (S : Finset Pt) (y : Pt) (hy : y ∈ S) :
    (∑ i ∈ pen B y, (S ∩ B i).card) + (S.filter (free B y)).card + 1 =
    S.card + (pen B y).card + (if free B y y then 1 else 0) := by
  have h := weightedIncidences S (pen B y) B (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  have m : ∀ z, (pen B y).filter (fun i => z ∈ B i) = pen B y ∩ pen B z := by
    intro z
    ext i
    simp [pen]
  simp only [m] at h
  have a : (∑ z ∈ S, ((pen B y ∩ pen B z).card +
      (if free B y z then 1 else 0) + if z = y then 1 else 0)) =
      ∑ z ∈ S, (1 + if z = y then ((pen B y).card + if free B y y then 1 else 0) else 0) := by
    refine sum_congr rfl ?_
    intro z _
    by_cases yz : y = z
    · subst z
      simp [Nat.add_comm]
    · have := dualLinear B linear y z yz
      rw [ite_eq_right (Ne.symm yz), ite_eq_right (Ne.symm yz)]
      unfold free
      split <;> omega
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter] at a
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, sum_ite_eq',hy,ite_true] at a
  rw [← h]
  simpa only [Nat.add_assoc] using a

include size linear in
theorem offPencilExact (x : Pt) (hx : x ∈ good B) (i : Idx) (hi : x ∉ B i) :
    (near B x ∩ B i).card =
      ((pen B x).filter fun j => (B i ∩ B j).card = 0).card + 1 := by
  have h := pencilCount B linear x hx (B i)
  rw [filterMiss, inter_comm (B i) (near B x), ite_eq_right hi, size] at h
  have p : (pen B x).card = 6 := (mem_filter.mp hx).2
  have balance :
      (∑ j ∈ pen B x, ((B i ∩ B j).card + if (B i ∩ B j).card = 0 then 1 else 0)) =
      ∑ _j ∈ pen B x, (1 : ℕ) := by
    refine sum_congr rfl ?_
    intro j hj
    have := linear i j (by rintro rfl; exact hi (mem_filter.mp hj).2)
    split <;> omega
  rw [sum_add_distrib, ← card_filter] at balance
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, p] at balance
  change (∑ j ∈ pen B x, (B i ∩ B j).card) + ((pen B x).filter fun j => (B i ∩ B j).card = 0).card = 6 at balance
  omega

def edge (U V : Finset Pt) := ∑ y ∈ U, (V ∩ near B y).card

theorem swap (U V : Finset Pt) : edge B U V = edge B V U := by
  simp only [edge,← filterMiss,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  exact if_congr ⟨missSym B u v,missSym B v u⟩ rfl rfl

theorem parts (N A L : Finset Pt) (sep : Disjoint A L) (cover : A ∪ L = N) :
    edge B N N = edge B A A + 2 * edge B A L + edge B L L := by
  have split (U : Finset Pt) : edge B N U = edge B A U + edge B L U := by
    rw [← cover]
    exact sum_union sep
  rw [split N,swap B A N,swap B L N,split A,split L,swap B L A]
  omega

include pos in
theorem noSelf (y : Pt) : y ∉ near B y :=
  fun h => missIrr B pos y (mem_filter.mp h).2

include pos in
theorem degBound (U : Finset Pt) (y : Pt) (hy : y ∈ U) :
    (U ∩ near B y).card ≤ U.card - 1 := by
  rw [← card_erase_of_mem hy]
  apply card_le_card
  intro z hz
  exact mem_erase.mpr ⟨fun e => noSelf B pos y (e ▸ (mem_inter.mp hz).2),(mem_inter.mp hz).1⟩

theorem edgeBound (U V : Finset Pt) (n : ℕ)
    (bound : ∀ y ∈ U, (V ∩ near B y).card ≤ n) : edge B U V ≤ U.card * n := by
  simpa only [edge,nsmul_eq_mul,Nat.cast_id] using
    sum_le_card_nsmul U (fun y => (V ∩ near B y).card) n bound

include linear size pos in
theorem forced (a b : Pt)
    (ha : a ∈ good B ∩ near B x) (hb : b ∈ good B ∩ near B x)
    (ab : a ≠ b) (y : Pt) (hy : y ∈ near B x)
    (ya : a ∈ near B y) (yb : b ∈ near B y) :
    free B a b := by
  obtain ⟨ar,ax⟩ := mem_inter.mp ha
  obtain ⟨br,bx⟩ := mem_inter.mp hb
  have xy : x ≠ y := fun e => noSelf B pos x (e ▸ hy)
  exact commonMiss B size linear a ar b br ab x y xy
    (mem_filter.mp ax).2 (mem_filter.mp bx).2 (mem_filter.mp ya).2 (mem_filter.mp yb).2

/- Summing the seven intersections with a regular pencil gives the degree sum on its six missed points. -/
include size linear hx in
theorem degreeCount : (∑ y ∈ near B x, (pen B y).card) = 28 + q B x := by
  have h := weightedIncidences (near B x) univ B (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  let om (i : Idx) := ((pen B x).filter fun k => (B i ∩ B k).card = 0).card
  have omSum : (∑ i, om i) = q B x := by
    simp only [om,q,g,card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    rw [inter_comm]
  have row : (∑ i, ((near B x ∩ B i).card + if i ∈ pen B x then 1 else 0)) =
      ∑ i, (om i + 1) := by
    refine sum_congr rfl ?_
    intro i _
    by_cases hi : i ∈ pen B x
    · have hz : om i = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro k hk
        obtain ⟨hk, h0⟩ := mem_filter.mp hk
        have : 0 < (B i ∩ B k).card := card_pos.mpr
          ⟨x,mem_inter.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hk).2⟩⟩
        exact this.ne' h0
      rw [hz, onPencil B x i (mem_filter.mp hi).2, ite_eq_left hi]
    · rw [ite_eq_right hi,add_zero]
      exact offPencilExact B size linear x hx i (by simpa [pen] using hi)
  have px : (pen B x).card = 6 := (mem_filter.mp hx).2
  rw [sum_add_distrib,sum_add_distrib,omSum,sum_ite_mem _ _ (fun _ => 1),univ_inter] at row
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_fin,px] at row
  unfold pen
  rw [h]
  omega

/- The matching hypothesis allows only intersections of size one or two off the pencil.
   A second count gives the number of ordered missed pairs inside its neighborhood. -/
include size linear hx matchg pos in
theorem moment : edge B (near B x) (near B x) + 2 * q B x = 30 := by
  let S := near B x
  let c := fun i => (S ∩ B i).card
  have six : S.card = 6 := cover B size linear x hx
  have px : (pen B x).card = 6 := (mem_filter.mp hx).2
  have deg : (∑ y ∈ S, (pen B y).card) = 28 + q B x := degreeCount B size linear x hx
  have count : (∑ i, c i) = 28 + q B x := by
    have h := weightedIncidences S univ B (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h
    exact h.symm.trans deg
  have squares : (∑ i, c i * c i) = 28 + 3 * q B x := by
    have eq : (∑ i, (c i * c i + 2)) = ∑ i, (3*c i + if i ∈ pen B x then 2 else 0) := by
      refine sum_congr rfl ?_
      intro i _
      by_cases hi : i ∈ pen B x
      · have z : c i = 0 := onPencil B x i (mem_filter.mp hi).2
        simp [hi,z]
      · have lo : 1 ≤ c i := offPencil B size linear x hx i (by simpa [pen] using hi)
        have up : c i ≤ 2 := by
          have u : ((pen B x).filter fun j => (B i ∩ B j).card = 0).card ≤ 1 :=
            (card_le_card (filter_subset_filter _ (subset_univ _))).trans (matchg i)
          have e := offPencilExact B size linear x hx i (by simpa [pen] using hi)
          exact e.le.trans (Nat.add_le_add_right u 1)
        have cases : c i = 1 ∨ c i = 2 := by omega
        rcases cases with h | h <;> simp [hi,h]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, count,
        sum_ite_mem _ _ (fun _ => 2), univ_inter] at eq
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_fin, px] at eq
    omega
  have total : (∑ y ∈ S, ((∑ i ∈ pen B y, c i) +
      (S.filter (free B y)).card + 1)) = ∑ y ∈ S, (S.card + (pen B y).card) := by
    refine sum_congr rfl ?_
    intro y hy
    simpa only [missIrr B pos y, ite_false, add_zero] using localIncidences B linear S y hy
  have double : (∑ y ∈ S, ∑ i ∈ pen B y, c i) = ∑ i, c i * c i :=
    weightedIncidences S univ B c
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, double, squares, deg] at total
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, six,filterMiss] at total
  change (∑ y ∈ S, (S ∩ near B y).card) + 2 * q B x = 30
  omega

theorem symm (a b : Pt) (h : a ∈ near B b) : b ∈ near B a :=
  mem_filter.mpr ⟨mem_univ _,missSym B b a (mem_filter.mp h).2⟩

include size linear hx in
theorem disjointWitness (i : Idx) (h : 2 ≤ (near B x ∩ B i).card) :
    ∃ k ∈ pen B x, k ∈ univ.filter fun k => (B i ∩ B k).card = 0 := by
  have out : x ∉ B i := by
    intro hi
    rw [onPencil B x i hi] at h
    omega
  rw [offPencilExact B size linear x hx i out] at h
  obtain ⟨k,hk⟩ := card_pos.mp
    (show 0 < ((pen B x).filter fun k => (B i ∩ B k).card = 0).card by omega)
  obtain ⟨hk, h0⟩ := mem_filter.mp hk
  exact ⟨k,hk,mem_filter.mpr ⟨mem_univ _,h0⟩⟩

theorem pairCard {α : Type} [DecidableEq α] {a b : α} {S : Finset α}
    (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b) : 2 ≤ S.card := by
  by_contra h
  exact ab (card_le_one.mp (by omega : S.card ≤ 1) a ha b hb)

/- Two common missed points cannot be covered together. Such a block would be disjoint
   from members of both pencils, which have no block in common. -/
include size linear hx matchg in
theorem commonFree (y : Pt) (hy : y ∈ good B) (yx : y ∈ near B x)
    (a b : Pt) (ha : a ∈ near B x ∩ near B y) (hb : b ∈ near B x ∩ near B y)
    (ab : a ≠ b) : b ∈ near B a := by
  refine mem_filter.mpr ⟨mem_univ _,card_eq_zero.mpr ?_⟩
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨ai,bi⟩ := mem_inter.mp hi
  obtain ⟨ax,ay⟩ := mem_inter.mp ha
  obtain ⟨bx,by'⟩ := mem_inter.mp hb
  obtain ⟨j,hj,j0⟩ := disjointWitness B size linear x hx i
    (pairCard (mem_inter.mpr ⟨ax,(mem_filter.mp ai).2⟩)
      (mem_inter.mpr ⟨bx,(mem_filter.mp bi).2⟩) ab)
  obtain ⟨k,hk,k0⟩ := disjointWitness B size linear y hy i
    (pairCard (mem_inter.mpr ⟨ay,(mem_filter.mp ai).2⟩)
      (mem_inter.mpr ⟨by',(mem_filter.mp bi).2⟩) ab)
  have jk := card_le_one.mp (matchg i) j j0 k k0
  subst k
  exact (card_pos.mpr ⟨j,mem_inter.mpr ⟨hj,hk⟩⟩).ne' (mem_filter.mp yx).2

/- Four common misses force a clique of five inside the six-point neighborhood. -/
include size linear hx matchg pos in
theorem highCommon (y : Pt) (hy : y ∈ good B) (yx : y ∈ near B x)
    (h : 4 ≤ (near B x ∩ near B y).card) :
    ∃ P ⊆ near B x, 5 ≤ P.card ∧ y ∈ P ∧
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → b ∈ near B a) ∧
      20 ≤ edge B P P := by
  let P := insert y (near B x ∩ near B y)
  have card : 5 ≤ P.card := by
    unfold P
    rw [card_insert_of_notMem (fun hy' => noSelf B pos y (mem_inter.mp hy').2)]
    omega
  have inN : P ⊆ near B x := insert_subset yx inter_subset_left
  have all (a : Pt) (ha : a ∈ P) (b : Pt) (hb : b ∈ P) (ab : a ≠ b) :
      b ∈ near B a := by
    rcases mem_insert.mp ha with rfl | ha
    · rcases mem_insert.mp hb with rfl | hb
      · exact (ab rfl).elim
      exact (mem_inter.mp hb).2
    rcases mem_insert.mp hb with rfl | hb
    · exact symm B _ _ (mem_inter.mp ha).2
    exact commonFree B size linear matchg x hx y hy yx a b ha hb ab
  refine ⟨P,inN,card,mem_insert_self _ _,all,?_⟩
  have lo : ∑ _a ∈ P, 4 ≤ edge B P P := by
    unfold edge
    refine sum_le_sum ?_
    intro a ha
    have s : P.erase a ⊆ P ∩ near B a := by
      intro b hb
      obtain ⟨ba,hb⟩ := mem_erase.mp hb
      exact mem_inter.mpr ⟨hb,all a ha b hb ba.symm⟩
    have := card_le_card s
    rw [card_erase_of_mem ha] at this
    omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at lo
  omega

theorem edgeMono {S T : Finset Pt} (st : S ⊆ T) : edge B S S ≤ edge B T T := by
  unfold edge
  refine le_trans ?_ (sum_le_sum_of_subset st)
  exact sum_le_sum fun _ _ => card_le_card (inter_subset_inter st Subset.rfl)

include size linear hx matchg pos in
theorem sparse (q6 : q B x = 6) (a : Pt) (ha : a ∈ good B ∩ near B x) :
    (near B x ∩ near B a).card ≤ 3 := by
  by_contra h
  obtain ⟨ag,ax⟩ := mem_inter.mp ha
  obtain ⟨P,hP,-,-,-,e⟩ := highCommon B size linear pos matchg x hx a ag ax (by omega)
  have := e.trans (edgeMono B hP)
  have := moment B size linear pos matchg x hx
  omega

variable (A L : Finset Pt) (regA : A ⊆ good B ∩ near B x)
  (sep : Disjoint A L) (part : A ∪ L = near B x)
  (fewA : ∀ a ∈ A, (near B x ∩ near B a).card ≤ 3)
  (four : A.card = 4) (two : L.card = 2)

include sep part in
theorem splitD (a : Pt) :
    (A ∩ near B a).card + (L ∩ near B a).card = (near B x ∩ near B a).card := by
  have e : ((A ∪ L) ∩ near B a) = (A ∩ near B a) ∪ (L ∩ near B a) := by
    ext y; simp only [mem_inter,mem_union,or_and_right]
  rw [← part,e]
  exact (card_union_of_disjoint (sep.mono inter_subset_left inter_subset_left)).symm

/- Four regulars and two other points have at most four crossing missed pairs if each
   regular has local degree at most three. -/
include linear size pos regA sep part fewA four two in
theorem mixedBound : edge B A L ≤ 4 := by
  by_cases small : ∀ a ∈ A, (L ∩ near B a).card ≤ 1
  · have le := edgeBound B A L 1 small
    rw [four] at le
    exact le
  push Not at small
  obtain ⟨a,ha,h⟩ := small
  have sub : L ⊆ near B a := by
    have e := eq_of_subset_of_card_le (inter_subset_left (s₁ := L) (s₂ := near B a)) (by omega)
    exact inter_eq_left.mp e
  have d := splitD B x A L sep part a
  have f := fewA a ha
  have bound : ∀ y ∈ L, (A ∩ near B y).card ≤ 2 := by
    intro y hy
    have yn : y ∈ near B x := part ▸ mem_union_right _ hy
    have ya : a ∈ near B y := symm B _ _ (sub hy)
    have z : (A ∩ near B y).erase a ⊆ A ∩ near B a := by
      intro b hb
      obtain ⟨ba,hb⟩ := mem_erase.mp hb
      obtain ⟨bA,yb⟩ := mem_inter.mp hb
      exact mem_inter.mpr ⟨bA,mem_filter.mpr ⟨mem_univ _,
        forced B size linear pos x a b (regA ha) (regA bA) ba.symm y yn ya yb⟩⟩
    have := card_le_card z
    rw [card_erase_of_mem (mem_inter.mpr ⟨ha,ya⟩)] at this
    omega
  rw [swap]
  have := edgeBound B L A 2 bound
  rw [two] at this
  exact this

include linear size pos regA in
theorem spread (a : Pt) (ha : a ∈ A) (b : Pt) (hb : b ∈ A) (ab : a ≠ b)
    (bound : A.card < (A ∩ near B a).card + (A ∩ near B b).card + 2) :
    b ∈ near B a := by
  by_contra bad
  have bad' : a ∉ near B b := fun h => bad (symm B _ _ h)
  have dj : Disjoint (A ∩ near B a) (A ∩ near B b) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨hA,ya⟩ := mem_inter.mp hy
    exact bad (mem_filter.mpr ⟨mem_univ _,forced B size linear pos x a b
      (regA ha) (regA hb) ab y (mem_inter.mp (regA hA)).2
      (symm B _ _ ya) (symm B _ _ (mem_inter.mp hy').2)⟩)
  have s : (A ∩ near B a) ∪ (A ∩ near B b) ⊆ (A.erase a).erase b := by
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨hA,ya⟩ := mem_inter.mp hy
      exact mem_erase.mpr ⟨fun e => bad (e ▸ ya),
        mem_erase.mpr ⟨fun e => noSelf B pos a (e ▸ ya),hA⟩⟩
    obtain ⟨hA,yb⟩ := mem_inter.mp hy
    exact mem_erase.mpr ⟨fun e => noSelf B pos b (e ▸ yb),
      mem_erase.mpr ⟨fun e => bad' (e ▸ yb),hA⟩⟩
  have := card_le_card s
  rw [card_union_of_disjoint dj,card_erase_of_mem (mem_erase.mpr ⟨ab.symm,hb⟩),
    card_erase_of_mem ha] at this
  have := pairCard ha hb ab
  omega

include linear size pos regA in
theorem universalForces (a : Pt) (ha : a ∈ A) (all : ∀ b ∈ A, a ≠ b → b ∈ near B a) :
    ∀ b ∈ A, ∀ c ∈ A, b ≠ c → c ∈ near B b := by
  intro b hb c hc bc
  by_cases ab : a = b
  · subst b; exact all c hc bc
  by_cases ac : a = c
  · subst c; exact symm B _ _ (all b hb ab)
  exact mem_filter.mpr ⟨mem_univ _,forced B size linear pos x b c
    (regA hb) (regA hc) bc a (mem_inter.mp (regA ha)).2 (all b hb ab) (all c hc ac)⟩

theorem cliqueWeight (all : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → b ∈ near B a) :
    A.card * (A.card - 1) ≤ edge B A A := by
  have h : ∑ _a ∈ A, (A.card - 1) ≤ edge B A A := by
    unfold edge
    refine sum_le_sum ?_
    intro a ha
    rw [← card_erase_of_mem ha]
    apply card_le_card
    intro b hb
    obtain ⟨ba,bA⟩ := mem_erase.mp hb
    exact mem_inter.mpr ⟨bA,all a ha b bA ba.symm⟩
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using h

/- Equality in all three bounds would force the four regulars to have eight ordered
   internal edges. A vertex of internal degree at least two would then see all the others. -/
include linear size pos regA sep part fewA four two in
theorem smallGraph : edge B (near B x) (near B x) ≤ 17 := by
  have e := parts B _ A L sep part
  have mixed := mixedBound B size linear pos x A L regA sep part fewA four two
  have low := edgeBound B L L _ (degBound B pos L)
  have hi := edgeBound B A (near B x) 3 fewA
  rw [two] at low
  rw [four] at hi
  have splitEdge : edge B A (near B x) = edge B A A + edge B A L := by
    unfold edge
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => (splitD B x A L sep part a).symm
  by_contra bad
  have d : ∀ a ∈ A, (near B x ∩ near B a).card = 3 := by
    apply (sum_eq_sum_iff_of_le fewA).mp
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,four]
    change edge B A (near B x) = 4 * 3
    omega
  obtain ⟨a,ha,le⟩ := exists_max_image A (fun a => (A ∩ near B a).card)
    (card_pos.mp (by omega))
  have b := edgeBound B A A _ le
  rw [four] at b
  have all : ∀ c ∈ A, a ≠ c → c ∈ near B a := by
    intro c hc ac
    have := d c hc
    have := splitD B x A L sep part c
    have := card_le_card (inter_subset_left (s₁ := L) (s₂ := near B c))
    exact spread B size linear pos x A regA a ha c hc ac (by omega)
  have w := cliqueWeight B A (universalForces B size linear pos x A regA a ha all)
  rw [four] at w
  omega

include size linear cap hx in
theorem many : q B x ≤ (good B ∩ near B x).card + 2 := by
  have h : (∑ y ∈ near B x, (pen B y).card) ≤
      ∑ y ∈ near B x, (5 + if y ∈ good B then 1 else 0) := by
    refine sum_le_sum ?_
    intro y _
    have := cap y
    by_cases hy : (pen B y).card = 6
    · simp [good,hy]
    simp [good,hy]; omega
  rw [degreeCount B size linear x hx,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,
    cover B size linear x hx,sum_ite_mem _ _ (fun _ => 1),inter_comm,sum_const,nsmul_eq_mul,
    Nat.cast_id,mul_one] at h
  omega

/- A pencil with six disjoint mates would have at least four missed regulars,
   but the graph on its missed points would need eighteen ordered edges. -/
include size linear cap hx matchg pos in
theorem cheapAll : q B x ≤ 5 := by
  by_contra bad
  have h : q B x ≤ ∑ _i ∈ pen B x, 1 := sum_le_sum (fun i _ => matchg i)
  have px : (pen B x).card = 6 := (mem_filter.mp hx).2
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,px] at h
  have q6 : q B x = 6 := by omega
  have m := many B size linear cap x hx
  obtain ⟨A,-,hA,four⟩ := exists_subsuperset_card_eq
    (empty_subset (good B ∩ near B x)) (by simp : (∅ : Finset Pt).card ≤ 4) (by omega)
  have sub : A ⊆ near B x := hA.trans inter_subset_right
  let L := near B x \ A
  have two : L.card = 2 := by
    unfold L
    rw [card_sdiff_of_subset sub,cover B size linear x hx,four]
  have t := smallGraph B size linear pos x A L hA disjoint_sdiff_self_right
    (union_sdiff_of_subset sub) (fun a ha => sparse B size linear pos matchg x hx q6 a (hA ha)) four two
  have e := moment B size linear pos matchg x hx
  omega

variable (excess : (∑ x, z B x) ≤ 1)

include excess in
theorem loDeg (y : Pt) : 4 ≤ (pen B y).card := by
  have h := (single_le_sum (f := z B) (fun i _ => Nat.zero_le _) (mem_univ y)).trans excess
  unfold z at h
  omega

include size linear cap excess in
theorem gTotal : (∑ i, g B i) + 2 * (∑ x, z B x) = 32 := by
  have lo : (∑ x, (11 * (pen B x).card + 2 * z B x)) =
      ∑ x, ((pen B x).card * (pen B x).card + 30) := by
    have all : ∀ d : Fin 7, 4 ≤ d.val →
       11 * d.val + 2 * (5 - d.val) = d.val * d.val + 30 := by decide
    exact sum_congr rfl fun x _ => all ⟨_,Nat.lt_succ_of_le (cap x)⟩ (loDeg B excess x)
  rw [sum_add_distrib,← mul_sum,← mul_sum,icount B size,sum_add_distrib,sum_const,
    card_fin,nsmul_eq_mul,Nat.cast_id] at lo
  have := degreeSquareTotal B size linear
  omega

include cap in
theorem regularCount (S : Finset Pt) :
    (∑ y ∈ S, (pen B y).card) + (∑ y ∈ S, z B y) = 5 * S.card + (good B ∩ S).card := by
  have eq : (∑ y ∈ S, ((pen B y).card + z B y)) =
      ∑ y ∈ S, (5 + if y ∈ good B then 1 else 0) := by
    refine sum_congr rfl ?_
    intro y _
    have := cap y
    simp only [good,mem_filter,mem_univ,true_and,z]
    split <;> omega
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,
    sum_ite_mem _ _ (fun _ => 1),inter_comm,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at eq
  rw [Nat.mul_comm 5]
  exact eq

include size linear cap in
theorem rowReg (i : Idx) : (good B ∩ B i).card + g B i = 5 + charge B i := by
  have e := regularCount B cap (B i)
  rw [size] at e
  have t := blockDegreeTotal B size linear i
  unfold charge
  omega

/- With at most one unit of excess below degree five, the global bound forces equality
   at every regular point. Every block meeting the exceptional point then meets all blocks. -/
include size linear cap matchg excess in
theorem equalityCase :
    (∑ x, z B x) = 1 ∧ (good B).card = 24 ∧ (∑ i, g B i) = 30 ∧
    (∀ y ∈ good B, q B y = 5) ∧ (∀ i, g B i = 1 → charge B i = 0) := by
  have pos' : ∀ y, 1 ≤ (pen B y).card := fun y => le_trans (by decide) (loDeg B excess y)
  have up : ∀ y ∈ good B, q B y ≤ 5 :=
    fun y hy => cheapAll B size linear cap pos' matchg y hy
  have high := sum_le_sum up
  have low : ∀ i ∈ (univ : Finset Idx), 4 * g B i ≤ (good B ∩ B i).card * g B i := by
    intro i _
    exact Nat.mul_le_mul_right _ (by have := matchg i; have := rowReg B size linear cap i; omega)
  have down := sum_le_sum low
  have eq : (∑ y ∈ good B, q B y) = ∑ i, (good B ∩ B i).card * g B i :=
    weightedIncidences (good B) univ B (g B)
  have gtot := gTotal B size linear cap excess
  have r := regCount B size cap
  rw [← mul_sum] at down
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at high
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · apply (sum_eq_sum_iff_of_le up).mp
    rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    omega
  intro i hi
  have t := (sum_eq_sum_iff_of_le low).mp (by rw [← mul_sum]; omega) i (mem_univ _)
  rw [hi,mul_one,mul_one] at t
  have := rowReg B size linear cap i
  omega


end Packing43.Upgrade.ThirtyFour.Matching
#print axioms Packing43.Upgrade.ThirtyFour.Matching.equalityCase
