import Cliques
import Degree
import Retained

/- Jasonodomjr2 with ChatGPT.
   Excluding five mutually missed regular points via the three exterior
   blocks. The case with no exceptional points uses a single count of
   missed pairs across a block instead of splitting by repetitions. -/
namespace Packing43
open Finset

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
  (highCommon : ∀ x ∈ reg B, ∀ y ∈ reg B, missed B x y →
    3 ≤ h B x → 3 ≤ h B y → (neighborhood B x ∩ neighborhood B y).card ≤ 3)
  (hcap : ∀ x ∈ reg B, h B x ≤ 4)
  (C : Finset Pt) (cl : Clique B C) (hc : C.card = 5)

include size linear degree hcap in
private theorem twoMisses (x : Pt) (hx : x ∈ reg B) :
    2 ≤ (reg B ∩ neighborhood B x).card := by
  have inc := deficitIncidences B (fun y => (degree y).2) (neighborhood B x)
  have de := degreeEquation B degree (neighborhood B x)
  have s := sizeSix B size linear x hx
  have hi := hcap x hx
  unfold h at hi
  simp only [Pt] at inc de hi ⊢
  omega

include cl hc in
private theorem threeExterior : (exterior B C).card = 3 := by
  have := exteriorCard B C cl
  omega

include size degree cl hc in
private theorem elevenRegular (noExc : exc B = ∅) :
    (reg B \ C).card = 11 := by
  have r := regularCount B size degree
  rw [noExc, card_empty] at r
  rw [card_sdiff_of_subset cl.reg, r, hc]

include size linear degree in
private theorem exteriorBalance (noExc : exc B = ∅) (i : Ix) (hi : i ∈ exterior B C) :
    ((reg B \ C) ∩ B i).card + disjointCount B i = 4 := by
  have h := blockBalance B size linear degree i
  rw [noExc, empty_inter, card_empty, Nat.add_zero] at h
  have e : (reg B \ C) ∩ B i = reg B ∩ B i := by
    ext y
    rw [mem_inter, mem_inter, mem_sdiff]
    exact ⟨fun a => ⟨a.1.1, a.2⟩,
      fun a => ⟨⟨a.1, fun hc => exteriorAvoid B C i hi y hc a.2⟩, a.2⟩⟩
  rw [e]
  exact h

private theorem missedTranspose (S T : Finset Pt) :
    (∑ y ∈ S, (T ∩ neighborhood B y).card) =
      ∑ x ∈ T, (S ∩ neighborhood B x).card := by
  simp only [← filterMiss, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  exact if_congr ⟨missSym B y x, missSym B x y⟩ rfl rfl

include size linear in
private theorem missesPerBlock (i : Ix) (hi : disjointCount B i = 0)
    (T : Finset Pt) (sub : T ⊆ reg B) :
    (∑ x ∈ T, ((T ∩ B i) ∩ neighborhood B x).card) ≤ (T \ B i).card := by
  have p (x : Pt) (hx : x ∈ T) :
      ((T ∩ B i) ∩ neighborhood B x).card ≤ if x ∉ B i then 1 else 0 := by
    refine le_trans (card_le_card (inter_subset_inter (inter_subset_right : T ∩ B i ⊆ B i)
      (Subset.refl (neighborhood B x)))) ?_
    rw [inter_comm]
    by_cases hm : x ∈ B i
    · rw [onPencil B x i hm]
      exact Nat.zero_le _
    · rw [ite_eq_left hm, offPencilExact B size linear x (sub hx) i hm]
      have v : ((pencil B x).filter fun j => (B i ∩ B j).card = 0).card ≤
          disjointCount B i :=
        card_le_card (filter_subset_filter _ (subset_univ _))
      omega
  have w := sum_le_sum p
  rw [← card_filter] at w
  have e : (T.filter fun x => x ∉ B i) = T \ B i := by ext x; simp
  rwa [e] at w


/- Let A be the external regulars on i. For g_i = 0 the four members
of A need eight regular misses. The seven other external regulars
supply at most seven, so a member of A misses the clique. -/
include size linear degree hcap cl hc in
private theorem chargeExterior (noExc : exc B = ∅) (i : Ix) (hi : i ∈ exterior B C) :
    1 ≤ disjointCount B i + ∑ y ∈ (reg B \ C) ∩ B i, insideMiss B C y := by
  by_cases hg : disjointCount B i = 0
  · let T := reg B \ C
    let A := T ∩ B i
    have ta : T.card = 11 := elevenRegular B size degree C cl hc noExc
    have ca : A.card = 4 := by
      have h := exteriorBalance B size linear degree C noExc i hi
      rw [hg, Nat.add_zero] at h
      exact h
    have above : (∑ y ∈ A, (T ∩ neighborhood B y).card) ≤ 7 := by
      have ct := card_sdiff_add_card_inter T (B i)
      change (T \ B i).card + A.card = T.card at ct
      rw [missedTranspose]
      exact le_trans (missesPerBlock B size linear i hg T sdiff_subset) (by omega)
    have below : (∑ _y ∈ A, (2 : ℕ)) ≤ ∑ y ∈ A,
        ((T ∩ neighborhood B y).card + insideMiss B C y) := by
      refine sum_le_sum ?_
      intro y hy
      have yr : y ∈ reg B := (mem_sdiff.mp (mem_inter.mp hy).1).1
      have e : (reg B ∩ neighborhood B y) \ (C ∩ neighborhood B y) =
          T ∩ neighborhood B y := by
        ext z
        simp only [T, mem_sdiff, mem_inter]
        exact ⟨fun a => ⟨⟨a.1.1, fun hc => a.2 ⟨hc, a.1.2⟩⟩, a.1.2⟩,
          fun a => ⟨⟨a.1.1, a.2⟩, fun h => a.1.2 h.1⟩⟩
      unfold insideMiss
      rw [← e, card_sdiff_add_card_eq_card (inter_subset_inter cl.reg (Subset.refl _))]
      exact twoMisses B size linear degree hcap y yr
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, ca, sum_add_distrib] at below
    change 1 ≤ disjointCount B i + ∑ y ∈ A, insideMiss B C y
    omega
  · omega

private theorem exteriorTranspose (T : Finset Pt) (w : Pt → ℕ) :
    (∑ i ∈ exterior B C, ∑ y ∈ T ∩ B i, w y) =
      ∑ y ∈ T, outsideDegree B C y * w y := by
  have t := weightedIncidences (exterior B C) T (pencil B) w
  have hf (i : Ix) : (T.filter fun y => i ∈ pencil B y) = T ∩ B i := by
    ext y
    simp [pencil]
  simp only [hf] at t
  exact t

include size linear degree hcap cl hc in
theorem noFiveOrdinary (noExc : exc B = ∅) : False := by
  let T := reg B \ C
  let E := exterior B C
  let g := ∑ i ∈ E, disjointCount B i
  let n := insideMiss B C
  have ce : E.card = 3 := threeExterior B C cl hc
  have ct : T.card = 11 := elevenRegular B size degree C cl hc noExc
  have ep (y : Pt) (hy : y ∈ T) : outsideDegree B C y = 1 + n y := by
    obtain ⟨hr, hy⟩ := mem_sdiff.mp hy
    have d : (pencil B y).card = 6 := (mem_filter.mp hr).2
    have e := outsideDegreeEq B linear C cl y hy
    unfold n
    omega
  have inc : (∑ y ∈ T, outsideDegree B C y) = ∑ i ∈ E, (T ∩ B i).card := by
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      using! (exteriorTranspose B C T (fun _ => 1)).symm
  have total : (∑ y ∈ T, (1 + n y)) + g = ∑ _i ∈ E, (4 : ℕ) := by
    rw [← sum_congr rfl ep, inc]
    unfold g
    rw [← sum_add_distrib]
    exact sum_congr rfl (exteriorBalance B size linear degree C noExc)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ct, ce] at total
  have lower : (∑ _i ∈ E, (1 : ℕ)) ≤ ∑ i ∈ E,
      (disjointCount B i + ∑ y ∈ T ∩ B i, n y) :=
    sum_le_sum (chargeExterior B size linear degree hcap C cl hc noExc)
  rw [sum_add_distrib, exteriorTranspose B C T n, sum_const, nsmul_eq_mul, Nat.cast_id, ce] at lower
  have upper : (∑ y ∈ T, outsideDegree B C y * n y) ≤ 2 * ∑ y ∈ T, n y := by
    rw [mul_sum]
    refine sum_le_sum ?_
    intro y hy
    have t := mem_sdiff.mp hy
    have one : n y ≤ 1 := insideMissRegular B size linear C cl y t.1 t.2
    exact Nat.mul_le_mul_right _ (by rw [ep y hy]; omega)
  change 3 * 1 ≤ g + ∑ y ∈ T, outsideDegree B C y * n y at lower
  omega


/- A repeated point belongs to at least two exterior blocks. -/
private def repeated : Finset Pt := univ.filter (fun y => 2 ≤ outsideDegree B C y)

private theorem exteriorSum (T : Finset Pt) :
    (∑ y ∈ T, outsideDegree B C y) = ∑ i ∈ exterior B C, (T ∩ B i).card := by
  simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    using! (exteriorTranspose B C T (fun _ => 1)).symm

include size linear degree cl hc in
private theorem repeatedInPair (x : Pt) (hx : x ∈ C) :
    ∃ t ∈ wSet B C x, t ∈ repeated B C := by
  have c := wSetCard B size linear degree C cl x hx
  have e := threeExterior B C cl hc
  by_contra bad
  have bound : (∑ y ∈ wSet B C x, outsideDegree B C y) ≤ ∑ _y ∈ wSet B C x, (1 : ℕ) := by
    refine sum_le_sum ?_
    intro y hy
    by_contra h
    exact bad ⟨y, hy, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
  have need : (∑ _i ∈ exterior B C, (1 : ℕ)) ≤
      ∑ i ∈ exterior B C, (wSet B C x ∩ B i).card :=
    sum_le_sum (exteriorMeets B size linear C cl x hx)
  rw [exteriorSum] at bound
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at need bound
  omega

include linear cl hc in
private theorem repeatedCard : (repeated B C).card ≤ 3 := by
  let E := exterior B C
  let R := repeated B C
  have ce : E.card = 3 := threeExterior B C cl hc
  have onBlock (i : Ix) (hi : i ∈ E) : (R ∩ B i).card ≤ 2 := by
    have lower : (∑ _y ∈ R ∩ B i, (1 : ℕ)) ≤
        ∑ y ∈ R ∩ B i, ((E.erase i).filter fun k => y ∈ B k).card := by
      refine sum_le_sum ?_
      intro y hy
      have two : 2 ≤ (E ∩ pencil B y).card := (mem_filter.mp (mem_inter.mp hy).1).2
      obtain ⟨k, hk, ne⟩ := exists_mem_ne two i
      exact one_le_card.mpr ⟨k, mem_filter.mpr ⟨mem_erase.mpr
        ⟨ne, (mem_inter.mp hk).1⟩, (mem_filter.mp (mem_inter.mp hk).2).2⟩⟩
    have upper : (∑ k ∈ E.erase i, ((R ∩ B i) ∩ B k).card) ≤
        ∑ _k ∈ E.erase i, (1 : ℕ) := by
      refine sum_le_sum ?_
      intro k hk
      exact le_trans (card_le_card (inter_subset_inter inter_subset_right (Subset.refl _)))
        (linear i k (mem_erase.mp hk).1.symm)
    have t := weightedIncidences (R ∩ B i) (E.erase i) B (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_erase_of_mem hi, ce] at lower upper t
    exact lower.trans (le_trans t.le upper)
  have mass : (∑ _y ∈ R, (2 : ℕ)) ≤ ∑ y ∈ R, outsideDegree B C y :=
    sum_le_sum fun y hy => (mem_filter.mp hy).2
  have bound : (∑ i ∈ E, (R ∩ B i).card) ≤ ∑ _i ∈ E, (2 : ℕ) := sum_le_sum onBlock
  rw [exteriorSum] at mass
  change (∑ _y ∈ R, (2 : ℕ)) ≤ ∑ i ∈ E, (R ∩ B i).card at mass
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, ce] at mass bound
  change R.card ≤ 3
  omega

include size linear degree cl hc in
private theorem repeatedAvoiding (y : Pt) (hy : y ∉ C) :
    ∃ x ∈ C, y ∉ wSet B C x ∧ ∃ t ∈ wSet B C x, t ∈ repeated B C := by
  have ee := outsideDegreeEq B linear C cl y hy
  have le : outsideDegree B C y ≤ 3 :=
    le_trans (card_le_card inter_subset_left) (le_of_eq (threeExterior B C cl hc))
  have s := card_sdiff_add_card_inter C (neighborhood B y)
  have d := (degree y).1
  unfold insideMiss at ee
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (C \ neighborhood B y).card by omega)
  obtain ⟨cx, nx⟩ := mem_sdiff.mp hx
  exact ⟨x, cx, fun h => nx (mem_filter.mpr ⟨mem_univ _, ((memWSet B C x y).mp h).2⟩),
    repeatedInPair B size linear degree C cl hc x cx⟩

include size linear degree cl hc in
theorem exteriorAtMostTwo (y : Pt) (hy : y ∉ C) : outsideDegree B C y ≤ 2 := by
  obtain ⟨x, _, hn, t, ht, hr⟩ := repeatedAvoiding B size linear degree C cl hc y hy
  have ne : y ≠ t := fun e => hn (e ▸ ht)
  let E := exterior B C
  let Y := E ∩ pencil B y
  let T := E ∩ pencil B t
  have c : (Y ∪ T).card ≤ 3 := le_trans
    (card_le_card (union_subset inter_subset_left inter_subset_left))
    (le_of_eq (threeExterior B C cl hc))
  have l : (Y ∩ T).card ≤ 1 :=
    le_trans (card_le_card (inter_subset_inter inter_subset_right inter_subset_right))
      (dualLinear B linear y t ne)
  have two : 2 ≤ T.card := (mem_filter.mp hr).2
  have := card_union_add_card_inter Y T
  change Y.card ≤ 2
  omega


include size linear degree cl hc in
theorem partnerCover (x : Pt) (hx : x ∈ C) (y : Pt) (hy : y ∈ wSet B C x) :
    ∃ t ∈ wSet B C x, y ≠ t ∧ exterior B C \ pencil B y ⊆ pencil B t := by
  have cw := wSetCard B size linear degree C cl x hx
  have two : 1 < (wSet B C x).card := by omega
  obtain ⟨t, ht, hty⟩ := exists_mem_ne two y
  refine ⟨t, ht, hty.symm, ?_⟩
  intro i hi
  obtain ⟨he, hn⟩ := mem_sdiff.mp hi
  obtain ⟨w, hw⟩ := one_le_card.mp (exteriorMeets B size linear C cl x hx i he)
  obtain ⟨hw, iw⟩ := mem_inter.mp hw
  have ne : w ≠ y := fun eq => hn (mem_filter.mpr ⟨mem_univ _, eq ▸ iw⟩)
  have one : ((wSet B C x).erase y).card ≤ 1 := by
    rw [card_erase_of_mem hy]
    omega
  have eq := card_le_one.mp one _ (mem_erase.mpr ⟨ne, hw⟩) _ (mem_erase.mpr ⟨hty, ht⟩)
  exact mem_filter.mpr ⟨mem_univ _, eq ▸ iw⟩

include degree cl in
private theorem partnerRegular (x : Pt) (low : h B x ≤ 2) (y : Pt) (hy : y ∈ wSet B C x)
    (ey : y ∈ exc B) (t : Pt) (ht : t ∈ wSet B C x) (ne : y ≠ t) :
    t ∈ reg B := by
  have ey' : (pencil B y).card = 4 := (mem_filter.mp ey).2
  have hw : (∑ z ∈ ({y,t} : Finset Pt), deficit B z) ≤ ∑ z ∈ wSet B C x, deficit B z :=
    sum_le_sum_of_subset_of_nonneg (insert_subset hy (singleton_subset_iff.mpr ht))
      (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using ne), sum_singleton, wSetWeight B C cl] at hw
  unfold deficit at hw
  exact mem_filter.mpr ⟨mem_univ _, by have := (degree t).2; omega⟩

include size linear cl in
private theorem uniqueRegularPair (t : Pt) (tr : t ∈ reg B) (x : Pt) (hx : x ∈ C)
    (ht : t ∈ wSet B C x) (z : Pt) (hz : z ∈ C) (htz : t ∈ wSet B C z) : x = z := by
  have m := (memWSet B C x t).mp ht
  have m' := (memWSet B C z t).mp htz
  exact card_le_one.mp (insideMissRegular B size linear C cl t tr m.1)
    _ (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, m.2⟩⟩)
    _ (mem_inter.mpr ⟨hz, mem_filter.mpr ⟨mem_univ _, m'.2⟩⟩)

include linear cl hc in
private theorem regularPartnerRepeated (t : Pt) (tr : t ∈ reg B) (x : Pt) (hx : x ∈ C)
    (ht : t ∈ wSet B C x) : t ∈ repeated B C := by
  have m := (memWSet B C x t).mp ht
  have one : 1 ≤ insideMiss B C t :=
    one_le_card.mpr ⟨x, mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, m.2⟩⟩⟩
  have d : (pencil B t).card = 6 := (mem_filter.mp tr).2
  have e := outsideDegreeEq B linear C cl t m.1
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

include highCommon cl hc in
private theorem manyLow (y : Pt) (hy : y ∉ C) :
    insideMiss B C y ≤ ((C ∩ neighborhood B y).filter fun x => h B x ≤ 2).card + 1 := by
  let T := C ∩ neighborhood B y
  have one : (T.filter fun x => ¬ h B x ≤ 2).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    obtain ⟨hxt, highx⟩ := mem_filter.mp hx
    obtain ⟨hzt, highz⟩ := mem_filter.mp hz
    obtain ⟨cx, nx⟩ := mem_inter.mp hxt
    obtain ⟨cz, nz⟩ := mem_inter.mp hzt
    by_contra ne
    have common := wSetCommon B C cl highCommon x cx z cz ne (by omega) (by omega)
    have pos : 1 ≤ (wSet B C x ∩ wSet B C z).card :=
      one_le_card.mpr ⟨y, mem_inter.mpr
        ⟨(memWSet B C x y).mpr ⟨hy, (mem_filter.mp nx).2⟩,
         (memWSet B C z y).mpr ⟨hy, (mem_filter.mp nz).2⟩⟩⟩
    omega
  have := card_filter_add_card_filter_not (s := T) (fun x => h B x ≤ 2)
  change T.card ≤ (T.filter fun x => h B x ≤ 2).card + 1
  omega

include size linear degree highCommon cl hc in
private theorem exceptionalAtLeastTwo (y : Pt) (ey : y ∈ exc B) (hy : y ∉ C) :
    2 ≤ outsideDegree B C y := by
  have d : (pencil B y).card = 4 := (mem_filter.mp ey).2
  have e := outsideDegreeEq B linear C cl y hy
  let T := C ∩ neighborhood B y
  let U := T.filter fun x => h B x ≤ 2
  have lowu : insideMiss B C y ≤ U.card + 1 := manyLow B highCommon C cl hc y hy
  have ce := threeExterior B C cl hc
  have cover := card_sdiff_add_card_inter (exterior B C) (pencil B y)
  change (exterior B C \ pencil B y).card + outsideDegree B C y = _ at cover
  have w (x : Pt) (hx : x ∈ T) : y ∈ wSet B C x :=
    (memWSet B C x y).mpr ⟨hy, (mem_filter.mp (mem_inter.mp hx).2).2⟩
  have pos : 1 ≤ outsideDegree B C y := by
    obtain ⟨x, hx⟩ := one_le_card.mp (show 1 ≤ T.card by change 1 ≤ insideMiss B C y; omega)
    obtain ⟨t, ht, _, sub⟩ := partnerCover B size linear degree C cl hc x (mem_inter.mp hx).1 y (w x hx)
    have tnot : t ∉ C := (mem_sdiff.mp ht).2
    have le : (exterior B C \ pencil B y).card ≤ outsideDegree B C t :=
      card_le_card (subset_inter sdiff_subset sub)
    have := exteriorAtMostTwo B size linear degree C cl hc t tnot
    omega
  obtain ⟨x, hx⟩ := one_le_card.mp (show 1 ≤ U.card by omega)
  obtain ⟨xt, low⟩ := mem_filter.mp hx
  have xc := (mem_inter.mp xt).1
  obtain ⟨t, ht, ne, sub⟩ := partnerCover B size linear degree C cl hc x xc y (w x xt)
  have tr := partnerRegular B degree C cl x low y (w x xt) ey t ht ne
  obtain ⟨z, zt, nz⟩ := exists_mem_ne (show 1 < T.card by change 1 < insideMiss B C y; omega) x
  have zc := (mem_inter.mp zt).1
  obtain ⟨u, hu, _, su⟩ := partnerCover B size linear degree C cl hc z zc y (w z zt)
  have nt : t ≠ u := fun eq => nz
    (uniqueRegularPair B size linear C cl t tr z zc (eq ▸ hu) x xc ht)
  have lim : (exterior B C \ pencil B y).card ≤ 1 :=
    (card_le_card (subset_inter sub su)).trans (dualLinear B linear t u nt)
  omega


/- The exceptional point and two distinct regular partners already use
the full capacity for repeated points. A pair avoiding the exceptional
point requires a fourth repeated point. -/
include size linear degree highCommon cl hc in
private theorem noFiveExceptional (y : Pt) (ey : y ∈ exc B) : False := by
  have d : (pencil B y).card = 4 := (mem_filter.mp ey).2
  have hy : y ∉ C := fun cy => by
    have : (pencil B y).card = 6 := (mem_filter.mp (cl.reg cy)).2
    omega
  have two := exceptionalAtLeastTwo B size linear degree highCommon C cl hc y ey hy
  have ry : y ∈ repeated B C := mem_filter.mpr ⟨mem_univ _, two⟩
  have e := outsideDegreeEq B linear C cl y hy
  let T := C ∩ neighborhood B y
  let U := T.filter fun x => h B x ≤ 2
  have low : insideMiss B C y ≤ U.card + 1 := manyLow B highCommon C cl hc y hy
  obtain ⟨x, hx, z, hz, xz⟩ := one_lt_card.mp (show 1 < U.card by omega)
  have partner (a : Pt) (ha : a ∈ U) :
      a ∈ C ∧ y ∈ wSet B C a ∧
        ∃ t ∈ wSet B C a, y ≠ t ∧ t ∈ reg B ∧ t ∈ repeated B C := by
    obtain ⟨at', hlo⟩ := mem_filter.mp ha
    obtain ⟨ac, am⟩ := mem_inter.mp at'
    have aw := (memWSet B C a y).mpr ⟨hy, (mem_filter.mp am).2⟩
    obtain ⟨t, ht, ne, _⟩ := partnerCover B size linear degree C cl hc a ac y aw
    have tr := partnerRegular B degree C cl a hlo y aw ey t ht ne
    exact ⟨ac, aw, t, ht, ne, tr, regularPartnerRepeated B linear C cl hc t tr a ac ht⟩
  obtain ⟨xc, yx, t, tx, yt, tr, rt⟩ := partner x hx
  obtain ⟨zc, yz, u, uz, yu, ur, ru⟩ := partner z hz
  obtain ⟨b, bc, yb, v, vb, rv⟩ := repeatedAvoiding B size linear degree C cl hc y hy
  have yv : y ≠ v := fun eq => yb (eq ▸ vb)
  have tu : t ≠ u := fun eq =>
    xz (uniqueRegularPair B size linear C cl t tr x xc tx z zc (eq ▸ uz))
  have tv : t ≠ v := fun eq =>
    yb ((uniqueRegularPair B size linear C cl t tr x xc tx b bc (eq ▸ vb)) ▸ yx)
  have uv : u ≠ v := fun eq =>
    yb ((uniqueRegularPair B size linear C cl u ur z zc uz b bc (eq ▸ vb)) ▸ yz)
  have four : ({y,t,u,v} : Finset Pt).card = 4 := by simp [yt, yu, yv, tu, tv, uv]
  have sub : ({y,t,u,v} : Finset Pt) ⊆ repeated B C :=
    insert_subset ry (insert_subset rt (insert_subset ru (singleton_subset_iff.mpr rv)))
  have le := card_le_card sub
  have := repeatedCard B linear C cl hc
  omega

include size linear degree highCommon hcap cl hc in
theorem excludeFive : False := by
  by_cases noExc : exc B = ∅
  · exact noFiveOrdinary B size linear degree hcap C cl hc noExc
  obtain ⟨y, ey⟩ := nonempty_iff_ne_empty.mpr noExc
  exact noFiveExceptional B size linear degree highCommon C cl hc y ey

end Packing43

