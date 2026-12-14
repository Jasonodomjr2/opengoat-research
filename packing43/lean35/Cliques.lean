import Base

/- Jasonodomjr2 with ChatGPT. A maximal clique of mutually missed
regular points, the remaining blocks, and incidence identities. -/
namespace Packing43
open Finset

structure Clique (B : Blocks) (C : Finset Pt) : Prop where
  reg : C ⊆ Packing43.reg B
  miss : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → missed B x y
  maximal : ∀ y ∈ Packing43.reg B, y ∉ C → ∃ x ∈ C, ¬ missed B x y

def exterior (B : Blocks) (C : Finset Pt) : Finset Ix :=
  univ.filter fun i => (C ∩ B i).card = 0
def wSet (B : Blocks) (C : Finset Pt) (x : Pt) := neighborhood B x \ C
def outsideDegree (B : Blocks) (C : Finset Pt) (y : Pt) :=
  (exterior B C ∩ pencil B y).card
def insideMiss (B : Blocks) (C : Finset Pt) (y : Pt) :=
  (C ∩ neighborhood B y).card

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
  (C : Finset Pt) (cl : Clique B C)
  (highCommon : ∀ x ∈ reg B, ∀ y ∈ reg B, missed B x y →
    3 ≤ h B x → 3 ≤ h B y → (neighborhood B x ∩ neighborhood B y).card ≤ 3)


theorem exteriorAvoid (i : Ix) (hi : i ∈ exterior B C) (y : Pt) (hy : y ∈ C) :
    y ∉ B i := by
  intro h
  exact (card_ne_zero.mpr ⟨y, mem_inter.mpr ⟨hy, h⟩⟩) (mem_filter.mp hi).2

include cl in
theorem cliqueBlock (i : Ix) : (C ∩ B i).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra ne
  have m := cl.miss x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 ne
  exact card_ne_zero.mpr ⟨i, mem_inter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hx).2⟩,
      mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hy).2⟩⟩⟩ m

include cl in
theorem exteriorCount (I : Finset Ix) :
    (exterior B C ∩ I).card + (∑ i ∈ I, (C ∩ B i).card) = I.card := by
  have hf : exterior B C ∩ I = I.filter fun i => (C ∩ B i).card = 0 := by
    ext i
    simp [exterior, and_comm]
  rw [hf, card_filter, ← sum_add_distrib]
  have main : ∀ i ∈ I, (if (C ∩ B i).card = 0 then 1 else 0) + (C ∩ B i).card = 1 := by
    intro i _
    have := cliqueBlock B C cl i
    split <;> omega
  simpa only [nsmul_eq_mul, Nat.cast_id, mul_one] using sum_eq_card_nsmul main

include cl in
theorem exteriorCard : (exterior B C).card + 6 * C.card = 33 := by
  have h := exteriorCount B C cl univ
  rw [inter_univ, card_fin] at h
  have w := weightedIncidences C univ B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at w
  have p : ∀ x ∈ C, (univ.filter fun i => x ∈ B i).card = 6 :=
    fun _ hx => (mem_filter.mp (cl.reg hx)).2
  rw [sum_eq_card_nsmul p, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] at w
  rw [w]
  exact h


include size linear degree cl in
theorem wSetCard (x : Pt) (hx : x ∈ C) : (wSet B C x).card + C.card = 7 := by
  have h : neighborhood B x ∩ C = C.erase x := by
    ext y
    rw [mem_inter, mem_erase]
    constructor
    · rintro ⟨hy, hc⟩
      exact ⟨fun e => missIrr B degree x (e ▸ (mem_filter.mp hy).2), hc⟩
    · rintro ⟨hn, hc⟩
      exact ⟨mem_filter.mpr ⟨mem_univ _, cl.miss x hx y hc hn.symm⟩, hc⟩
  have h2 := card_sdiff_add_card_inter (neighborhood B x) C
  rw [h, sizeSix B size linear x (cl.reg hx), card_erase_of_mem hx] at h2
  have := card_pos.mpr ⟨x, hx⟩
  unfold wSet
  omega

include size linear cl in
theorem exteriorMeets (x : Pt) (hx : x ∈ C) (i : Ix) (hi : i ∈ exterior B C) :
    1 ≤ (wSet B C x ∩ B i).card := by
  obtain ⟨y, hy⟩ := one_le_card.mp
    (offPencil B size linear x (cl.reg hx) i (exteriorAvoid B C i hi x hx))
  obtain ⟨h1, h2⟩ := mem_inter.mp hy
  exact one_le_card.mpr ⟨y, mem_inter.mpr
    ⟨mem_sdiff.mpr ⟨h1, fun hc => exteriorAvoid B C i hi y hc h2⟩, h2⟩⟩

include linear cl in
theorem outsideDegreeEq (y : Pt) (hy : y ∉ C) :
    outsideDegree B C y + C.card = (pencil B y).card + insideMiss B C y := by
  have h := exteriorCount B C cl (pencil B y)
  have w := weightedIncidences C (pencil B y) B (fun _ => 1)
  have hf (x : Pt) : ((pencil B y).filter fun i => x ∈ B i) = pencil B y ∩ pencil B x := by
    ext i
    simp [pencil]
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, hf] at w
  have e : (∑ x ∈ C, ((pencil B y ∩ pencil B x).card +
      if missed B y x then 1 else 0)) = ∑ _x ∈ C, (1 : ℕ) := by
    refine sum_congr rfl ?_
    intro x hx
    have := dualLinear B linear y x (fun eq => hy (eq ▸ hx))
    unfold missed
    split <;> omega
  rw [sum_add_distrib, ← sum_filter, filterMiss, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_id, Nat.cast_id, mul_one, mul_one, w] at e
  unfold outsideDegree insideMiss
  rw [← e, ← h, ← Nat.add_assoc]

include size linear cl in
theorem insideMissRegular (y : Pt) (hyr : y ∈ reg B) (hy : y ∉ C) :
    insideMiss B C y ≤ 1 := by
  obtain ⟨x, hx, hxy⟩ := cl.maximal y hyr hy
  refine card_le_one.mpr ?_
  intro a ha b hb
  obtain ⟨hac, ham⟩ := mem_inter.mp ha
  obtain ⟨hbc, hbm⟩ := mem_inter.mp hb
  have ay := missSym B y a (mem_filter.mp ham).2
  have by' := missSym B y b (mem_filter.mp hbm).2
  by_contra ab
  exact hxy (commonMiss B size linear x (cl.reg hx) y hyr (fun eq => hy (eq ▸ hx))
    a b ab (cl.miss a hac x hx (fun eq => hxy (eq ▸ ay))) ay
      (cl.miss b hbc x hx (fun eq => hxy (eq ▸ by'))) by')


include cl highCommon in
theorem wSetCommon (x : Pt) (hx : x ∈ C) (y : Pt) (hy : y ∈ C)
    (ne : x ≠ y) (h3x : 3 ≤ h B x) (h3y : 3 ≤ h B y) :
    (wSet B C x ∩ wSet B C y).card + C.card ≤ 5 := by
  have bound := highCommon x (cl.reg hx) y (cl.reg hy) (cl.miss x hx y hy ne) h3x h3y
  let T := (C.erase x).erase y
  have ct : T.card = C.card - 1 - 1 := by
    rw [show T = (C.erase x).erase y from rfl, card_erase_of_mem (mem_erase.mpr ⟨ne.symm, hy⟩),
      card_erase_of_mem hx]
  let N := neighborhood B x ∩ neighborhood B y
  have sub : T ⊆ N ∩ C := by
    intro z hz
    obtain ⟨ny, hh⟩ := mem_erase.mp hz
    obtain ⟨nx, cz⟩ := mem_erase.mp hh
    exact mem_inter.mpr ⟨mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, cl.miss x hx z cz nx.symm⟩,
       mem_filter.mpr ⟨mem_univ _, cl.miss y hy z cz ny.symm⟩⟩, cz⟩
  have hsub := card_le_card sub
  have heq : wSet B C x ∩ wSet B C y = N \ C := by
    ext z
    simp only [wSet, N, mem_inter, mem_sdiff]
    exact ⟨fun a => ⟨⟨a.1.1, a.2.1⟩, a.1.2⟩, fun a => ⟨⟨a.1.1, a.2⟩, a.1.2, a.2⟩⟩
  rw [heq]
  have := card_sdiff_add_card_inter N C
  change N.card ≤ 3 at bound
  omega


include cl in
theorem wSetWeight (x : Pt) : (∑ y ∈ wSet B C x, deficit B y) = h B x := by
  apply sum_subset sdiff_subset
  intro y hy hn
  have hc : y ∈ C := by
    by_contra he
    exact hn (mem_sdiff.mpr ⟨hy, he⟩)
  have e : (pencil B y).card = 6 := (mem_filter.mp (cl.reg hc)).2
  rw [deficit, e, Nat.sub_self]


theorem memWSet (x y : Pt) : y ∈ wSet B C x ↔ y ∉ C ∧ missed B y x := by
  constructor
  · intro hy
    obtain ⟨hn, hc⟩ := mem_sdiff.mp hy
    exact ⟨hc, missSym B x y (mem_filter.mp hn).2⟩
  · rintro ⟨hy, h⟩
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, missSym B y x h⟩, hy⟩

private def partialClique (B : Blocks) (T : Finset Pt) : Prop :=
  T ⊆ reg B ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → missed B x y

private theorem addClique {T : Finset Pt} (weak : partialClique B T)
    {y : Pt} (regy : y ∈ reg B) (all : ∀ x ∈ T, missed B x y) :
    partialClique B (insert y T) := by
  refine ⟨insert_subset regy weak.1, ?_⟩
  intro a ha b hb ab
  rcases mem_insert.mp ha with rfl | ha1 <;> rcases mem_insert.mp hb with rfl | hb
  · exact (ab rfl).elim
  · exact missSym B _ _ (all b hb)
  · exact all _ ha1
  · exact weak.2 _ ha1 _ hb ab

private theorem maximalClique (T : Finset Pt) (weak : partialClique B T) :
    ∃ C : Finset Pt, Clique B C ∧ T.card ≤ C.card := by
  classical
  let family := (univ : Finset (Finset Pt)).filter (partialClique B)
  have tm : T ∈ family := mem_filter.mpr ⟨mem_univ _, weak⟩
  obtain ⟨C, hc, hm⟩ := exists_max_image family card ⟨T, tm⟩
  have pc : partialClique B C := (mem_filter.mp hc).2
  refine ⟨C, ⟨pc.1, pc.2, ?_⟩, hm T tm⟩
  intro y hyr hy
  by_contra h
  have all : ∀ x ∈ C, missed B x y := by
    intro x hx
    by_contra m
    exact h ⟨x, hx, m⟩
  have le := hm (insert y C) (mem_filter.mpr ⟨mem_univ _, addClique B pc hyr all⟩)
  rw [card_insert_of_notMem hy] at le
  omega

include degree in
theorem cliqueOfQuad (bad : ¬noQuad B) :
    ∃ C : Finset Pt, Clique B C ∧ 4 ≤ C.card ∧ C.card ≤ 5 := by
  unfold noQuad at bad
  push Not at bad
  obtain ⟨x, hx, y, hy, z, hz, w, hw, xy, xz, xw, yz, yw, zw, _⟩ := bad
  have ne (a b : Pt) (m : missed B a b) : a ≠ b :=
    fun eq => missIrr B degree a (eq ▸ m)
  have h : partialClique B {x,y,z,w} := by
    refine addClique B ?_ hx ?_
    · refine addClique B ?_ hy ?_
      · refine addClique B ?_ hz ?_
        · exact ⟨singleton_subset_iff.mpr hw, by
            intro a ha b hb ab
            exact (ab ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim⟩
        · simpa only [mem_singleton, forall_eq] using missSym B _ _ zw
      · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨missSym B _ _ yz, missSym B _ _ yw⟩
    · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨missSym B _ _ xy, missSym B _ _ xz, missSym B _ _ xw⟩
  obtain ⟨C, hc, le⟩ := maximalClique B _ h
  have e : ({x,y,z,w} : Finset Pt).card = 4 := by
    simp [ne x y xy, ne x z xz, ne x w xw, ne y z yz, ne y w yw, ne z w zw]
  have := exteriorCard B C hc
  exact ⟨C, hc, e ▸ le, by omega⟩

end Packing43

