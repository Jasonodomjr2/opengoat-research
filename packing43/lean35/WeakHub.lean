import WeakGraph
import WeakMoment
import H3Small

/- Jasonodomjr2 with ChatGPT.
   A block with j = 3 leaves two vertices outside an independent
   four-set in the graph on the six missed points. -/
namespace Packing43
open Finset HThree

namespace Hub
variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (cap : ∀ y, (pencil B y).card ≤ 6)
  (pos : ∀ y, 1 ≤ (pencil B y).card)
  (x : Pt) (hx : x ∈ reg B)
  (I : Finset Pt)
  (sub : I ⊆ neighborhood B x)
  (ind : ∀ y ∈ I, ∀ z ∈ I, ¬ missed B y z)

include pos in
theorem irr (y : Pt) : y ∉ neighborhood B y := by
  intro h
  have t : missed B y y := (mem_filter.mp h).2
  rw [missed, inter_self] at t
  have := pos y
  omega

include cap in
theorem zero (y : Pt) : deficit B y = 0 ↔ y ∈ reg B := by
  simp only [deficit, reg, mem_filter, mem_univ, true_and]
  have := cap y
  omega

include size linear cap hx in
theorem forcedEdge {u v c : Pt} (ru : u ∈ reg B) (rv : v ∈ reg B)
    (hu : u ∈ neighborhood B x) (hv : v ∈ neighborhood B x) (ne : u ≠ v)
    (hc : c ∈ neighborhood B x) (cu : c ∈ neighborhood B u) (cv : c ∈ neighborhood B v) :
    missed B u v := by
  by_contra bad
  have t := localCommon B size linear cap x hx u (mem_inter.mpr ⟨ru, hu⟩) v hv ne bad
  rw [(zero B cap v).mpr rv] at t
  exact (card_pos.mpr ⟨c, mem_inter.mpr ⟨mem_inter.mpr ⟨hc, cu⟩, cv⟩⟩).not_ge t

include size linear cap hx sub ind in
theorem regularBound (u : Pt) (hu : u ∈ neighborhood B x) :
    ((I ∩ neighborhood B u) ∩ reg B).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy, ry⟩ := mem_inter.mp hy
  obtain ⟨hz, rz⟩ := mem_inter.mp hz
  obtain ⟨iy, uy⟩ := mem_inter.mp hy
  obtain ⟨iz, uz⟩ := mem_inter.mp hz
  by_contra ne
  exact ind y iy z iz (forcedEdge B size linear cap x hx ry rz
    (sub iy) (sub iz) ne hu (reverse B uy) (reverse B uz))

include cap in
theorem deficitSum (P : Finset Pt) :
    (P \ reg B).card ≤ ∑ y ∈ P, deficit B y := by
  have t : (∑ _y ∈ P \ reg B, (1 : ℕ)) ≤ ∑ y ∈ P \ reg B, deficit B y := by
    refine sum_le_sum ?_
    intro y hy
    have : deficit B y ≠ 0 := fun e => (mem_sdiff.mp hy).2 ((zero B cap y).mp e)
    omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at t
  exact t.trans (sum_le_sum_of_subset sdiff_subset)

theorem incidenceBound (P : Finset Pt) (sub : P ⊆ I) (bound : (P ∩ reg B).card ≤ 1) :
    P.card ≤ 1 + (I \ reg B).card := by
  have t := card_sdiff_add_card_inter P (reg B)
  have r : P \ reg B ⊆ I \ reg B :=
    fun _ h => mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have := card_le_card r
  omega

include size linear cap hx sub ind in
theorem mixed (v u : Pt) (hv : v ∈ neighborhood B x) (hu : u ∈ neighborhood B x)
    (ne : v ≠ u) (nv : v ∉ I) (rv : v ∈ reg B) (nu : u ∉ reg B)
    (mass : deficit B v + deficit B u + (∑ z ∈ I, deficit B z) = 3)
    (big : 3 ≤ (I ∩ neighborhood B u).card)
    (deg : 3 ≤ (I ∩ neighborhood B v).card + (if missed B v u then 1 else 0)) : False := by
  let A := I ∩ neighborhood B v
  let C := I ∩ neighborhood B u
  let L := I \ reg B
  change 3 ≤ C.card at big
  change 3 ≤ A.card + _ at deg
  have av : (A ∩ reg B).card ≤ 1 := regularBound B size linear cap x hx I sub ind v hv
  have cu : (C ∩ reg B).card ≤ 1 := regularBound B size linear cap x hx I sub ind u hu
  have fu : deficit B u ≠ 0 := fun e => nu ((zero B cap u).mp e)
  have ll : L.card ≤ ∑ z ∈ I, deficit B z := deficitSum B cap I
  have cLow : C \ reg B ⊆ L := fun _ h =>
    mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp h).1).1, (mem_sdiff.mp h).2⟩
  have ccount := card_sdiff_add_card_inter C (reg B)
  have lc := card_le_card cLow
  have incl : L ⊆ C := by rw [← eq_of_subset_of_card_le cLow (by omega)]; exact sdiff_subset
  have nei : missed B v u := by
    by_contra no
    rw [ite_eq_right no] at deg
    have small := localCommon B size linear cap x hx v (mem_inter.mpr ⟨rv, hv⟩) u hu ne no
    have aLow : A \ reg B ⊆ (neighborhood B x ∩ neighborhood B v) ∩ neighborhood B u := by
      intro z hz
      obtain ⟨m, n⟩ := mem_sdiff.mp hz
      obtain ⟨i, vz⟩ := mem_inter.mp m
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨sub i, vz⟩,
        (mem_inter.mp (incl (mem_sdiff.mpr ⟨i, n⟩))).2⟩
    have l := card_le_card aLow
    have t := card_sdiff_add_card_inter A (reg B)
    omega
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (C ∩ reg B).card by omega)
  obtain ⟨hy, ry⟩ := mem_inter.mp hy
  obtain ⟨iy, uy⟩ := mem_inter.mp hy
  have vy : y ∈ neighborhood B v := by
    have nevy : v ≠ y := fun e => nv (e.symm ▸ iy)
    exact mem_filter.mpr ⟨mem_univ _, forcedEdge B size linear cap x hx rv ry hv
      (sub iy) nevy hu (mem_filter.mpr ⟨mem_univ _, nei⟩) (reverse B uy)⟩
  have t := card_sdiff_add_card_inter A (reg B)
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (A \ reg B).card by
    rw [ite_eq_left nei] at deg
    omega)
  obtain ⟨az, nz⟩ := mem_sdiff.mp hz
  obtain ⟨iz, vz⟩ := mem_inter.mp az
  have uz := (mem_inter.mp (incl (mem_sdiff.mpr ⟨iz, nz⟩))).2
  have yz : y ≠ z := fun e => nz (e ▸ ry)
  have small := localCommon B size linear cap x hx y (mem_inter.mpr ⟨ry, sub iy⟩)
    z (sub iz) yz (ind y iy z iz)
  have le : ({v, u} : Finset Pt) ⊆ (neighborhood B x ∩ neighborhood B y) ∩ neighborhood B z :=
    insert_subset (mem_inter.mpr ⟨mem_inter.mpr ⟨hv, reverse B vy⟩, reverse B vz⟩)
      (singleton_subset_iff.mpr
        (mem_inter.mpr ⟨mem_inter.mpr ⟨hu, reverse B uy⟩, reverse B uz⟩))
  have fz := (card_le_card le).trans small
  rw [card_pair ne] at fz
  have rest := deficitSum B cap (I.erase z)
  have dif : I.erase z \ reg B = L.erase z := by
    ext q
    simp only [L, mem_erase, mem_sdiff, and_assoc]
  rw [dif, card_erase_of_mem (show z ∈ L from mem_sdiff.mpr ⟨iz, nz⟩)] at rest
  have sum := sum_erase_add I (deficit B) iz
  omega

include pos in
theorem pairDeg (v u : Pt) :
    (({v, u} : Finset Pt) ∩ neighborhood B v).card = if missed B v u then 1 else 0 := by
  have e : ({v, u} : Finset Pt) ∩ neighborhood B v = ({u} : Finset Pt) ∩ neighborhood B v := by
    ext z
    simp only [mem_inter, mem_insert, mem_singleton]
    exact ⟨fun h => ⟨h.1.resolve_left (fun m => irr B pos v (m ▸ h.2)), h.2⟩,
      fun h => ⟨Or.inr h.1, h.2⟩⟩
  rw [e]
  by_cases m : missed B v u
  · have h : u ∈ neighborhood B v := mem_filter.mpr ⟨mem_univ _, m⟩
    rw [inter_eq_left.mpr (singleton_subset_iff.mpr h), card_singleton, ite_eq_left m]
  · have t : u ∉ neighborhood B v := fun h => m (mem_filter.mp h).2
    rw [ite_eq_right m, card_eq_zero, ← disjoint_iff_inter_eq_empty]
    exact disjoint_singleton_left.mpr t

include size linear cap hx sub ind in
private theorem impossible (v u : Pt) (hv : v ∈ neighborhood B x) (hu : u ∈ neighborhood B x)
    (ne : v ≠ u) (nv : v ∉ I) (nu : u ∉ I) (four : I.card = 4)
    (mass : deficit B v + deficit B u + (∑ z ∈ I, deficit B z) = 3)
    (big : 6 ≤ (I ∩ neighborhood B v).card + (I ∩ neighborhood B u).card +
      (if missed B v u then 1 else 0))
    (cv : v ∈ reg B → (I ∩ neighborhood B v).card + (if missed B v u then 1 else 0) ≤ 3)
    (cu : u ∈ reg B → (I ∩ neighborhood B u).card + (if missed B v u then 1 else 0) ≤ 3) :
    False := by
  have av := incidenceBound B I _ (inter_subset_left)
    (regularBound B size linear cap x hx I sub ind v hv)
  have au := incidenceBound B I _ (inter_subset_left)
    (regularBound B size linear cap x hx I sub ind u hu)
  have dl := deficitSum B cap I
  by_cases rv : v ∈ reg B
  · have tv := cv rv
    by_cases ru : u ∈ reg B
    · have tu := cu ru
      have not : ¬ missed B v u := by intro h; rw [ite_eq_left h] at big tv tu; omega
      have s := localCommon B size linear cap x hx v (mem_inter.mpr ⟨rv, hv⟩) u hu ne not
      have p : (I ∩ neighborhood B v) ∩ (I ∩ neighborhood B u) ⊆
          (neighborhood B x ∩ neighborhood B v) ∩ neighborhood B u := by
        intro z hz
        obtain ⟨a, b⟩ := mem_inter.mp hz
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨sub (mem_inter.mp a).1, (mem_inter.mp a).2⟩,
          (mem_inter.mp b).2⟩
      have q := (card_le_card p).trans s
      have z := (zero B cap u).mpr ru
      have f := card_union_add_card_inter (I ∩ neighborhood B v) (I ∩ neighborhood B u)
      have l : ((I ∩ neighborhood B v) ∪ (I ∩ neighborhood B u)).card ≤ I.card :=
        card_le_card (union_subset inter_subset_left inter_subset_left)
      omega
    · have n := (zero B cap u).not.mpr ru
      exact mixed B size linear cap x hx I sub ind v u hv hu ne nv rv ru mass
        (by omega) (by omega)
  · have n := (zero B cap v).not.mpr rv
    by_cases ru : u ∈ reg B
    · have tu := cu ru
      have eq : (if missed B u v then 1 else 0) = (if missed B v u then 1 else 0) :=
        if_congr ⟨missSym B u v, missSym B v u⟩ rfl rfl
      exact mixed B size linear cap x hx I sub ind u v hu hv ne.symm nu ru rv (by omega)
        (by omega) (by omega)
    · have m := (zero B cap u).not.mpr ru
      split at big <;> omega

include size linear cap pos hx sub ind in
theorem exclude (four : I.card = 4) (three : h B x = 3)
    (many : 12 ≤ edge B (neighborhood B x) (neighborhood B x))
    (sp : ∀ y ∈ reg B, missed B x y → (neighborhood B x ∩ neighborhood B y).card ≤ 3) :
    False := by
  have two : (neighborhood B x \ I).card = 2 := by
    rw [card_sdiff_of_subset sub, sizeSix B size linear x hx, four]
  obtain ⟨v, u, ne, rest⟩ := card_eq_two.mp two
  have cover := sdiff_union_of_subset sub
  rw [rest] at cover
  have hv := mem_sdiff.mp (show v ∈ neighborhood B x \ I by rw [rest]; simp)
  have hu := mem_sdiff.mp (show u ∈ neighborhood B x \ I by rw [rest]; simp)
  have dis : Disjoint ({v, u} : Finset Pt) I := by
    rw [← rest]
    exact sdiff_disjoint
  have pair (y : Pt) (hy : y ∈ reg B) (my : y ∈ neighborhood B x) :
      (I ∩ neighborhood B y).card + (({v, u} : Finset Pt) ∩ neighborhood B y).card ≤ 3 := by
    have t := sp y hy (mem_filter.mp my).2
    rw [← cover, union_inter_distrib_right, card_union_of_disjoint
      (dis.mono inter_subset_left inter_subset_left)] at t
    omega
  have ev := pairDeg B pos v u
  have eu := pairDeg B pos u v
  rw [pair_comm u v, if_congr (show missed B u v ↔ missed B v u from
    ⟨missSym B u v, missSym B v u⟩) rfl rfl] at eu
  apply impossible B size linear cap x hx I sub ind v u hv.1 hu.1 ne hv.2 hu.2 four
  · unfold h at three
    rw [← cover, sum_union dis, sum_pair ne] at three
    exact three
  · have empty : edge B I I = 0 := by
      refine sum_eq_zero ?_
      intro y hy
      refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
      intro z hz
      exact ind y hy z (mem_inter.mp hz).1 (mem_filter.mp (mem_inter.mp hz).2).2
    rw [parts B _ _ _ dis cover, empty] at many
    unfold edge at many
    rw [sum_pair ne, sum_pair ne, ev, eu] at many
    omega
  · intro rv
    rw [← ev]
    exact pair v rv hv.1
  · intro ru
    rw [← eu]
    exact pair u ru hu.1
end Hub

theorem excludeHub (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (cap : ∀ y, (pencil B y).card ≤ 6)
    (pos : ∀ y, 1 ≤ (pencil B y).card)
    (x : Pt) (hx : x ∈ reg B)
    (three : h B x = 3) (num : (kept B x).card = 23)
    (sp : ∀ y ∈ reg B, missed B x y → (neighborhood B x ∩ neighborhood B y).card ≤ 3)
    (hub : ∃ i, 3 ≤ j B x i) : False := by
  have d := keptCard B size linear cap x hx
  have dt : delta B x = 2 := by omega
  obtain ⟨i, hi⟩ := hub
  have p := deltaPoint B x i
  have card : (neighborhood B x ∩ B i).card = 4 := by unfold j at hi p; omega
  have ind : ∀ y ∈ neighborhood B x ∩ B i, ∀ z ∈ neighborhood B x ∩ B i, ¬ missed B y z := by
    intro y hy z hz
    exact card_ne_zero.mpr ⟨i, mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hy).2⟩,
       mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hz).2⟩⟩⟩
  have moment := weakPairIdentity B size linear cap pos x hx
  have up := chooseDelta B x dt.le
  rw [ite_eq_left dt] at up
  change 2 * (6 + h B x) = edge B (neighborhood B x) (neighborhood B x) + 2 * (∑ i, (j B x i).choose 2) at moment
  exact Hub.exclude B size linear cap pos x hx _ inter_subset_left ind card three
    (by omega) sp

end Packing43
