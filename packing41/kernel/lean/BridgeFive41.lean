import Bridge41
import MaskCalc41
/-
  BridgeFive41: the five-pencil lemma for packings (obligation O3).  (Jasonodomjr2 / Claude.)

  In a 27-block packing without disjoint pairs, take a block `B` with five points of degree five.
  Two of them give the chart; the classes of the other three are sets of four full rows, and a block
  through a sixth point of `B` is one more full row.  `five_pencil_chart` forbids this.
-/
namespace FortyOne
open Finset

variable {F : Fam P} {B : Finset P}

/-- Index of the catalogue row whose mask is the mask of the block `A` (0 if there is none). -/
noncomputable def idxOf (φ : Pts B ≃ Fin 34) (A : Finset P) : ℕ := by
  classical
  exact if h : ∃ v, v < 1944 ∧ C41.ptsOf v = mask φ A then Classical.choose h else 0

theorem idxOf_spec {φ : Pts B ≃ Fin 34} {A : Finset P} (h : ∃ v, v < 1944 ∧ C41.ptsOf v = mask φ A) :
    idxOf φ A < 1944 ∧ C41.ptsOf (idxOf φ A) = mask φ A := by
  classical
  unfold idxOf
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- A block through a point `z` of `B` other than the grid points which meets all grid blocks is a
    catalogue row. -/
theorem block_row {p p' : P} (h : Anchor F B p p') (φ : Pts B ≃ Fin 34) (hc : IsChart F B p p' φ)
    {A : Finset P} (hA : A ∈ F) (hne : A ≠ B) {z : P} (hzB : z ∈ B) (hzA : z ∈ A) (hzp : z ≠ p)
    (hzp' : z ≠ p') (hmeet : ∀ G ∈ F, G ≠ B → (p ∈ G ∨ p' ∈ G) → #(A ∩ G) ≠ 0) :
    idxOf φ A < 1944 ∧ C41.ptsOf (idxOf φ A) = mask φ A := by
  have hpA : p ∉ A := fun hp => hzp (eq_of_mem_B h.iso hA hne hzA hzB hp h.hp)
  have hpA' : p' ∉ A := fun hp => hzp' (eq_of_mem_B h.iso hA hne hzA hzB hp h.hp')
  exact idxOf_spec (mask_full h φ hc hA hne hpA hpA' hmeet)

theorem chartBridge : ChartBridge := by
  classical
  intro F hv hc hbad B hB h5
  -- no disjoint pairs
  have hpure : ∀ A ∈ F, ∀ C ∈ F, #(A ∩ C) ≠ 0 := by
    intro A hA C hC h0
    exact hbad ⟨(A, C), mem_filter.mpr ⟨mem_product.mpr ⟨hA, hC⟩, h0⟩⟩
  have hiso : Isolated F B := by
    refine ⟨hB, fun A hA hne => ?_⟩
    have h1 := hv.2 A hA B hB hne
    have h2 := hpure A hA B hB
    omega
  -- five points of degree five and a sixth point
  obtain ⟨p, hpD⟩ : (B.filter fun q => deg F q = 5).Nonempty := card_pos.mp (by omega)
  have c1 : 4 ≤ #((B.filter fun q => deg F q = 5).erase p) := by rw [card_erase_of_mem hpD]; omega
  obtain ⟨p', hp'D⟩ : ((B.filter fun q => deg F q = 5).erase p).Nonempty := card_pos.mp (by omega)
  have c2 : 3 ≤ #(((B.filter fun q => deg F q = 5).erase p).erase p') := by
    rw [card_erase_of_mem hp'D]; omega
  obtain ⟨a, haD⟩ : (((B.filter fun q => deg F q = 5).erase p).erase p').Nonempty :=
    card_pos.mp (by omega)
  have c3 : 2 ≤ #((((B.filter fun q => deg F q = 5).erase p).erase p').erase a) := by
    rw [card_erase_of_mem haD]; omega
  obtain ⟨b, hbD⟩ : ((((B.filter fun q => deg F q = 5).erase p).erase p').erase a).Nonempty :=
    card_pos.mp (by omega)
  have c4 : 1 ≤ #(((((B.filter fun q => deg F q = 5).erase p).erase p').erase a).erase b) := by
    rw [card_erase_of_mem hbD]; omega
  obtain ⟨c, hcD⟩ : (((((B.filter fun q => deg F q = 5).erase p).erase p').erase a).erase b).Nonempty :=
    card_pos.mp (by omega)
  simp only [mem_erase, mem_filter] at hpD hp'D haD hbD hcD
  obtain ⟨hpB, dp⟩ := hpD
  obtain ⟨hp'p, hp'B, dp'⟩ := hp'D
  obtain ⟨hap', hap, haB, da⟩ := haD
  obtain ⟨hba, hbp', hbp, hbB, db⟩ := hbD
  obtain ⟨hcb, hca, hcp', hcp, hcB, dc⟩ := hcD
  have hB7 := hv.1 B hB
  have c5 : 2 ≤ #(((((B.erase p).erase p').erase a).erase b).erase c) := by
    have e1 : #(B.erase p) = 6 := by rw [card_erase_of_mem hpB]; omega
    have e2 : #((B.erase p).erase p') = 5 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hp'p, hp'B⟩)]; omega
    have e3 : #(((B.erase p).erase p').erase a) = 4 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hap', mem_erase.mpr ⟨hap, haB⟩⟩)]; omega
    have e4 : #((((B.erase p).erase p').erase a).erase b) = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hba, mem_erase.mpr ⟨hbp', mem_erase.mpr ⟨hbp, hbB⟩⟩⟩)]; omega
    rw [card_erase_of_mem (mem_erase.mpr ⟨hcb, mem_erase.mpr ⟨hca, mem_erase.mpr ⟨hcp',
      mem_erase.mpr ⟨hcp, hcB⟩⟩⟩⟩)]
    omega
  obtain ⟨d, hdD⟩ : (((((B.erase p).erase p').erase a).erase b).erase c).Nonempty :=
    card_pos.mp (by omega)
  simp only [mem_erase] at hdD
  obtain ⟨hdc, hdb, hda, hdp', hdp, hdB⟩ := hdD
  -- a block through the sixth point
  have hBd : B ∈ pencil F d := mem_filter.mpr ⟨hB, hdB⟩
  have hd2 := (deg_bounds hv hc d).1
  obtain ⟨X, hX⟩ : ((pencil F d).erase B).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem hBd]; unfold deg at hd2; omega)
  obtain ⟨hXB, hX'⟩ := mem_erase.mp hX
  obtain ⟨hXF, hdX⟩ := mem_filter.mp hX'
  -- the chart
  have hanchor : Anchor F B p p' :=
    ⟨hv, hiso, hpB, hp'B, fun e => hp'p e.symm, dp, dp', fun G hG H hH _ _ => hpure G hG H hH⟩
  obtain ⟨φ, hchart⟩ := chart_exists hanchor
  have row : ∀ {A : Finset P} {z : P}, A ∈ F → A ≠ B → z ∈ B → z ∈ A → z ≠ p → z ≠ p' →
      idxOf φ A < 1944 ∧ C41.ptsOf (idxOf φ A) = mask φ A := fun hA hne hzB hzA hzp hzp' =>
    block_row hanchor φ hchart hA hne hzB hzA hzp hzp' (fun G hG _ _ => hpure _ hA G hG)
  -- one class of four rows
  have cls : ∀ z : P, z ∈ B → z ≠ p → z ≠ p' → deg F z = 5 →
      (∀ r ∈ ((pencil F z).erase B).image (idxOf φ), r < 1944 ∧
        ∃ A ∈ F, A ≠ B ∧ z ∈ A ∧ C41.ptsOf r = mask φ A) ∧
      #(((pencil F z).erase B).image (idxOf φ)) = 4 ∧
      (∀ r ∈ ((pencil F z).erase B).image (idxOf φ), ∀ r' ∈ ((pencil F z).erase B).image (idxOf φ),
        r ≠ r' → C41.ptsOf r &&& C41.ptsOf r' = 0) := by
    intro z hzB hzp hzp' dz
    have hmemz : ∀ A ∈ (pencil F z).erase B, A ∈ F ∧ A ≠ B ∧ z ∈ A := by
      intro A hA
      obtain ⟨h1, h2⟩ := mem_erase.mp hA
      obtain ⟨h3, h4⟩ := mem_filter.mp h2
      exact ⟨h3, h1, h4⟩
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hr
      obtain ⟨h1, h2, h3⟩ := hmemz A hA
      exact ⟨(row h1 h2 hzB h3 hzp hzp').1, A, h1, h2, h3, (row h1 h2 hzB h3 hzp hzp').2⟩
    · have hinj : Set.InjOn (idxOf φ) ↑((pencil F z).erase B) := by
        intro A hA A' hA' he
        obtain ⟨h1, h2, h3⟩ := hmemz A (mem_coe.mp hA)
        obtain ⟨h1', h2', h3'⟩ := hmemz A' (mem_coe.mp hA')
        refine mask_inj hv hiso φ h1 h2 h1' ?_
        rw [← (row h1 h2 hzB h3 hzp hzp').2, ← (row h1' h2' hzB h3' hzp hzp').2, he]
      have hBz : B ∈ pencil F z := mem_filter.mpr ⟨hB, hzB⟩
      rw [card_image_of_injOn hinj, card_erase_of_mem hBz]
      unfold deg at dz
      omega
    · intro r hr r' hr' hne
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hr
      obtain ⟨A', hA', rfl⟩ := mem_image.mp hr'
      obtain ⟨h1, h2, h3⟩ := hmemz A hA
      obtain ⟨h1', h2', h3'⟩ := hmemz A' hA'
      rw [(row h1 h2 hzB h3 hzp hzp').2, (row h1' h2' hzB h3' hzp hzp').2]
      exact mask_same hv φ h1 h1' (fun e => hne (by rw [e])) hzB h3 h3'
  -- rows of different points of `B` meet in one chart point
  have cross : ∀ {z z' : P} {r r' : ℕ}, z ∈ B → z' ∈ B → z ≠ z' →
      (∃ A ∈ F, A ≠ B ∧ z ∈ A ∧ C41.ptsOf r = mask φ A) →
      (∃ A ∈ F, A ≠ B ∧ z' ∈ A ∧ C41.ptsOf r' = mask φ A) →
      C41.Single (C41.ptsOf r &&& C41.ptsOf r') := by
    rintro z z' r r' hzB hz'B hzz ⟨A, hA, hAB, hzA, e⟩ ⟨A', hA', hA'B, hzA', e'⟩
    rw [e, e']
    exact mask_diff_single hv hiso φ hA hAB hA' hA'B hzB hzA hz'B hzA' hzz (hpure A hA A' hA')
  obtain ⟨a1, a2, a3⟩ := cls a haB hap hap' da
  obtain ⟨b1, b2, b3⟩ := cls b hbB hbp hbp' db
  obtain ⟨k1, k2, k3⟩ := cls c hcB hcp hcp' dc
  have hx := row hXF hXB hdB hdX hdp hdp'
  have hxw : ∃ A ∈ F, A ≠ B ∧ d ∈ A ∧ C41.ptsOf (idxOf φ X) = mask φ A := ⟨X, hXF, hXB, hdX, hx.2⟩
  refine ⟨_, _, _, idxOf φ X, fun r hr => (a1 r hr).1, fun r hr => (b1 r hr).1,
    fun r hr => (k1 r hr).1, hx.1, a2, b2, k2, a3, b3, k3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr r' hr'
    exact cross hbB haB hba (b1 r hr).2 (a1 r' hr').2
  · intro r hr r' hr'
    exact cross hcB haB hca (k1 r hr).2 (a1 r' hr').2
  · intro r hr r' hr'
    exact cross hcB hbB hcb (k1 r hr).2 (b1 r' hr').2
  · intro r hr
    exact cross hdB haB hda hxw (a1 r hr).2
  · intro r hr
    exact cross hdB hbB hdb hxw (b1 r hr).2
  · intro r hr
    exact cross hdB hcB hdc hxw (k1 r hr).2

/-- **The five-pencil lemma**: in a 27-block packing without disjoint pairs no block has five points
    of degree five. -/
theorem fivePencil : FivePencil := fivePencil_of_bridge chartBridge

#print axioms fivePencil

end FortyOne
