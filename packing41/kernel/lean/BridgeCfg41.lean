import Mathlib.Algebra.Order.BigOperators.Group.Finset
import BridgeFive41
import Cfg41
/-
  BridgeCfg41: the chart configuration of a NoCore situation.  (Jasonodomjr2 / Claude.)

  Context: an anchor `B, p, p'` and a set `S` of deleted blocks avoiding `p, p'`, such that the blocks
  outside `S` meet pairwise and every block of `S` is disjoint from some block outside `S`.  For a chart
  `φ` and an enumeration `pt` of the five other points of `B`, `cfgOf` is the configuration of Cfg41
  (core rows, deleted masks, caps), and `cfg_ok` shows that it satisfies `CfgOK`.
-/
namespace FortyOne
open Finset

structure CoreCtx (F : Fam P) (B : Finset P) (p p' : P) (S : Fam P) : Prop where
  anchor : Anchor F B p p'
  card : #F = 27
  sub : S ⊆ F
  avoid : ∀ T ∈ S, p ∉ T ∧ p' ∉ T
  pure : ∀ A ∈ F, ∀ C ∈ F, A ∉ S → C ∉ S → #(A ∩ C) ≠ 0
  wit : ∀ T ∈ S, ∃ A ∈ F, A ∉ S ∧ #(T ∩ A) = 0
  d54 : ∀ z ∈ B, deg F z = 5 ∨ deg F z = 4
  dsum : ∑ z ∈ (B.erase p).erase p', deg F z = 23

/-- An enumeration of the five points of `B` other than `p, p'`. -/
structure Enum5 (B : Finset P) (p p' : P) (pt : Fin 5 → P) : Prop where
  inj : Function.Injective pt
  mem : ∀ k, pt k ∈ (B.erase p).erase p'
  surj : ∀ z ∈ (B.erase p).erase p', ∃ k, pt k = z

/-- The blocks through `z` other than `B`. -/
def cls (F : Fam P) (B : Finset P) (z : P) : Fam P := (pencil F z).erase B

/-- The configuration of a chart and an enumeration. -/
noncomputable def cfgOf (F S : Fam P) (B : Finset P) (φ : Pts B ≃ Fin 34) (pt : Fin 5 → P) : C41.Cfg where
  R := fun k => ((cls F B (pt k)).filter fun A => A ∉ S).image (idxOf φ)
  D := fun k => (((cls F B (pt k)).filter fun A => A ∈ S).toList).map (mask φ)
  cap := fun k => deg F (pt k) - 1

variable {F S : Fam P} {B : Finset P} {p p' : P}

theorem Enum5.props {pt : Fin 5 → P} (he : Enum5 B p p' pt) (k : Fin 5) :
    pt k ∈ B ∧ pt k ≠ p ∧ pt k ≠ p' := by
  obtain ⟨h1, h2⟩ := mem_erase.mp (he.mem k)
  obtain ⟨h3, h4⟩ := mem_erase.mp h2
  exact ⟨h4, h3, h1⟩

theorem mem_cls {z : P} {A : Finset P} : A ∈ cls F B z ↔ A ∈ F ∧ A ≠ B ∧ z ∈ A := by
  unfold cls pencil
  simp only [mem_erase, mem_filter]
  tauto

/-- A core block (outside `S`, through one of the five points) is a catalogue row. -/
theorem core_row (ctx : CoreCtx F B p p' S) (φ : Pts B ≃ Fin 34) (hchart : IsChart F B p p' φ)
    {pt : Fin 5 → P} (he : Enum5 B p p' pt) {k : Fin 5} {A : Finset P}
    (hA : A ∈ (cls F B (pt k)).filter (fun A => A ∉ S)) :
    A ∈ F ∧ A ≠ B ∧ pt k ∈ A ∧ A ∉ S ∧ idxOf φ A < 1944 ∧ C41.ptsOf (idxOf φ A) = mask φ A := by
  obtain ⟨h1, h2⟩ := mem_filter.mp hA
  obtain ⟨h3, h4, h5⟩ := mem_cls.mp h1
  have hrow := block_row ctx.anchor φ hchart h3 h4 (he.props k).1 h5 (he.props k).2.1 (he.props k).2.2
    (fun G hG hGB hpG => ctx.pure A h3 G hG h2 (fun hGS => by
      rcases hpG with hpG | hpG
      · exact (ctx.avoid G hGS).1 hpG
      · exact (ctx.avoid G hGS).2 hpG))
  exact ⟨h3, h4, h5, h2, hrow.1, hrow.2⟩

/-- The core rows of a class are in bijection with its core blocks. -/
theorem core_card (ctx : CoreCtx F B p p' S) (φ : Pts B ≃ Fin 34) (hchart : IsChart F B p p' φ)
    {pt : Fin 5 → P} (he : Enum5 B p p' pt) (k : Fin 5) :
    #((cfgOf F S B φ pt).R k) = #((cls F B (pt k)).filter fun A => A ∉ S) := by
  classical
  show #(((cls F B (pt k)).filter fun A => A ∉ S).image (idxOf φ)) = _
  refine card_image_of_injOn ?_
  intro A hA A' hA' heq
  obtain ⟨a1, a2, _, _, _, a6⟩ := core_row ctx φ hchart he (mem_coe.mp hA)
  obtain ⟨b1, _, _, _, _, b6⟩ := core_row ctx φ hchart he (mem_coe.mp hA')
  exact mask_inj ctx.anchor.valid ctx.anchor.iso φ a1 a2 b1 (by rw [← a6, ← b6, heq])

/-- Number of blocks outside `S` disjoint from `T`. -/
def nMiss (F S : Fam P) (T : Finset P) : ℕ := #((F.filter fun A => A ∉ S).filter fun A => #(T ∩ A) = 0)

/-- At most five disjoint pairs (deleted block, block outside `S`). -/
theorem nMiss_sum (hv : Valid F) (hc : #F = 27) (hS : S ⊆ F) : ∑ T ∈ S, nMiss F S T ≤ 5 := by
  classical
  have hE : #((S ×ˢ F.filter fun A => A ∉ S).filter fun x => #(x.1 ∩ x.2) = 0) = ∑ T ∈ S, nMiss F S T := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun T _ => ?_
    unfold nMiss
    rw [card_filter]
  have hsub1 : ((S ×ˢ F.filter fun A => A ∉ S).filter fun x => #(x.1 ∩ x.2) = 0) ⊆ bad F := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    obtain ⟨h3, h4⟩ := mem_product.mp h1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hS h3, (mem_filter.mp h4).1⟩, h2⟩
  have hsub2 : (((S ×ˢ F.filter fun A => A ∉ S).filter fun x => #(x.1 ∩ x.2) = 0).image Prod.swap) ⊆ bad F := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨h1, h2⟩ := mem_filter.mp hy
    obtain ⟨h3, h4⟩ := mem_product.mp h1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp h4).1, hS h3⟩, ?_⟩
    show #(y.2 ∩ y.1) = 0
    rw [inter_comm]; exact h2
  have hdisj : Disjoint ((S ×ˢ F.filter fun A => A ∉ S).filter fun x => #(x.1 ∩ x.2) = 0)
      (((S ×ˢ F.filter fun A => A ∉ S).filter fun x => #(x.1 ∩ x.2) = 0).image Prod.swap) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨h1, _⟩ := mem_filter.mp hx
    obtain ⟨h3, _⟩ := mem_product.mp h1
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
    obtain ⟨h5, _⟩ := mem_filter.mp hy
    obtain ⟨_, h7⟩ := mem_product.mp h5
    exact (mem_filter.mp h7).2 h3
  have hcard := card_le_card (union_subset hsub1 hsub2)
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ Prod.swap_injective, hE] at hcard
  have := bad_le_ten hv hc
  omega

theorem gridM_nodup : C41.GRIDM.Nodup := by decide +kernel

/-- The chart configuration satisfies `CfgOK`. -/
theorem cfg_ok (ctx : CoreCtx F B p p' S) (φ : Pts B ≃ Fin 34) (hchart : IsChart F B p p' φ)
    {pt : Fin 5 → P} (he : Enum5 B p p' pt) : C41.CfgOK (cfgOf F S B φ pt) := by
  classical
  obtain ⟨hanchor, hc27, hSF, havoid, hpure, hwit, d54, dsum⟩ := ctx
  have hv := hanchor.valid
  have hB := hanchor.iso
  -- membership facts
  have mcore : ∀ {k : Fin 5} {A : Finset P}, A ∈ (cls F B (pt k)).filter (fun A => A ∉ S) →
      A ∈ F ∧ A ≠ B ∧ pt k ∈ A ∧ A ∉ S ∧ idxOf φ A < 1944 ∧ C41.ptsOf (idxOf φ A) = mask φ A := by
    intro k A hA
    obtain ⟨h1, h2⟩ := mem_filter.mp hA
    obtain ⟨h3, h4, h5⟩ := mem_cls.mp h1
    have hrow := block_row hanchor φ hchart h3 h4 (he.props k).1 h5 (he.props k).2.1 (he.props k).2.2
      (fun G hG hGB hpG => hpure A h3 G hG h2 (fun hGS => by
        rcases hpG with hpG | hpG
        · exact (havoid G hGS).1 hpG
        · exact (havoid G hGS).2 hpG))
    exact ⟨h3, h4, h5, h2, hrow.1, hrow.2⟩
  have mdel : ∀ {k : Fin 5} {A : Finset P}, A ∈ (cls F B (pt k)).filter (fun A => A ∈ S) →
      A ∈ F ∧ A ≠ B ∧ pt k ∈ A ∧ A ∈ S := by
    intro k A hA
    obtain ⟨h1, h2⟩ := mem_filter.mp hA
    obtain ⟨h3, h4, h5⟩ := mem_cls.mp h1
    exact ⟨h3, h4, h5, h2⟩
  have mR : ∀ {k : Fin 5} {r : ℕ}, r ∈ (cfgOf F S B φ pt).R k →
      ∃ A, A ∈ F ∧ A ≠ B ∧ pt k ∈ A ∧ A ∉ S ∧ r = idxOf φ A ∧ r < 1944 ∧ C41.ptsOf r = mask φ A := by
    intro k r hr
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hr
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mcore hA
    exact ⟨A, h1, h2, h3, h4, rfl, h5, h6⟩
  have mD : ∀ {k : Fin 5} {T : ℕ}, T ∈ (cfgOf F S B φ pt).D k →
      ∃ A, A ∈ F ∧ A ≠ B ∧ pt k ∈ A ∧ A ∈ S ∧ T = mask φ A := by
    intro k T hT
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hT
    obtain ⟨h1, h2, h3, h4⟩ := mdel (mem_toList.mp hA)
    exact ⟨A, h1, h2, h3, h4, rfl⟩
  have ptne : ∀ {k k' : Fin 5}, k ≠ k' → pt k ≠ pt k' := fun hkk e => hkk (he.inj e)
  have notgrid : ∀ {A : Finset P}, A ∈ S → p ∉ A ∧ p' ∉ A := fun hA => havoid _ hA
  -- every deleted block is bounded by its number of disjoint blocks outside `S`
  have hmiss_le : ∀ (k : Fin 5) (T0 : Finset P), T0 ∈ (cls F B (pt k)).filter (fun A => A ∈ S) →
      (cfgOf F S B φ pt).miss k (mask φ T0) ≤ nMiss F S T0 := by
    intro k T0 hT0
    obtain ⟨t1, t2, t3, t4⟩ := mdel hT0
    -- the blocks outside `S` disjoint from `T0`, sorted by their point on `B`
    let U : Fam P := (F.filter fun A => A ∉ S).filter fun A => #(T0 ∩ A) = 0
    have hU : ∀ {A : Finset P}, A ∈ U ↔ A ∈ F ∧ A ∉ S ∧ #(T0 ∩ A) = 0 := by
      intro A
      simp only [U, mem_filter, and_assoc]
    have hUB : ∀ {A : Finset P}, A ∈ U → A ≠ B := by
      rintro A hA rfl
      have := hB.2 T0 t1 t2
      have h0 := (hU.mp hA).2.2
      omega
    let V : Option (Fin 5) → Fam P := fun i =>
      match i with
      | none => U.filter fun A => p ∈ A ∨ p' ∈ A
      | some k' => if k' = k then ∅ else U.filter fun A => pt k' ∈ A
    have hVsub : ∀ i, V i ⊆ U := by
      intro i
      cases i with
      | none => exact filter_subset _ _
      | some k' =>
        show (if k' = k then ∅ else U.filter fun A => pt k' ∈ A) ⊆ U
        split_ifs
        · exact empty_subset _
        · exact filter_subset _ _
    have hVdisj : (↑(univ : Finset (Option (Fin 5))) : Set (Option (Fin 5))).PairwiseDisjoint V := by
      intro i _ j _ hij
      rw [Function.onFun, disjoint_left]
      intro A hAi hAj
      have hAU := hVsub i hAi
      have hAB := hUB hAU
      have hAF := (hU.mp hAU).1
      cases i with
      | none =>
        cases j with
        | none => exact hij rfl
        | some k2 =>
          have hAj' : A ∈ (if k2 = k then ∅ else U.filter fun A => pt k2 ∈ A) := hAj
          split_ifs at hAj' with hk
          · simp at hAj'
          · have h2 := (mem_filter.mp hAj').2
            rcases (mem_filter.mp hAi).2 with h1 | h1
            · exact (he.props k2).2.1 (eq_of_mem_B hB hAF hAB h2 (he.props k2).1 h1 hanchor.hp)
            · exact (he.props k2).2.2 (eq_of_mem_B hB hAF hAB h2 (he.props k2).1 h1 hanchor.hp')
      | some k1 =>
        have hAi' : A ∈ (if k1 = k then ∅ else U.filter fun A => pt k1 ∈ A) := hAi
        split_ifs at hAi' with hk1
        · simp at hAi'
        · have h1 := (mem_filter.mp hAi').2
          cases j with
          | none =>
            rcases (mem_filter.mp hAj).2 with h2 | h2
            · exact (he.props k1).2.1 (eq_of_mem_B hB hAF hAB h1 (he.props k1).1 h2 hanchor.hp)
            · exact (he.props k1).2.2 (eq_of_mem_B hB hAF hAB h1 (he.props k1).1 h2 hanchor.hp')
          | some k2 =>
            have hAj' : A ∈ (if k2 = k then ∅ else U.filter fun A => pt k2 ∈ A) := hAj
            split_ifs at hAj' with hk2
            · simp at hAj'
            · have h2 := (mem_filter.mp hAj').2
              have := eq_of_mem_B hB hAF hAB h1 (he.props k1).1 h2 (he.props k2).1
              exact hij (congrArg some (he.inj this))
    have hcardU : ∑ i : Option (Fin 5), #(V i) ≤ nMiss F S T0 := by
      rw [← card_biUnion hVdisj]
      exact card_le_card (biUnion_subset.mpr fun i _ => hVsub i)
    rw [Fintype.sum_option] at hcardU
    refine le_trans ?_ hcardU
    unfold C41.Cfg.miss
    refine Nat.add_le_add ?_ (sum_le_sum fun k' _ => ?_)
    · -- grid part
      have hnd : (C41.GRIDM.filter fun g => decide (mask φ T0 &&& g = 0)).Nodup := gridM_nodup.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      refine le_trans (card_le_card (t := (V none).image (mask φ)) ?_) card_image_le
      intro g hg
      obtain ⟨hg1, hg2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hg)
      have hg0 : mask φ T0 &&& g = 0 := by simpa using hg2
      obtain ⟨G, hG, hGB, hpG, rfl⟩ := grid_surj hanchor φ hchart g hg1
      have hGS : G ∉ S := fun hGS => by
        rcases hpG with hpG | hpG
        · exact (havoid G hGS).1 hpG
        · exact (havoid G hGS).2 hpG
      have h0 : #(T0 ∩ G) = 0 := by
        rcases hpG with hpG | hpG
        · exact (mask_diff_zero hB φ t1 t2 hG hGB (he.props k).1 t3 hanchor.hp hpG (he.props k).2.1).mp hg0
        · exact (mask_diff_zero hB φ t1 t2 hG hGB (he.props k).1 t3 hanchor.hp' hpG (he.props k).2.2).mp hg0
      exact mem_image.mpr ⟨G, mem_filter.mpr ⟨hU.mpr ⟨hG, hGS, h0⟩, hpG⟩, rfl⟩
    · -- core part
      by_cases hk : k' = k
      · simp [hk]
      · have hV : V (some k') = U.filter fun A => pt k' ∈ A := by
          show (if k' = k then ∅ else U.filter fun A => pt k' ∈ A) = _
          rw [if_neg hk]
        rw [if_neg hk, hV]
        refine le_trans (card_le_card (t := (U.filter fun A => pt k' ∈ A).image (idxOf φ)) ?_) card_image_le
        intro r hr
        obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
        obtain ⟨A, a1, a2, a3, a4, rfl, _, a6⟩ := mR hr1
        rw [a6] at hr2
        have h0 : #(T0 ∩ A) = 0 :=
          (mask_diff_zero hB φ t1 t2 a1 a2 (he.props k).1 t3 (he.props k').1 a3 (ptne (Ne.symm hk))).mp hr2
        exact mem_image.mpr ⟨A, mem_filter.mpr ⟨hU.mpr ⟨a1, a4, h0⟩, a3⟩, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- lt
    intro k r hr
    obtain ⟨A, _, _, _, _, _, h, _⟩ := mR hr
    exact h
  · -- disj
    intro k r hr r' hr' hne
    obtain ⟨A, a1, a2, a3, _, rfl, _, a6⟩ := mR hr
    obtain ⟨A', b1, b2, b3, _, rfl, _, b6⟩ := mR hr'
    rw [a6, b6]
    exact mask_same hv φ a1 b1 (fun e => hne (by rw [e])) (he.props k).1 a3 b3
  · -- meet
    intro k k' hkk r hr r' hr'
    obtain ⟨A, a1, a2, a3, a4, rfl, _, a6⟩ := mR hr
    obtain ⟨A', b1, b2, b3, b4, rfl, _, b6⟩ := mR hr'
    rw [a6, b6]
    exact mask_diff_single hv hB φ a1 a2 b1 b2 (he.props k).1 a3 (he.props k').1 b3 (ptne hkk)
      (hpure A a1 A' b1 a4 b4)
  · -- dpart
    intro k T hT
    obtain ⟨A, a1, a2, a3, a4, rfl⟩ := mD hT
    exact ⟨mask_lt φ A, mask_card6 hv hB φ a1 a2,
      mask_grid_le hanchor φ hchart a1 a2 (notgrid a4).1 (notgrid a4).2⟩
  · -- down
    intro k T hT r hr
    obtain ⟨A, a1, a2, a3, a4, rfl⟩ := mD hT
    obtain ⟨A', b1, b2, b3, b4, rfl, _, b6⟩ := mR hr
    rw [b6]
    exact mask_same hv φ a1 b1 (fun e => b4 (e ▸ a4)) (he.props k).1 a3 b3
  · -- dpair
    intro k
    show List.Pairwise _ ((((cls F B (pt k)).filter fun A => A ∈ S).toList).map (mask φ))
    rw [List.pairwise_map]
    refine List.Nodup.pairwise_of_forall_ne (nodup_toList _) ?_
    intro A hA A' hA' hne
    obtain ⟨a1, a2, a3, _⟩ := mdel (mem_toList.mp hA)
    obtain ⟨b1, b2, b3, _⟩ := mdel (mem_toList.mp hA')
    exact mask_same hv φ a1 b1 hne (he.props k).1 a3 b3
  · -- doth
    intro k k' hkk T hT r hr
    obtain ⟨A, a1, a2, a3, a4, rfl⟩ := mD hT
    obtain ⟨A', b1, b2, b3, b4, rfl, _, b6⟩ := mR hr
    rw [b6]
    exact mask_diff_le hv hB φ a1 a2 b1 b2 (he.props k).1 a3 (he.props k').1 b3 (ptne hkk)
  · -- ddel
    intro k k' hkk T hT T' hT'
    obtain ⟨A, a1, a2, a3, a4, rfl⟩ := mD hT
    obtain ⟨A', b1, b2, b3, b4, rfl⟩ := mD hT'
    exact mask_diff_le hv hB φ a1 a2 b1 b2 (he.props k).1 a3 (he.props k').1 b3 (ptne hkk)
  · -- miss1
    intro k T hT
    obtain ⟨T0, t1, t2, t3, t4, rfl⟩ := mD hT
    obtain ⟨A, hA, hAS, h0⟩ := hwit T0 t4
    have hAB : A ≠ B := by
      rintro rfl
      have := hB.2 T0 t1 t2
      omega
    obtain ⟨y, hy⟩ := card_eq_one.mp (hB.2 A hA hAB)
    have hy' : y ∈ A ∩ B := by rw [hy]; exact mem_singleton_self y
    obtain ⟨hyA, hyB⟩ := mem_inter.mp hy'
    unfold C41.Cfg.miss
    by_cases hyg : y = p ∨ y = p'
    · -- a grid block
      have hpA : p ∈ A ∨ p' ∈ A := by
        rcases hyg with rfl | rfl
        · exact Or.inl hyA
        · exact Or.inr hyA
      have hg : mask φ A ∈ C41.GRIDM := hchart A hA hAB hpA
      have hz : mask φ T0 &&& mask φ A = 0 := by
        rcases hyg with rfl | rfl
        · exact (mask_diff_zero hB φ t1 t2 hA hAB (he.props k).1 t3 hyB hyA (he.props k).2.1).mpr h0
        · exact (mask_diff_zero hB φ t1 t2 hA hAB (he.props k).1 t3 hyB hyA (he.props k).2.2).mpr h0
      have hmem : mask φ A ∈ C41.GRIDM.filter fun g => decide (mask φ T0 &&& g = 0) :=
        List.mem_filter.mpr ⟨hg, by simpa using hz⟩
      have := List.length_pos_of_mem hmem
      omega
    · -- a core block of another class
      have hyg := not_or.mp hyg
      have hyQ : y ∈ (B.erase p).erase p' := mem_erase.mpr ⟨hyg.2, mem_erase.mpr ⟨hyg.1, hyB⟩⟩
      obtain ⟨k', rfl⟩ := he.surj y hyQ
      have hkk : k' ≠ k := by
        rintro rfl
        have : pt k' ∈ T0 ∩ A := mem_inter.mpr ⟨t3, hyA⟩
        have := card_pos.mpr ⟨_, this⟩
        omega
      have hcoreA : A ∈ (cls F B (pt k')).filter (fun A => A ∉ S) :=
        mem_filter.mpr ⟨mem_cls.mpr ⟨hA, hAB, hyA⟩, hAS⟩
      obtain ⟨_, _, _, _, _, a6⟩ := mcore hcoreA
      have hz : mask φ T0 &&& C41.ptsOf (idxOf φ A) = 0 := by
        rw [a6]
        exact (mask_diff_zero hB φ t1 t2 hA hAB (he.props k).1 t3 (he.props k').1 hyA (ptne (Ne.symm hkk))).mpr h0
      have hmemR : idxOf φ A ∈ ((cfgOf F S B φ pt).R k').filter fun r => mask φ T0 &&& C41.ptsOf r = 0 :=
        mem_filter.mpr ⟨mem_image.mpr ⟨A, hcoreA, rfl⟩, hz⟩
      have h1 : 1 ≤ #(((cfgOf F S B φ pt).R k').filter fun r => mask φ T0 &&& C41.ptsOf r = 0) :=
        card_pos.mpr ⟨_, hmemR⟩
      have h2 := single_le_sum (f := fun k'' : Fin 5 => if k'' = k then 0 else
        #(((cfgOf F S B φ pt).R k'').filter fun r => mask φ T0 &&& C41.ptsOf r = 0))
        (fun _ _ => Nat.zero_le _) (mem_univ k')
      simp only [if_neg hkk] at h2
      omega
  · -- budget
    have hstep : ∀ k : Fin 5, (((cfgOf F S B φ pt).D k).map ((cfgOf F S B φ pt).miss k)).sum ≤
        ∑ T0 ∈ (cls F B (pt k)).filter (fun A => A ∈ S), nMiss F S T0 := by
      intro k
      show (((((cls F B (pt k)).filter fun A => A ∈ S).toList).map (mask φ)).map
        ((cfgOf F S B φ pt).miss k)).sum ≤ _
      rw [List.map_map, sum_map_toList]
      exact sum_le_sum fun T0 hT0 => hmiss_le k T0 hT0
    have hdis : (↑(univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint
        (fun k => (cls F B (pt k)).filter (fun A => A ∈ S)) := by
      intro k _ k' _ hkk
      rw [Function.onFun, disjoint_left]
      intro A hA hA'
      obtain ⟨a1, a2, a3, _⟩ := mdel hA
      obtain ⟨_, _, b3, _⟩ := mdel hA'
      exact ptne hkk (eq_of_mem_B hB a1 a2 a3 (he.props k).1 b3 (he.props k').1)
    have hsubS : (univ : Finset (Fin 5)).biUnion (fun k => (cls F B (pt k)).filter (fun A => A ∈ S)) ⊆ S := by
      intro A hA
      obtain ⟨k, _, hk⟩ := mem_biUnion.mp hA
      exact (mdel hk).2.2.2
    calc ∑ k, (((cfgOf F S B φ pt).D k).map ((cfgOf F S B φ pt).miss k)).sum
        ≤ ∑ k, ∑ T0 ∈ (cls F B (pt k)).filter (fun A => A ∈ S), nMiss F S T0 :=
          sum_le_sum fun k _ => hstep k
      _ = ∑ T0 ∈ (univ : Finset (Fin 5)).biUnion (fun k => (cls F B (pt k)).filter (fun A => A ∈ S)),
            nMiss F S T0 := (sum_biUnion hdis).symm
      _ ≤ ∑ T0 ∈ S, nMiss F S T0 := sum_le_sum_of_subset hsubS
      _ ≤ 5 := nMiss_sum hv hc27 hSF
  · -- cap_eq
    intro k
    show #(((cls F B (pt k)).filter fun A => A ∉ S).image (idxOf φ)) +
      ((((cls F B (pt k)).filter fun A => A ∈ S).toList).map (mask φ)).length = deg F (pt k) - 1
    have hinj : Set.InjOn (idxOf φ) ↑((cls F B (pt k)).filter fun A => A ∉ S) := by
      intro A hA A' hA' heq
      obtain ⟨a1, a2, _, _, _, a6⟩ := mcore (mem_coe.mp hA)
      obtain ⟨b1, _, _, _, _, b6⟩ := mcore (mem_coe.mp hA')
      exact mask_inj hv hB φ a1 a2 b1 (by rw [← a6, ← b6, heq])
    rw [card_image_of_injOn hinj, List.length_map, length_toList]
    have h1 := card_filter_add_card_filter_not (s := cls F B (pt k)) (fun A => A ∈ S)
    have hBz : B ∈ pencil F (pt k) := mem_filter.mpr ⟨hB.1, (he.props k).1⟩
    have h2 : #(cls F B (pt k)) = deg F (pt k) - 1 := by
      unfold cls deg
      rw [card_erase_of_mem hBz]
    omega
  · -- cap34
    intro k
    show deg F (pt k) - 1 = 3 ∨ deg F (pt k) - 1 = 4
    rcases d54 (pt k) (he.props k).1 with h | h <;> omega
  · -- cap_sum
    show ∑ k : Fin 5, (deg F (pt k) - 1) = 18
    have himg : (univ : Finset (Fin 5)).image pt = (B.erase p).erase p' := by
      ext z
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩; exact he.mem k
      · intro hz; exact he.surj z hz
    have hsum : ∑ k : Fin 5, deg F (pt k) = 23 := by
      rw [← dsum, ← himg, sum_image (fun a _ b _ hab => he.inj hab)]
    rw [Fin.sum_univ_five] at hsum ⊢
    have e0 := d54 (pt 0) (he.props 0).1
    have e1 := d54 (pt 1) (he.props 1).1
    have e2 := d54 (pt 2) (he.props 2).1
    have e3 := d54 (pt 3) (he.props 3).1
    have e4 := d54 (pt 4) (he.props 4).1
    omega

end FortyOne
