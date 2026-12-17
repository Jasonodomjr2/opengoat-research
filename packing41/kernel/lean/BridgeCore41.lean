import BridgeCfg41
import NoCoreRoot41
import CoverFinal41
/-
  BridgeCore41: `NoCore` from the chart theorem.  (Jasonodomjr2 / Claude.)

  Given a NoCore situation, build any chart, find a class with the most core rows, carry its rows onto
  a representative by a chart symmetry, compose the chart with the point map of that symmetry, list
  the five points with the chosen class first, and apply the chart theorem for the root size (4 or 3),
  which is the hypothesis `RootOK`.
-/
namespace FortyOne
open Finset

/-- What the certificates give for one root size: no configuration whose class 0 is one of the
    representatives and has the largest number of core rows. -/
def RootOK (n0 : ℕ) (REPS : List (List ℕ)) : Prop :=
  ∀ c : C41.Cfg, C41.CfgOK c → ∀ rows ∈ REPS, c.R 0 = rows.toFinset → (∀ k, (c.R k).card ≤ n0) → False

theorem enum5_exists {B : Finset P} {p p' : P} (hQ : #((B.erase p).erase p') = 5) {x0 : P}
    (hx0 : x0 ∈ (B.erase p).erase p') : ∃ pt : Fin 5 → P, Enum5 B p p' pt ∧ pt 0 = x0 := by
  classical
  refine ⟨fun k => ((((B.erase p).erase p').equivFinOfCardEq hQ).symm
    (Equiv.swap 0 ((((B.erase p).erase p').equivFinOfCardEq hQ) ⟨x0, hx0⟩) k)).1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k k' h
    have := (((B.erase p).erase p').equivFinOfCardEq hQ).symm.injective (Subtype.ext h)
    exact (Equiv.swap 0 ((((B.erase p).erase p').equivFinOfCardEq hQ) ⟨x0, hx0⟩)).injective this
  · intro k
    exact ((((B.erase p).erase p').equivFinOfCardEq hQ).symm _).2
  · intro z hz
    refine ⟨Equiv.swap 0 ((((B.erase p).erase p').equivFinOfCardEq hQ) ⟨x0, hx0⟩)
      ((((B.erase p).erase p').equivFinOfCardEq hQ) ⟨z, hz⟩), ?_⟩
    simp
  · simp

/-- Composing a chart with a chart symmetry. -/
theorem rechart {B : Finset P} {σ : ℕ → ℕ} (hσ : C41.PtSym σ) (φ0 : Pts B ≃ Fin 34) :
    ∃ φ1 : Pts B ≃ Fin 34, ∀ A : Finset P, mask φ1 A = C41.permMask σ (mask φ0 A) := by
  classical
  have hinj : Function.Injective (fun y : Fin 34 => (⟨σ y.val, hσ.lt y.val y.isLt⟩ : Fin 34)) := by
    intro y y' h
    exact Fin.ext (hσ.inj y.val y'.val y.isLt y'.isLt (congrArg Fin.val h))
  obtain ⟨σE, hσE⟩ : ∃ σE : Fin 34 ≃ Fin 34, ∀ y, (σE y).val = σ y.val :=
    ⟨Equiv.ofBijective _ ⟨hinj, Finite.surjective_of_injective hinj⟩, fun _ => rfl⟩
  refine ⟨φ0.trans σE, fun A => ?_⟩
  have himg : img (φ0.trans σE) A = (img φ0 A).image σE := by
    ext y
    rw [mem_img, mem_image]
    constructor
    · intro h
      exact ⟨σE.symm y, (mem_img _ _ _).mpr h, σE.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      show (φ0.symm (σE.symm (σE x))).1 ∈ A
      rw [σE.symm_apply_apply]
      exact (mem_img _ _ _).mp hx
  unfold mask
  rw [himg]
  exact (C41.permMask_maskOf σ σE hσE _).symm

theorem noCore_of_roots (h4 : RootOK 4 C41.reps438) (h3 : RootOK 3 C41.STAGE3)
    (hrep4 : ∀ rows ∈ C41.reps438, rows.Nodup ∧ rows.length = 4)
    (hrep3 : ∀ rows ∈ C41.STAGE3, rows.Nodup ∧ rows.length = 3) : NoCore := by
  classical
  intro F hv hc B hB h5 h4' p hp p' hp' hne dp dp' ⟨S, hSF, hS5, havoid, hpure, hbadS⟩
  have hpure' : ∀ A ∈ F, ∀ C ∈ F, A ∉ S → C ∉ S → #(A ∩ C) ≠ 0 := by
    intro A hA C hC hAS hCS h0
    exact hpure A hA C hC hAS hCS (mem_filter.mpr ⟨mem_product.mpr ⟨hA, hC⟩, h0⟩)
  have hanchor : Anchor F B p p' := ⟨hv, hB, hp, hp', hne, dp, dp', fun G hG H hH hpG hpH =>
    hpure' G hG H hH (fun h => (havoid G h).1 hpG) (fun h => (havoid H h).2 hpH)⟩
  have hwit : ∀ T ∈ S, ∃ A ∈ F, A ∉ S ∧ #(T ∩ A) = 0 := by
    intro T hT
    obtain ⟨A, hA, hAS, hb⟩ := hbadS T hT
    exact ⟨A, hA, hAS, (bad_mem hb).2.2⟩
  have hB7 := hv.1 B hB.1
  -- degrees on `B`
  have d54 : ∀ z ∈ B, deg F z = 5 ∨ deg F z = 4 := by
    have hdisj : Disjoint (B.filter fun q => deg F q = 5) (B.filter fun q => deg F q = 4) := by
      rw [disjoint_left]
      intro z h1 h2
      have a := (mem_filter.mp h1).2
      have b := (mem_filter.mp h2).2
      omega
    have hsub : (B.filter fun q => deg F q = 5) ∪ (B.filter fun q => deg F q = 4) ⊆ B :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have heq := eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdisj, h5, h4', hB7])
    intro z hz
    rw [← heq] at hz
    rcases mem_union.mp hz with h | h
    · exact Or.inl (mem_filter.mp h).2
    · exact Or.inr (mem_filter.mp h).2
  have hp'e : p' ∈ B.erase p := mem_erase.mpr ⟨fun e => hne e.symm, hp'⟩
  have dsum : ∑ z ∈ (B.erase p).erase p', deg F z = 23 := by
    have s0 := isolated_sum hv hc hB
    have s1 := add_sum_erase B (fun z => deg F z) hp
    have s2 := add_sum_erase (B.erase p) (fun z => deg F z) hp'e
    omega
  have hQ : #((B.erase p).erase p') = 5 := by
    rw [card_erase_of_mem hp'e, card_erase_of_mem hp]
    omega
  have ctx : CoreCtx F B p p' S := ⟨hanchor, hc, hSF, havoid, hpure', hwit, d54, dsum⟩
  -- a first chart and enumeration
  obtain ⟨φ0, hchart0⟩ := chart_exists hanchor
  obtain ⟨y0, hy0⟩ : ((B.erase p).erase p').Nonempty := card_pos.mp (by omega)
  obtain ⟨pt0, he0, _⟩ := enum5_exists hQ hy0
  have hc0 := cfg_ok ctx φ0 hchart0 he0
  -- a class with the most core rows
  obtain ⟨k0, _, hk0⟩ := exists_max_image (univ : Finset (Fin 5))
    (fun k => #((cfgOf F S B φ0 pt0).R k)) univ_nonempty
  have hn0 : #((cfgOf F S B φ0 pt0).R k0) = 3 ∨ #((cfgOf F S B φ0 pt0).R k0) = 4 := by
    have hs := hc0.core_sum
    have hle := hc0.card_le_four k0
    have m0 := hk0 0 (mem_univ _)
    have m1 := hk0 1 (mem_univ _)
    have m2 := hk0 2 (mem_univ _)
    have m3 := hk0 3 (mem_univ _)
    have m4 := hk0 4 (mem_univ _)
    omega
  have hlt0 : ∀ a ∈ (cfgOf F S B φ0 pt0).R k0, a < 1944 := hc0.lt k0
  have hdis0 : ∀ a ∈ (cfgOf F S B φ0 pt0).R k0, ∀ a' ∈ (cfgOf F S B φ0 pt0).R k0, a ≠ a' →
      C41.bits (C41.rowOf a).1 a' := by
    intro a ha a' ha' hne'
    exact (C41.table_spec a' a (hlt0 a' ha') (hlt0 a ha)).1.mpr (hc0.disj k0 a' ha' a ha (Ne.symm hne'))
  -- carry the class onto a representative
  have hcover : ∃ π : ℕ → ℕ, C41.PtHom π ∧ ∃ R : List ℕ,
      ((R ∈ C41.reps438 ∧ #((cfgOf F S B φ0 pt0).R k0) = 4) ∨
        (R ∈ C41.STAGE3 ∧ #((cfgOf F S B φ0 pt0).R k0) = 3)) ∧
      ∀ q ∈ R, ∃ a ∈ (cfgOf F S B φ0 pt0).R k0, π a = q := by
    rcases hn0 with h | h
    · obtain ⟨π, hπ, R, hR, hq⟩ := C41.cover3 _ h hlt0 hdis0
      exact ⟨π, hπ, R, Or.inr ⟨hR, h⟩, hq⟩
    · obtain ⟨π, hπ, R, hR, hq⟩ := C41.cover4 _ h hlt0 hdis0
      exact ⟨π, hπ, R, Or.inl ⟨hR, h⟩, hq⟩
  obtain ⟨π, hπ, R, hRrep, hRq⟩ := hcover
  obtain ⟨σ, hσ, hpts⟩ := hπ.pt
  obtain ⟨φ1, hφ1⟩ := rechart hσ φ0
  have hchart1 : IsChart F B p p' φ1 := fun G hG hGB hpG => by
    show C41.maskOf (img φ1 G) ∈ C41.GRIDM
    have := hφ1 G
    unfold mask at this
    rw [this]
    exact hσ.grid _ (hchart0 G hG hGB hpG)
  obtain ⟨pt1, he1, hpt1⟩ := enum5_exists hQ (he0.mem k0)
  have hc1 := cfg_ok ctx φ1 hchart1 he1
  -- the root rows in the new chart
  have hR0 : (cfgOf F S B φ1 pt1).R 0 = ((cfgOf F S B φ0 pt0).R k0).image π := by
    show ((cls F B (pt1 0)).filter fun A => A ∉ S).image (idxOf φ1) =
      (((cls F B (pt0 k0)).filter fun A => A ∉ S).image (idxOf φ0)).image π
    rw [hpt1, image_image]
    refine image_congr ?_
    intro A hA
    obtain ⟨_, _, _, _, a5, a6⟩ := core_row ctx φ0 hchart0 he0 (k := k0) (mem_coe.mp hA)
    have hA1 : A ∈ (cls F B (pt1 0)).filter fun A => A ∉ S := by rw [hpt1]; exact mem_coe.mp hA
    obtain ⟨_, _, _, _, b5, b6⟩ := core_row ctx φ1 hchart1 he1 (k := 0) hA1
    refine C41.ptsOf_inj b5 (hπ.tab.lt _ a5) ?_
    show C41.ptsOf (idxOf φ1 A) = C41.ptsOf (π (idxOf φ0 A))
    rw [b6, hφ1 A, hpts _ a5, a6]
  have hRnodup : R.Nodup ∧ R.length = #((cfgOf F S B φ0 pt0).R k0) := by
    rcases hRrep with ⟨hR, hn⟩ | ⟨hR, hn⟩
    · exact ⟨(hrep4 R hR).1, by rw [(hrep4 R hR).2, hn]⟩
    · exact ⟨(hrep3 R hR).1, by rw [(hrep3 R hR).2, hn]⟩
  have hRset : (cfgOf F S B φ1 pt1).R 0 = R.toFinset := by
    rw [hR0]
    have hsub : R.toFinset ⊆ ((cfgOf F S B φ0 pt0).R k0).image π := by
      intro q hq
      obtain ⟨a, ha, rfl⟩ := hRq q (List.mem_toFinset.mp hq)
      exact mem_image_of_mem π ha
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [List.toFinset_card_of_nodup hRnodup.1, hRnodup.2]
    exact card_image_le
  -- every class has at most as many core rows as the root
  have hmax : ∀ k, #((cfgOf F S B φ1 pt1).R k) ≤ #((cfgOf F S B φ0 pt0).R k0) := by
    intro k
    obtain ⟨k'', hk''⟩ := he0.surj (pt1 k) (he1.mem k)
    rw [core_card ctx φ1 hchart1 he1 k, ← hk'', ← core_card ctx φ0 hchart0 he0 k'']
    exact hk0 k'' (mem_univ _)
  rcases hRrep with ⟨hR, hn⟩ | ⟨hR, hn⟩
  · exact h4 _ hc1 R hR hRset (fun k => by rw [← hn]; exact hmax k)
  · exact h3 _ hc1 R hR hRset (fun k => by rw [← hn]; exact hmax k)

end FortyOne
