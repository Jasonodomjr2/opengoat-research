import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Final41
import ChartPts41
/-
  ChartMap41: the chart of a packing at an anchor.  (Jasonodomjr2 / Claude.)

  Anchor: a block `B` meeting every other block in one point, two points `p, p'` of `B` of degree 5 such
  that every block through `p` meets every block through `p'`.  The four further blocks through `p` and
  the four through `p'` form a 4x4 grid on the 34 points outside `B`.  `chart_exists` gives a bijection
  of these 34 points with `Fin 34` under which the eight grid blocks become the eight grid masks.
-/
namespace FortyOne
open Finset

structure Anchor (F : Fam P) (B : Finset P) (p p' : P) : Prop where
  valid : Valid F
  iso : Isolated F B
  hp : p ∈ B
  hp' : p' ∈ B
  hne : p ≠ p'
  dp : deg F p = 5
  dp' : deg F p' = 5
  grid : ∀ G ∈ F, ∀ H ∈ F, p ∈ G → p' ∈ H → #(G ∩ H) ≠ 0

/-- Two blocks with two common points are equal. -/
theorem two_blocks {F : Fam P} (hv : Valid F) {A A' : Finset P} (hA : A ∈ F) (hA' : A' ∈ F) {x y : P}
    (hx : x ∈ A) (hx' : x ∈ A') (hy : y ∈ A) (hy' : y ∈ A') (hxy : x ≠ y) : A = A' := by
  by_contra hne
  have h1 := hv.2 A hA A' hA' hne
  have h2 : ({x, y} : Finset P) ⊆ A ∩ A' := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_inter.mpr ⟨hx, hx'⟩
    · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hy, hy'⟩
  have h3 := card_le_card h2
  rw [card_pair hxy] at h3
  omega

/-- A block other than `B` meets `B` only in its point on `B`. -/
theorem eq_of_mem_B {F : Fam P} {B : Finset P} (hB : Isolated F B) {A : Finset P} (hA : A ∈ F)
    (hne : A ≠ B) {x y : P} (hx : x ∈ A) (hxB : x ∈ B) (hy : y ∈ A) (hyB : y ∈ B) : x = y := by
  obtain ⟨z, hz⟩ := card_eq_one.mp (hB.2 A hA hne)
  have h1 : x ∈ A ∩ B := mem_inter.mpr ⟨hx, hxB⟩
  have h2 : y ∈ A ∩ B := mem_inter.mpr ⟨hy, hyB⟩
  rw [hz, mem_singleton] at h1 h2
  rw [h1, h2]

/-- The four blocks through a point of degree 5 of `B`, other than `B`. -/
theorem pencil_enum {F : Fam P} {B : Finset P} (hB : B ∈ F) {x : P} (hx : x ∈ B) (hd : deg F x = 5) :
    ∃ g : Fin 4 → Finset P, Function.Injective g ∧ (∀ i, g i ∈ F ∧ x ∈ g i ∧ g i ≠ B) ∧
      ∀ G ∈ F, G ≠ B → x ∈ G → ∃ i, g i = G := by
  classical
  have hBp : B ∈ pencil F x := mem_filter.mpr ⟨hB, hx⟩
  have hc : #((pencil F x).erase B) = 4 := by
    rw [card_erase_of_mem hBp]
    unfold deg at hd
    omega
  refine ⟨fun i => (((pencil F x).erase B).equivFinOfCardEq hc).symm i, ?_, ?_, ?_⟩
  · intro i j hij
    exact (((pencil F x).erase B).equivFinOfCardEq hc).symm.injective (Subtype.ext hij)
  · intro i
    have h := ((((pencil F x).erase B).equivFinOfCardEq hc).symm i).2
    obtain ⟨h1, h2⟩ := mem_erase.mp h
    obtain ⟨h3, h4⟩ := mem_filter.mp h2
    exact ⟨h3, h4, h1⟩
  · intro G hG hne hxG
    have hm : G ∈ (pencil F x).erase B := mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hG, hxG⟩⟩
    refine ⟨((pencil F x).erase B).equivFinOfCardEq hc ⟨G, hm⟩, ?_⟩
    simp

/-- The index of the set containing `x`, if any. -/
noncomputable def whichOf (g : Fin 4 → Finset P) (x : P) : Option (Fin 4) := by
  classical
  exact if h : ∃ i, x ∈ g i then some (Classical.choose h) else none

theorem whichOf_some {g : Fin 4 → Finset P} {x : P} (hu : ∀ i j, x ∈ g i → x ∈ g j → i = j) (i : Fin 4) :
    whichOf g x = some i ↔ x ∈ g i := by
  classical
  unfold whichOf
  by_cases h : ∃ i, x ∈ g i
  · rw [dif_pos h]
    constructor
    · intro he
      have := Option.some.inj he
      rw [← this]
      exact Classical.choose_spec h
    · intro hi
      rw [hu _ _ (Classical.choose_spec h) hi]
  · rw [dif_neg h]
    constructor
    · intro he; cases he
    · intro hi; exact absurd ⟨i, hi⟩ h

theorem whichOf_none {g : Fin 4 → Finset P} {x : P} : whichOf g x = none ↔ ∀ i, x ∉ g i := by
  classical
  unfold whichOf
  by_cases h : ∃ i, x ∈ g i
  · rw [dif_pos h]
    constructor
    · intro he; cases he
    · intro hn
      obtain ⟨i, hi⟩ := h
      exact absurd hi (hn i)
  · rw [dif_neg h]
    exact ⟨fun _ i hi => h ⟨i, hi⟩, fun _ => rfl⟩

/-- A block of seven points with one point on `B` which meets each of four cross blocks in exactly one
    point outside `B`: two of its points lie outside `B` on no cross block. -/
theorem extras_card {B G : Finset P} {h : Fin 4 → Finset P} (hG7 : #G = 7) (hGB : #(G ∩ B) = 1)
    (hc : ∀ j, #(G ∩ h j) = 1) (hout : ∀ j, ∀ x ∈ G ∩ h j, x ∉ B)
    (hu : ∀ x, x ∉ B → ∀ j j', x ∈ h j → x ∈ h j' → j = j') :
    #((G.filter fun x => x ∉ B).filter fun x => whichOf h x = none) = 2 := by
  classical
  have h6 : #(G.filter fun x => x ∉ B) = 6 := by
    have h1 := card_filter_add_card_filter_not (s := G) (fun x => x ∈ B)
    have h2 : G.filter (fun x => x ∈ B) = G ∩ B := by
      ext x; simp [mem_filter, mem_inter]
    rw [h2, hGB, hG7] at h1
    omega
  have hfib := card_eq_sum_card_fiberwise (f := whichOf h) (s := G.filter fun x => x ∉ B)
    (t := univ) (fun x _ => mem_coe.mpr (mem_univ _))
  rw [h6, Fintype.sum_option] at hfib
  have hcell : ∀ j : Fin 4, #((G.filter fun x => x ∉ B).filter fun x => whichOf h x = some j) = 1 := by
    intro j
    have : (G.filter fun x => x ∉ B).filter (fun x => whichOf h x = some j) = G ∩ h j := by
      ext x
      simp only [mem_filter, mem_inter]
      constructor
      · rintro ⟨⟨hxG, hxB⟩, hw⟩
        exact ⟨hxG, (whichOf_some (hu x hxB) j).mp hw⟩
      · rintro ⟨hxG, hxh⟩
        have hxB := hout j x (mem_inter.mpr ⟨hxG, hxh⟩)
        exact ⟨⟨hxG, hxB⟩, (whichOf_some (hu x hxB) j).mpr hxh⟩
    rw [this, hc j]
  simp only [hcell, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hfib
  omega

/-- The points outside the anchor block. -/
abbrev Pts (B : Finset P) := {x : P // x ∉ B}

/-- Chart image of a block: the labels of its points outside `B`. -/
def img {B : Finset P} (φ : Pts B ≃ Fin 34) (A : Finset P) : Finset (Fin 34) :=
  univ.filter fun y => (φ.symm y).1 ∈ A

/-- `φ` is a chart: the eight grid blocks have the eight grid masks. -/
def IsChart (F : Fam P) (B : Finset P) (p p' : P) (φ : Pts B ≃ Fin 34) : Prop :=
  ∀ G ∈ F, G ≠ B → (p ∈ G ∨ p' ∈ G) → C41.maskOf (img φ G) ∈ C41.GRIDM

theorem chart_exists {F : Fam P} {B : Finset P} {p p' : P} (h : Anchor F B p p') :
    ∃ φ : Pts B ≃ Fin 34, IsChart F B p p' φ := by
  classical
  obtain ⟨hv, hB, hp, hp', hne, dp, dp', hgrid⟩ := h
  obtain ⟨g, gi, gm, gs⟩ := pencil_enum hB.1 hp dp
  obtain ⟨hh, hi, hm, hs⟩ := pencil_enum hB.1 hp' dp'
  -- basic facts
  have gB : ∀ i x, x ∈ g i → x ∈ B → x = p := fun i x hx hxB =>
    eq_of_mem_B hB (gm i).1 (gm i).2.2 hx hxB (gm i).2.1 hp
  have hB' : ∀ j x, x ∈ hh j → x ∈ B → x = p' := fun j x hx hxB =>
    eq_of_mem_B hB (hm j).1 (hm j).2.2 hx hxB (hm j).2.1 hp'
  have ug : ∀ x, x ∉ B → ∀ i i', x ∈ g i → x ∈ g i' → i = i' := by
    intro x hx i i' h1 h2
    refine gi (two_blocks hv (gm i).1 (gm i').1 (gm i).2.1 (gm i').2.1 h1 h2 ?_)
    rintro rfl
    exact hx hp
  have uh : ∀ x, x ∉ B → ∀ j j', x ∈ hh j → x ∈ hh j' → j = j' := by
    intro x hx j j' h1 h2
    refine hi (two_blocks hv (hm j).1 (hm j').1 (hm j).2.1 (hm j').2.1 h1 h2 ?_)
    rintro rfl
    exact hx hp'
  have hcellB : ∀ i j x, x ∈ g i → x ∈ hh j → x ∉ B := by
    intro i j x h1 h2 hxB
    exact hne ((gB i x h1 hxB).symm.trans (hB' j x h2 hxB))
  have hgh : ∀ i j, g i ≠ hh j := by
    intro i j he
    have : p ∈ hh j := he ▸ (gm i).2.1
    exact hne (hB' j p this hp)
  have hcell : ∀ i j, #(g i ∩ hh j) = 1 := by
    intro i j
    have h1 := hv.2 (g i) (gm i).1 (hh j) (hm j).1 (hgh i j)
    have h2 := hgrid (g i) (gm i).1 (hh j) (hm j).1 (gm i).2.1 (hm j).2.1
    omega
  have hcell' : ∀ i j, #(hh j ∩ g i) = 1 := fun i j => by rw [inter_comm]; exact hcell i j
  have g7 : ∀ i, #(g i) = 7 := fun i => hv.1 _ (gm i).1
  have h7 : ∀ j, #(hh j) = 7 := fun j => hv.1 _ (hm j).1
  have gB1 : ∀ i, #(g i ∩ B) = 1 := fun i => hB.2 _ (gm i).1 (gm i).2.2
  have hB1 : ∀ j, #(hh j ∩ B) = 1 := fun j => hB.2 _ (hm j).1 (hm j).2.2
  -- signatures and their fibres
  let sigP : P → Option (Fin 4) × Option (Fin 4) := fun x => (whichOf g x, whichOf hh x)
  let FibP : Option (Fin 4) × Option (Fin 4) → Finset P := fun t =>
    (univ.filter fun x : P => x ∉ B).filter fun x => sigP x = t
  have K1 : ∀ i j, #(FibP (some i, some j)) = 1 := by
    intro i j
    have : FibP (some i, some j) = g i ∩ hh j := by
      ext x
      simp only [FibP, sigP, mem_filter, mem_univ, true_and, mem_inter, Prod.mk.injEq]
      constructor
      · rintro ⟨hxB, h1, h2⟩
        exact ⟨(whichOf_some (ug x hxB) i).mp h1, (whichOf_some (uh x hxB) j).mp h2⟩
      · rintro ⟨h1, h2⟩
        have hxB := hcellB i j x h1 h2
        exact ⟨hxB, (whichOf_some (ug x hxB) i).mpr h1, (whichOf_some (uh x hxB) j).mpr h2⟩
    rw [this, hcell i j]
  have K2 : ∀ i, #(FibP (some i, none)) = 2 := by
    intro i
    have : FibP (some i, none) = ((g i).filter fun x => x ∉ B).filter fun x => whichOf hh x = none := by
      ext x
      simp only [FibP, sigP, mem_filter, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨hxB, h1, h2⟩
        exact ⟨⟨(whichOf_some (ug x hxB) i).mp h1, hxB⟩, h2⟩
      · rintro ⟨⟨h1, hxB⟩, h2⟩
        exact ⟨hxB, (whichOf_some (ug x hxB) i).mpr h1, h2⟩
    rw [this]
    exact extras_card (g7 i) (gB1 i) (hcell i)
      (fun j x hx => hcellB i j x (mem_inter.mp hx).1 (mem_inter.mp hx).2) uh
  have K3 : ∀ j, #(FibP (none, some j)) = 2 := by
    intro j
    have : FibP (none, some j) = ((hh j).filter fun x => x ∉ B).filter fun x => whichOf g x = none := by
      ext x
      simp only [FibP, sigP, mem_filter, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨hxB, h1, h2⟩
        exact ⟨⟨(whichOf_some (uh x hxB) j).mp h2, hxB⟩, h1⟩
      · rintro ⟨⟨h1, hxB⟩, h2⟩
        exact ⟨hxB, h2, (whichOf_some (uh x hxB) j).mpr h1⟩
    rw [this]
    exact extras_card (h7 j) (hB1 j) (fun i => hcell' i j)
      (fun i x hx => hcellB i j x (mem_inter.mp hx).2 (mem_inter.mp hx).1) ug
  have K4 : #(FibP (none, none)) = 2 := by
    have h34 : #(univ.filter fun x : P => x ∉ B) = 34 := by
      have h1 := card_filter_add_card_filter_not (s := (univ : Finset P)) (fun x => x ∈ B)
      have h2 : (univ : Finset P).filter (fun x => x ∈ B) = B := by ext x; simp
      rw [h2, hv.1 B hB.1, card_univ, Fintype.card_fin] at h1
      omega
    have hfib := card_eq_sum_card_fiberwise (f := sigP) (s := univ.filter fun x : P => x ∉ B)
      (t := univ) (fun x _ => mem_coe.mpr (mem_univ _))
    rw [h34, Fintype.sum_prod_type, Fintype.sum_option] at hfib
    have e1 : ∀ a : Fin 4, ∑ y : Option (Fin 4), #(FibP (some a, y)) = 6 := by
      intro a
      rw [Fintype.sum_option]
      simp only [K1, K2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have e0 : ∑ y : Option (Fin 4), #(FibP (none, y)) = #(FibP (none, none)) + 8 := by
      rw [Fintype.sum_option]
      simp only [K3, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hfib' : 34 = ∑ y : Option (Fin 4), #(FibP (none, y)) + ∑ a : Fin 4, ∑ y : Option (Fin 4), #(FibP (some a, y)) := hfib
    rw [e0] at hfib'
    simp only [e1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hfib'
    omega
  have Kall : ∀ t, #(FibP t) = C41.fibY t := by
    rintro ⟨a, b⟩
    cases a with
    | none =>
      cases b with
      | none => exact K4
      | some j => exact K3 j
    | some i =>
      cases b with
      | none => exact K2 i
      | some j => exact K1 i j
  -- the bijection
  let sigX : Pts B → Option (Fin 4) × Option (Fin 4) := fun x => sigP x.1
  have hcard : ∀ t, Fintype.card {x : Pts B // sigX x = t} = Fintype.card {y : Fin 34 // C41.sigY y = t} := by
    intro t
    rw [Fintype.card_subtype, Fintype.card_subtype, C41.fibY_card t, ← Kall t]
    have : (univ.filter fun x : Pts B => sigX x = t).image Subtype.val = FibP t := by
      ext a
      simp only [FibP, sigX, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, hx⟩
      · rintro ⟨haB, ha⟩
        exact ⟨⟨a, haB⟩, ha, rfl⟩
    rw [← this, card_image_of_injective _ Subtype.val_injective]
  let φ : Pts B ≃ Fin 34 := Equiv.ofFiberEquiv fun t => Fintype.equivOfCardEq (hcard t)
  have hφ : ∀ x : Pts B, C41.sigY (φ x) = sigX x := fun x => Equiv.ofFiberEquiv_map _ x
  refine ⟨φ, ?_⟩
  intro G hG hGB hpG
  rcases hpG with hpG | hpG
  · obtain ⟨i, rfl⟩ := gs G hG hGB hpG
    have : img φ (g i) = C41.rowBlock i := by
      ext y
      simp only [img, C41.rowBlock, mem_filter, mem_univ, true_and]
      have h1 := hφ (φ.symm y)
      rw [Equiv.apply_symm_apply] at h1
      have h2 : C41.rowIdx y = whichOf g (φ.symm y).1 := congrArg Prod.fst h1
      rw [h2]
      exact (whichOf_some (ug _ (φ.symm y).2) i).symm
    rw [this]
    exact C41.mask_rowBlock i
  · obtain ⟨j, rfl⟩ := hs G hG hGB hpG
    have : img φ (hh j) = C41.colBlock j := by
      ext y
      simp only [img, C41.colBlock, mem_filter, mem_univ, true_and]
      have h1 := hφ (φ.symm y)
      rw [Equiv.apply_symm_apply] at h1
      have h2 : C41.colIdx y = whichOf hh (φ.symm y).1 := congrArg Prod.snd h1
      rw [h2]
      exact (whichOf_some (uh _ (φ.symm y).2) j).symm
    rw [this]
    exact C41.mask_colBlock j

end FortyOne
