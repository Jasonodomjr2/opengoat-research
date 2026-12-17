import ChartMap41
import FullRow41
/-
  MaskCalc41: masks of blocks under a chart, and how incidences of blocks become mask relations.
  (Jasonodomjr2 / Claude.)
-/
namespace FortyOne
open Finset

variable {F : Fam P} {B : Finset P}

/-- The 34-bit mask of the points of a block outside the anchor block. -/
def mask (φ : Pts B ≃ Fin 34) (A : Finset P) : Nat := C41.maskOf (img φ A)

theorem mem_img (φ : Pts B ≃ Fin 34) (A : Finset P) (y : Fin 34) : y ∈ img φ A ↔ (φ.symm y).1 ∈ A := by
  simp [img]

theorem img_inter (φ : Pts B ≃ Fin 34) (A A' : Finset P) : img φ (A ∩ A') = img φ A ∩ img φ A' := by
  ext y
  simp [img]

theorem card_img (φ : Pts B ≃ Fin 34) (A : Finset P) : #(img φ A) = #(A.filter fun x => x ∉ B) := by
  classical
  have h1 : img φ A = (univ.filter fun x : Pts B => x.1 ∈ A).map φ.toEmbedding := by
    ext y
    simp only [img, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h; exact ⟨φ.symm y, h, φ.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  have h2 : (univ.filter fun x : Pts B => x.1 ∈ A).image Subtype.val = A.filter fun x => x ∉ B := by
    ext a
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨hx, x.2⟩
    · rintro ⟨ha, haB⟩; exact ⟨⟨a, haB⟩, ha, rfl⟩
  rw [h1, card_map, ← h2, card_image_of_injective _ Subtype.val_injective]

theorem mask_and (φ : Pts B ≃ Fin 34) (A A' : Finset P) :
    mask φ A &&& mask φ A' = C41.maskOf (img φ (A ∩ A')) := by
  unfold mask
  rw [C41.maskOf_inter, img_inter]

theorem mask_and_zero_iff (φ : Pts B ≃ Fin 34) (A A' : Finset P) :
    mask φ A &&& mask φ A' = 0 ↔ (A ∩ A').filter (fun x => x ∉ B) = ∅ := by
  rw [mask_and, C41.maskOf_eq_zero, ← card_eq_zero, card_img, card_eq_zero]

theorem mask_and_single (φ : Pts B ≃ Fin 34) (A A' : Finset P)
    (h : #((A ∩ A').filter fun x => x ∉ B) = 1) : C41.Single (mask φ A &&& mask φ A') := by
  rw [mask_and]
  have h1 : #(img φ (A ∩ A')) = 1 := by rw [card_img, h]
  obtain ⟨y, hy⟩ := card_eq_one.mp h1
  rw [hy, C41.maskOf_singleton]
  exact (C41.single_iff _).mpr ⟨_, rfl⟩

theorem card_out (hv : Valid F) (hB : Isolated F B) {A : Finset P} (hA : A ∈ F) (hne : A ≠ B) :
    #(A.filter fun x => x ∉ B) = 6 := by
  have h1 := card_filter_add_card_filter_not (s := A) (fun x => x ∈ B)
  have h2 : A.filter (fun x => x ∈ B) = A ∩ B := by
    ext x; simp [mem_filter, mem_inter]
  rw [h2, hB.2 A hA hne, hv.1 A hA] at h1
  omega

theorem mask_card6 (hv : Valid F) (hB : Isolated F B) (φ : Pts B ≃ Fin 34) {A : Finset P} (hA : A ∈ F)
    (hne : A ≠ B) : C41.Card6 (mask φ A) :=
  C41.maskOf_card6 (by rw [card_img, card_out hv hB hA hne])

theorem mask_lt (φ : Pts B ≃ Fin 34) (A : Finset P) (i : Nat) (h : C41.bits (mask φ A) i) : i < 34 :=
  C41.maskOf_lt _ i h

/-- Two different blocks through the same point of `B` have disjoint masks. -/
theorem mask_same (hv : Valid F) (φ : Pts B ≃ Fin 34) {A A' : Finset P} (hA : A ∈ F) (hA' : A' ∈ F)
    (hne : A ≠ A') {x : P} (hxB : x ∈ B) (hx : x ∈ A) (hx' : x ∈ A') : mask φ A &&& mask φ A' = 0 := by
  rw [mask_and_zero_iff]
  apply filter_eq_empty_iff.mpr
  intro z hz hzB
  have hz' := mem_inter.mp hz
  by_cases hzx : z = x
  · exact hzB (hzx ▸ hxB)
  · exact hne (two_blocks hv hA hA' hz'.1 hz'.2 hx hx' hzx)

/-- Blocks with different points on `B` have no common point on `B`. -/
theorem inter_out (hB : Isolated F B) {A A' : Finset P} (hA : A ∈ F) (hneA : A ≠ B) (hA' : A' ∈ F)
    (hneA' : A' ≠ B) {x x' : P} (hxB : x ∈ B) (hx : x ∈ A) (hx'B : x' ∈ B) (hx' : x' ∈ A')
    (hxx : x ≠ x') : (A ∩ A').filter (fun z => z ∉ B) = A ∩ A' := by
  apply filter_true_of_mem
  intro z hz hzB
  have hz' := mem_inter.mp hz
  exact hxx ((eq_of_mem_B hB hA hneA hx hxB hz'.1 hzB).trans (eq_of_mem_B hB hA' hneA' hz'.2 hzB hx' hx'B))

theorem ne_of_diff (hB : Isolated F B) {A A' : Finset P} (hA' : A' ∈ F)
    (hneA' : A' ≠ B) {x x' : P} (hxB : x ∈ B) (hx : x ∈ A) (hx'B : x' ∈ B) (hx' : x' ∈ A')
    (hxx : x ≠ x') : A ≠ A' := by
  rintro rfl
  exact hxx (eq_of_mem_B hB hA' hneA' hx hxB hx' hx'B)

/-- Blocks with different points on `B`: disjoint masks iff disjoint blocks. -/
theorem mask_diff_zero (hB : Isolated F B) (φ : Pts B ≃ Fin 34) {A A' : Finset P} (hA : A ∈ F)
    (hneA : A ≠ B) (hA' : A' ∈ F) (hneA' : A' ≠ B) {x x' : P} (hxB : x ∈ B) (hx : x ∈ A)
    (hx'B : x' ∈ B) (hx' : x' ∈ A') (hxx : x ≠ x') :
    mask φ A &&& mask φ A' = 0 ↔ #(A ∩ A') = 0 := by
  rw [mask_and_zero_iff, inter_out hB hA hneA hA' hneA' hxB hx hx'B hx' hxx, card_eq_zero]

/-- Blocks with different points on `B` which meet: a single common chart point. -/
theorem mask_diff_single (hv : Valid F) (hB : Isolated F B) (φ : Pts B ≃ Fin 34) {A A' : Finset P}
    (hA : A ∈ F) (hneA : A ≠ B) (hA' : A' ∈ F) (hneA' : A' ≠ B) {x x' : P} (hxB : x ∈ B) (hx : x ∈ A)
    (hx'B : x' ∈ B) (hx' : x' ∈ A') (hxx : x ≠ x') (hmeet : #(A ∩ A') ≠ 0) :
    C41.Single (mask φ A &&& mask φ A') := by
  apply mask_and_single
  rw [inter_out hB hA hneA hA' hneA' hxB hx hx'B hx' hxx]
  have := hv.2 A hA A' hA' (ne_of_diff hB hA' hneA' hxB hx hx'B hx' hxx)
  omega

theorem mask_diff_le (hv : Valid F) (hB : Isolated F B) (φ : Pts B ≃ Fin 34) {A A' : Finset P}
    (hA : A ∈ F) (hneA : A ≠ B) (hA' : A' ∈ F) (hneA' : A' ≠ B) {x x' : P} (hxB : x ∈ B) (hx : x ∈ A)
    (hx'B : x' ∈ B) (hx' : x' ∈ A') (hxx : x ≠ x') :
    mask φ A &&& mask φ A' = 0 ∨ C41.Single (mask φ A &&& mask φ A') := by
  by_cases h : #(A ∩ A') = 0
  · exact Or.inl ((mask_diff_zero hB φ hA hneA hA' hneA' hxB hx hx'B hx' hxx).mpr h)
  · exact Or.inr (mask_diff_single hv hB φ hA hneA hA' hneA' hxB hx hx'B hx' hxx h)

/-- Different blocks have different masks. -/
theorem mask_inj (hv : Valid F) (hB : Isolated F B) (φ : Pts B ≃ Fin 34) {A A' : Finset P} (hA : A ∈ F)
    (hneA : A ≠ B) (hA' : A' ∈ F) (h : mask φ A = mask φ A') : A = A' := by
  have himg : img φ A = img φ A' := C41.maskOf_inj h
  have hsub : ∀ x, x ∉ B → x ∈ A → x ∈ A' := by
    intro x hxB hx
    have h1 : φ ⟨x, hxB⟩ ∈ img φ A := by rw [mem_img]; simpa using hx
    rw [himg, mem_img] at h1
    simpa using h1
  have h6 := card_out hv hB hA hneA
  have h2 : 1 < #(A.filter fun x => x ∉ B) := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h2
  obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
  obtain ⟨hb1, hb2⟩ := mem_filter.mp hb
  exact two_blocks hv hA hA' ha1 (hsub a ha2 ha1) hb1 (hsub b hb2 hb1) hab

theorem gridM_card : C41.GRIDM.toFinset.card = 8 := by decide +kernel

/-- Every grid mask is the mask of a grid block. -/
theorem grid_surj {p p' : P} (h : Anchor F B p p') (φ : Pts B ≃ Fin 34) (hc : IsChart F B p p' φ) :
    ∀ g ∈ C41.GRIDM, ∃ G ∈ F, G ≠ B ∧ (p ∈ G ∨ p' ∈ G) ∧ mask φ G = g := by
  classical
  obtain ⟨hv, hB, hp, hp', hne, dp, dp', hgrid⟩ := h
  have hBp : B ∈ pencil F p := mem_filter.mpr ⟨hB.1, hp⟩
  have hBp' : B ∈ pencil F p' := mem_filter.mpr ⟨hB.1, hp'⟩
  have c1 : #((pencil F p).erase B) = 4 := by
    rw [card_erase_of_mem hBp]; unfold deg at dp; omega
  have c2 : #((pencil F p').erase B) = 4 := by
    rw [card_erase_of_mem hBp']; unfold deg at dp'; omega
  have hmem : ∀ G, G ∈ (pencil F p).erase B ∪ (pencil F p').erase B ↔
      G ∈ F ∧ G ≠ B ∧ (p ∈ G ∨ p' ∈ G) := by
    intro G
    simp only [mem_union, mem_erase, pencil, mem_filter]
    tauto
  have hdisj : Disjoint ((pencil F p).erase B) ((pencil F p').erase B) := by
    rw [disjoint_left]
    intro G h1 h2
    obtain ⟨n1, m1⟩ := mem_erase.mp h1
    obtain ⟨_, m2⟩ := mem_erase.mp h2
    obtain ⟨hG, hpG⟩ := mem_filter.mp m1
    obtain ⟨_, hpG'⟩ := mem_filter.mp m2
    exact hne (eq_of_mem_B hB hG n1 hpG hp hpG' hp')
  have c8 : #((pencil F p).erase B ∪ (pencil F p').erase B) = 8 := by
    rw [card_union_of_disjoint hdisj, c1, c2]
  have hinj : Set.InjOn (mask φ) ↑((pencil F p).erase B ∪ (pencil F p').erase B) := by
    intro G hG G' hG' he
    obtain ⟨g1, g2, _⟩ := (hmem G).mp (mem_coe.mp hG)
    obtain ⟨g1', _, _⟩ := (hmem G').mp (mem_coe.mp hG')
    exact mask_inj hv hB φ g1 g2 g1' he
  have hsub : ((pencil F p).erase B ∪ (pencil F p').erase B).image (mask φ) ⊆ C41.GRIDM.toFinset := by
    intro g hg
    obtain ⟨G, hG, rfl⟩ := mem_image.mp hg
    obtain ⟨g1, g2, g3⟩ := (hmem G).mp hG
    exact List.mem_toFinset.mpr (hc G g1 g2 g3)
  have heq := eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj, c8, gridM_card])
  intro g hg
  have : g ∈ ((pencil F p).erase B ∪ (pencil F p').erase B).image (mask φ) := by
    rw [heq]; exact List.mem_toFinset.mpr hg
  obtain ⟨G, hG, rfl⟩ := mem_image.mp this
  obtain ⟨g1, g2, g3⟩ := (hmem G).mp hG
  exact ⟨G, g1, g2, g3, rfl⟩

/-- A block off the two grid points meets each grid mask in at most one point. -/
theorem mask_grid_le {p p' : P} (h : Anchor F B p p') (φ : Pts B ≃ Fin 34) (hc : IsChart F B p p' φ)
    {A : Finset P} (hA : A ∈ F) (hneA : A ≠ B) (hpA : p ∉ A) (hpA' : p' ∉ A) :
    ∀ g ∈ C41.GRIDM, mask φ A &&& g = 0 ∨ C41.Single (mask φ A &&& g) := by
  intro g hg
  obtain ⟨G, hG, hGB, hpG, rfl⟩ := grid_surj h φ hc g hg
  obtain ⟨x, hx⟩ := card_eq_one.mp (h.iso.2 A hA hneA)
  have hx' : x ∈ A ∩ B := by rw [hx]; exact mem_singleton_self x
  obtain ⟨hxA, hxB⟩ := mem_inter.mp hx'
  rcases hpG with hpG | hpG
  · exact mask_diff_le h.valid h.iso φ hA hneA hG hGB hxB hxA h.hp hpG (fun e => hpA (e ▸ hxA))
  · exact mask_diff_le h.valid h.iso φ hA hneA hG hGB hxB hxA h.hp' hpG (fun e => hpA' (e ▸ hxA))

/-- A block off the two grid points which meets all grid blocks is a catalogue row. -/
theorem mask_full {p p' : P} (h : Anchor F B p p') (φ : Pts B ≃ Fin 34) (hc : IsChart F B p p' φ)
    {A : Finset P} (hA : A ∈ F) (hneA : A ≠ B) (hpA : p ∉ A) (hpA' : p' ∉ A)
    (hmeet : ∀ G ∈ F, G ≠ B → (p ∈ G ∨ p' ∈ G) → #(A ∩ G) ≠ 0) :
    ∃ v, v < 1944 ∧ C41.ptsOf v = mask φ A := by
  refine C41.full_complete _ (mask_lt φ A) (mask_card6 h.valid h.iso φ hA hneA) ?_
  intro g hg
  obtain ⟨G, hG, hGB, hpG, rfl⟩ := grid_surj h φ hc g hg
  obtain ⟨x, hx⟩ := card_eq_one.mp (h.iso.2 A hA hneA)
  have hx' : x ∈ A ∩ B := by rw [hx]; exact mem_singleton_self x
  obtain ⟨hxA, hxB⟩ := mem_inter.mp hx'
  rcases hpG with hpG | hpG
  · exact mask_diff_single h.valid h.iso φ hA hneA hG hGB hxB hxA h.hp hpG (fun e => hpA (e ▸ hxA))
      (hmeet G hG hGB (Or.inl hpG))
  · exact mask_diff_single h.valid h.iso φ hA hneA hG hGB hxB hxA h.hp' hpG (fun e => hpA' (e ▸ hxA))
      (hmeet G hG hGB (Or.inr hpG))

end FortyOne
