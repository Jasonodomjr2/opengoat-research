import Bundle

/- Jasonodomjr2 with ChatGPT. Six bundles form six columns on the ordinary
   blocks. The points left over away from the exceptional center form the seventh. -/
namespace Packing43.Upgrade.ThirtyFour.Matching
open Finset
variable (B : Idx → Finset Pt)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (cap : ∀ x, (pen B x).card ≤ 6)
  (matchg : ∀ i, g B i ≤ 1)
  (excess : (∑ x, z B x) ≤ 1)

private theorem columns (D : Finset (Finset Pt)) (hD : D.card = 7)
    (width : ∀ P ∈ D, P.card = 6)
    (sep : ∀ P ∈ D, ∀ Q ∈ D, P ≠ Q → Disjoint P Q)
    (e : Pt) (avoid : ∀ P ∈ D, e ∉ P)
    (cover : ∀ x : Pt, x ≠ e → ∃ P ∈ D, x ∈ P)
    (rows : ∀ i, g B i = 1 → e ∉ B i)
    (hits : ∀ i, g B i = 1 → ∀ P ∈ D, (B i ∩ P).card = 1) :
    ∃ col : Pt → Fin 7, (∀ c, (univ.filter fun z => z ≠ e ∧ col z = c).card = 6) ∧
      (∀ i, g B i = 1 → ∀ c, ((B i).filter fun z => col z = c).card = 1) := by
  let E := equivFinOfCardEq hD
  have existsP (z : Pt) (hz : z ≠ e) : ∃ P : D, z ∈ P.val := by
    obtain ⟨P,hP,mem⟩ := cover z hz
    exact ⟨⟨P,hP⟩,mem⟩
  let col (z : Pt) := if h : z ≠ e then E (existsP z h).choose else (0 : Fin 7)
  have iffMem (c : Fin 7) (z : Pt) (hz : z ≠ e) : col z = c ↔ z ∈ (E.symm c).val := by
    let P := (existsP z hz).choose
    have zp : z ∈ P.val := (existsP z hz).choose_spec
    have eq : col z = E P := dite_eq_left hz
    rw [eq]
    constructor
    · intro h
      rw [← h,E.symm_apply_apply]
      exact zp
    intro h
    have same : P.val = (E.symm c).val := by
      by_contra ne
      exact disjoint_left.mp (sep _ P.property _ (E.symm c).property ne) zp h
    rw [show P = E.symm c from Subtype.ext same,E.apply_symm_apply]
  refine ⟨col,?_,?_⟩
  · intro c
    have eq : (univ.filter fun z => z ≠ e ∧ col z = c) = (E.symm c).val := by
      ext z
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · exact fun h => (iffMem c z h.1).mp h.2
      intro h
      have hz : z ≠ e := fun ez => avoid _ (E.symm c).property (ez ▸ h)
      exact ⟨hz,(iffMem c z hz).mpr h⟩
    rw [eq,width _ (E.symm c).property]
  intro i hi c
  have eq : ((B i).filter fun z => col z = c) = B i ∩ (E.symm c).val := by
    ext z
    simp only [mem_filter,mem_inter]
    by_cases hz : z = e
    · subst z
      simp [rows i hi]
    rw [iffMem c z hz]
  rw [eq,hits i hi _ (E.symm c).property]


include size linear cap matchg excess in
theorem projectSix (D : Finset (Finset Pt)) (hD : D.card = 6)
    (bundles : ∀ P ∈ D, Bundle B P)
    (sep : ∀ P ∈ D, ∀ Q ∈ D, P ≠ Q → Disjoint P Q)
    (e : Pt) (he : (pen B e).card = 4) (avoid : ∀ P ∈ D, e ∉ P)
    (hits : ∀ i, g B i = 1 → ∀ P ∈ D, (B i ∩ P).card = 1) :
    ∃ col : Pt → Fin 7, (∀ c, (univ.filter fun z => z ≠ e ∧ col z = c).card = 6) ∧
      (∀ i, g B i = 1 → ∀ c, ((B i).filter fun z => col z = c).card = 1) := by
  let U := D.biUnion (fun P => P)
  let X := (univ : Finset Pt).erase e
  let R := X \ U
  have inc (P : Finset Pt) (hP : P ∈ D) : P ⊆ U :=
    fun _ hz => mem_biUnion.mpr ⟨P,hP,hz⟩
  have ux : U ⊆ X := by
    intro z hz
    obtain ⟨P,hP,zp⟩ := mem_biUnion.mp hz
    exact mem_erase.mpr ⟨fun eq => avoid P hP (eq ▸ zp),mem_univ _⟩
  have n : U.card = 36 := by
    unfold U
    rw [card_biUnion (fun P hP Q hQ ne => sep P hP Q hQ ne)]
    have w : ∀ P ∈ D, P.card = 6 := fun P hP => (bundles P hP).1
    rw [sum_congr rfl w,sum_const,nsmul_eq_mul,Nat.cast_id,hD]
    decide
  have rn : R.card = 6 := by
    unfold R
    rw [card_sdiff_of_subset ux,n]
    unfold X
    rw [card_erase_of_mem (mem_univ _),card_fin]
  have no : R ∉ D := by
    intro hR
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < R.card by omega)
    exact (mem_sdiff.mp hz).2 (inc R hR hz)
  have rd (P : Finset Pt) (hP : P ∈ D) : Disjoint R P :=
    disjoint_left.mpr fun _ hr hp => (mem_sdiff.mp hr).2 (inc P hP hp)
  have rows (i : Idx) (hi : g B i = 1) : e ∉ B i := by
    intro h
    have t : i ∈ pen B e := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [← specialRows B size linear cap matchg excess e he] at t
    exact (mem_sdiff.mp t).2 (mem_filter.mpr ⟨mem_univ _,hi⟩)

  have rh (i : Idx) (hi : g B i = 1) : (B i ∩ R).card = 1 := by
    have ub : B i ∩ U = D.biUnion (fun P => B i ∩ P) := by
      ext z
      constructor
      · intro h
        obtain ⟨zi,zu⟩ := mem_inter.mp h
        obtain ⟨P,hP,zp⟩ := mem_biUnion.mp zu
        exact mem_biUnion.mpr ⟨P,hP,mem_inter.mpr ⟨zi,zp⟩⟩
      intro h
      obtain ⟨P,hP,hz⟩ := mem_biUnion.mp h
      exact mem_inter.mpr ⟨(mem_inter.mp hz).1,inc P hP (mem_inter.mp hz).2⟩
    have cnt : (B i ∩ U).card = 6 := by
      rw [ub,card_biUnion]
      · rw [sum_congr rfl (hits i hi),sum_const,nsmul_eq_mul,Nat.cast_id,hD,mul_one]
      intro P hP Q hQ ne
      exact (sep P hP Q hQ ne).mono inter_subset_right inter_subset_right
    have er : B i ∩ R = B i \ (B i ∩ U) := by
      ext z
      by_cases zi : z ∈ B i
      · have zx : z ∈ X := mem_erase.mpr ⟨fun eq => rows i hi (eq ▸ zi),mem_univ _⟩
        simp [R,zi,zx]
      simp [zi]
    rw [er,card_sdiff_of_subset inter_subset_left,cnt,size]
  apply columns B (insert R D) (by rw [card_insert_of_notMem no,hD]) _ _ e _ _ rows
  · intro i hi P hp
    rcases mem_insert.mp hp with rfl | hP
    · exact rh i hi
    exact hits i hi P hP
  · intro P hp
    rcases mem_insert.mp hp with rfl | hP
    · exact rn
    exact (bundles P hP).1
  · intro P hp Q hq ne
    rcases mem_insert.mp hp with rfl | hP
    · rcases mem_insert.mp hq with rfl | hQ
      · exact (ne rfl).elim
      exact rd Q hQ
    rcases mem_insert.mp hq with rfl | hQ
    · exact (rd P hP).symm
    exact sep P hP Q hQ ne
  · intro P h
    rcases mem_insert.mp h with rfl | hP
    · exact fun hr => (mem_erase.mp (mem_sdiff.mp hr).1).1 rfl
    exact avoid P hP
  intro z hz
  by_cases zu : z ∈ U
  · obtain ⟨P,hP,zp⟩ := mem_biUnion.mp zu
    exact ⟨P,mem_insert_of_mem hP,zp⟩
  exact ⟨R,mem_insert_self _ _,mem_sdiff.mpr ⟨mem_erase.mpr ⟨hz,mem_univ _⟩,zu⟩⟩

end Packing43.Upgrade.ThirtyFour.Matching
#print axioms Packing43.Upgrade.ThirtyFour.Matching.projectSix
