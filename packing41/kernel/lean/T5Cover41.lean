import T5Chart41
/-
  T5Cover41: reduction of the five-pencil statement for ALL third classes to a coverage statement.
  (Jasonodomjr2 / Claude.)

  `TabHom π`: the map `π` of catalogue indices preserves "disjoint" and "meets exactly once".
  `RepsCover` (obligation O4 of VERIFICATION_PLAN.md, NOT proved here): every set of four pairwise
  disjoint catalogue rows is carried onto one of the 438 representatives by such a map.
  `t5_all_classes`: assuming `RepsCover`, no third class at all admits a fourth class, a fifth class
  and one further row.  Chart symmetries (row/column permutations, transposition, exchanges of extra
  and free points) induce such maps; proving coverage with certificates is the remaining work.
-/
namespace C41
open Finset

/-- No catalogue row is disjoint from itself (kernel computation over the table). -/
theorem noSelf_check :
    (List.range 1944).all (fun v => !((rowOf v).1.testBit v)) = true := by decide +kernel

theorem noSelf (v : Nat) (hv : v < 1944) : ¬ bits (rowOf v).1 v := by
  have h := List.all_eq_true.mp noSelf_check v (List.mem_range.mpr hv)
  intro hb
  unfold bits at hb
  rw [hb] at h
  exact Bool.false_ne_true h

/-- `π` preserves the two table relations on the catalogue. -/
structure TabHom (π : Nat → Nat) : Prop where
  lt : ∀ v, v < 1944 → π v < 1944
  disj : ∀ u v, u < 1944 → v < 1944 → bits (rowOf v).1 u → bits (rowOf (π v)).1 (π u)
  meet : ∀ u v, u < 1944 → v < 1944 → bits (rowOf v).2 u → bits (rowOf (π v)).2 (π u)

/-- Obligation O4 (not proved in this file). -/
def RepsCover : Prop :=
  ∀ A : Finset Nat, A.card = 4 → (∀ a ∈ A, a < 1944) →
    (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → bits (rowOf a).1 a') →
    ∃ π : Nat → Nat, TabHom π ∧ ∃ rows ∈ reps438, ∀ q ∈ rows, ∃ a ∈ A, π a = q

theorem t5_all_classes (hcov : RepsCover) (A S4 S5 : Finset Nat) (x : Nat)
    (hA4 : A.card = 4) (hAlt : ∀ a ∈ A, a < 1944)
    (hAd : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → bits (rowOf a).1 a')
    (hS4 : ∀ r ∈ S4, r < 1944) (hS5 : ∀ r ∈ S5, r < 1944) (hx : x < 1944)
    (h4 : S4.card = 4) (h5 : S5.card = 4)
    (d4 : ∀ r ∈ S4, ∀ r' ∈ S4, r ≠ r' → bits (rowOf r).1 r')
    (d5 : ∀ r ∈ S5, ∀ r' ∈ S5, r ≠ r' → bits (rowOf r).1 r')
    (m34 : ∀ r ∈ S4, ∀ a ∈ A, bits (rowOf a).2 r)
    (m35 : ∀ r ∈ S5, ∀ a ∈ A, bits (rowOf a).2 r)
    (m45 : ∀ r ∈ S5, ∀ r' ∈ S4, bits (rowOf r').2 r)
    (mx3 : ∀ a ∈ A, bits (rowOf a).2 x)
    (mx4 : ∀ r ∈ S4, bits (rowOf r).2 x)
    (mx5 : ∀ r ∈ S5, bits (rowOf r).2 x) : False := by
  obtain ⟨π, hπ, rows, hrows, hq⟩ := hcov A hA4 hAlt hAd
  have inj : ∀ S : Finset Nat, (∀ r ∈ S, r < 1944) →
      (∀ r ∈ S, ∀ r' ∈ S, r ≠ r' → bits (rowOf r).1 r') → Set.InjOn π S := by
    intro S hlt hd r hr r' hr' heq
    by_contra hne
    have h := hπ.disj r' r (hlt r' hr') (hlt r hr) (hd r hr r' hr' hne)
    rw [heq] at h
    exact noSelf (π r') (hπ.lt r' (hlt r' hr')) h
  have base : ∀ r, r < 1944 → (∀ a ∈ A, bits (rowOf a).2 r) → bits (baseOf rows FULL) (π r) := by
    intro r hr h
    rw [bits_baseOf]
    refine ⟨(bits_FULL _).mpr (hπ.lt r hr), ?_⟩
    intro q hq'
    obtain ⟨a, ha, rfl⟩ := hq q hq'
    exact hπ.meet r a hr (hAlt a ha) (h a ha)
  refine t5_readable rows hrows (S4.image π) (S5.image π) (π x) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Finset.card_image_of_injOn (inj S4 hS4 d4), h4]
  · rw [Finset.card_image_of_injOn (inj S5 hS5 d5), h5]
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
    exact base r0 (hS4 r0 hr0) (m34 r0 hr0)
  · intro r hr r' hr' hne
    obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hr'
    have hne0 : r0 ≠ r1 := fun e => hne (by rw [e])
    exact hπ.disj r1 r0 (hS4 r1 hr1) (hS4 r0 hr0) (d4 r0 hr0 r1 hr1 hne0)
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
    exact base r0 (hS5 r0 hr0) (m35 r0 hr0)
  · intro r hr r' hr'
    obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hr'
    exact hπ.meet r0 r1 (hS5 r0 hr0) (hS4 r1 hr1) (m45 r0 hr0 r1 hr1)
  · intro r hr r' hr' hne
    obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hr'
    have hne0 : r0 ≠ r1 := fun e => hne (by rw [e])
    exact hπ.disj r1 r0 (hS5 r1 hr1) (hS5 r0 hr0) (d5 r0 hr0 r1 hr1 hne0)
  · exact base x hx mx3
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
    exact hπ.meet x r0 hx (hS4 r0 hr0) (mx4 r0 hr0)
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
    exact hπ.meet x r0 hx (hS5 r0 hr0) (mx5 r0 hr0)

#print axioms t5_all_classes

end C41
