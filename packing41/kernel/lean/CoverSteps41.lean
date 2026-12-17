import PtHom41
/-
  CoverSteps41: the coverage statement `RepsCover` (obligation O4) follows from four one-row extension
  statements.  (Jasonodomjr2 / Claude.)

  `StepCert R0 R1`: for every list `R` in `R0` and every catalogue row `w` disjoint from all rows of
  `R`, some chart symmetry (`PtHom`: a row map induced by a point map which permutes the grid blocks)
  carries `R` together with `w` onto a list of `R1`.
  With stage lists `[[]]`, `R1` (single rows), `R2` (pairs), `R3` (triples) and `reps438`, the four step
  statements imply `RepsCover`.  The step statements are the finite checks still to be done
  (11,600 certificates in total according to the Python count).
-/
namespace C41
open Finset

def StepCert (R0 R1 : List (List Nat)) : Prop :=
  ∀ R ∈ R0, ∀ w, w < 1944 → (∀ q ∈ R, bits (rowOf q).1 w) →
    ∃ π : Nat → Nat, PtHom π ∧ ∃ R' ∈ R1, ∀ q' ∈ R', q' = π w ∨ ∃ q ∈ R, π q = q'

def Cover (j : Nat) (Rj : List (List Nat)) : Prop :=
  ∀ A : Finset Nat, A.card = j → (∀ a ∈ A, a < 1944) →
    (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → bits (rowOf a).1 a') →
    ∃ π : Nat → Nat, PtHom π ∧ ∃ R ∈ Rj, ∀ q ∈ R, ∃ a ∈ A, π a = q

theorem tabHom_id : TabHom (fun v => v) :=
  ⟨fun _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩

theorem tabHom_comp {π₁ π₂ : Nat → Nat} (h₁ : TabHom π₁) (h₂ : TabHom π₂) :
    TabHom (fun v => π₂ (π₁ v)) :=
  ⟨fun v hv => h₂.lt _ (h₁.lt v hv),
   fun u v hu hv h => h₂.disj _ _ (h₁.lt u hu) (h₁.lt v hv) (h₁.disj u v hu hv h),
   fun u v hu hv h => h₂.meet _ _ (h₁.lt u hu) (h₁.lt v hv) (h₁.meet u v hu hv h)⟩

theorem cover_zero : Cover 0 [[]] := by
  intro A _ _ _
  exact ⟨fun v => v, ptHom_id pts_bound, [], List.mem_singleton.mpr rfl, fun q hq => absurd hq List.not_mem_nil⟩

theorem cover_succ {j : Nat} {R0 R1 : List (List Nat)} (hc : Cover j R0) (hs : StepCert R0 R1) :
    Cover (j + 1) R1 := by
  intro A hA hlt hd
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw⟩ := hne
  obtain ⟨π₁, h₁, R, hR, hRq⟩ := hc (A.erase w) (by rw [Finset.card_erase_of_mem hw, hA]; rfl)
    (fun a ha => hlt a (Finset.mem_of_mem_erase ha))
    (fun a ha a' ha' hne => hd a (Finset.mem_of_mem_erase ha) a' (Finset.mem_of_mem_erase ha') hne)
  have hdisj : ∀ q ∈ R, bits (rowOf q).1 (π₁ w) := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := hRq q hq
    have ha' := Finset.mem_erase.mp ha
    exact h₁.tab.disj w a (hlt w hw) (hlt a ha'.2) (hd a ha'.2 w hw ha'.1)
  obtain ⟨π₂, h₂, R', hR', hq'⟩ := hs R hR (π₁ w) (h₁.tab.lt w (hlt w hw)) hdisj
  refine ⟨fun v => π₂ (π₁ v), ptHom_comp h₁ h₂, R', hR', ?_⟩
  intro q' hq'm
  rcases hq' q' hq'm with rfl | ⟨q, hq, rfl⟩
  · exact ⟨w, hw, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := hRq q hq
    exact ⟨a, Finset.mem_of_mem_erase ha, rfl⟩

/-- The coverage statement used by the five-pencil computation (row maps only). -/
theorem repsCover_of_cover (h : Cover 4 reps438) : RepsCover := by
  intro A hA hlt hd
  obtain ⟨π, hπ, R, hR, hq⟩ := h A hA hlt hd
  exact ⟨π, hπ.tab, R, hR, hq⟩

/-- Obligation O4 reduced to four finite extension statements. -/
theorem repsCover_of_steps {R1 R2 R3 : List (List Nat)} (s0 : StepCert [[]] R1)
    (s1 : StepCert R1 R2) (s2 : StepCert R2 R3) (s3 : StepCert R3 reps438) : RepsCover :=
  repsCover_of_cover (cover_succ (cover_succ (cover_succ (cover_succ cover_zero s0) s1) s2) s3)

#print axioms repsCover_of_steps

end C41
