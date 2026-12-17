import T5Cover41
import PermMask41
import BitsLemmas41
import ExtTables41
/-
  PtHom41: chart symmetries with their point map.  (Jasonodomjr2 / Claude.)

  `PtSym σ`: `σ` is an injective map of the 34 chart points into themselves which permutes the eight
  grid blocks.  `PtHom π`: the map `π` of catalogue rows is induced by such a point map (and therefore
  preserves the two table relations).  Deleted blocks are not catalogue rows; they are transported by
  the point map.
-/
namespace C41

structure PtSym (σ : Nat → Nat) : Prop where
  lt : ∀ p, p < 34 → σ p < 34
  inj : ∀ p p', p < 34 → p' < 34 → σ p = σ p' → p = p'
  grid : ∀ g ∈ GRIDM, permMask σ g ∈ GRIDM

structure PtHom (π : Nat → Nat) : Prop where
  tab : TabHom π
  pt : ∃ σ, PtSym σ ∧ ∀ v, v < 1944 → ptsOf (π v) = permMask σ (ptsOf v)

theorem gridM_lt : ∀ g ∈ GRIDM, g < 2 ^ 34 := by decide +kernel

theorem pts_bound_check :
    (List.range 1944).all (fun v => Nat.blt (ptsOf v) (2 ^ 34)) = true := by decide +kernel

theorem pts_bound (v : Nat) (hv : v < 1944) : ptsOf v < 2 ^ 34 := by
  have h := List.all_eq_true.mp pts_bound_check v (List.mem_range.mpr hv)
  simpa [Nat.blt_eq] using h

theorem permMask_id (m : Nat) (hm : m < 2 ^ 34) : permMask (fun p => p) m = m := by
  apply eq_of_bits'
  intro q
  rw [permMask_bits]
  constructor
  · rintro ⟨p, _, hb, rfl⟩; exact hb
  · intro hb; exact ⟨q, bits_lt_of_lt hm hb, hb, rfl⟩

theorem permMask_comp (σ₁ σ₂ : Nat → Nat) (h₁ : ∀ p, p < 34 → σ₁ p < 34) (m : Nat) :
    permMask (fun p => σ₂ (σ₁ p)) m = permMask σ₂ (permMask σ₁ m) := by
  apply eq_of_bits'
  intro q
  rw [permMask_bits, permMask_bits]
  constructor
  · rintro ⟨p, hp, hb, rfl⟩
    exact ⟨σ₁ p, h₁ p hp, (permMask_bits σ₁ m _).mpr ⟨p, hp, hb, rfl⟩, rfl⟩
  · rintro ⟨p', _, hb, rfl⟩
    obtain ⟨p, hp, hb', rfl⟩ := (permMask_bits σ₁ m p').mp hb
    exact ⟨p, hp, hb', rfl⟩

theorem ptSym_id : PtSym (fun p => p) :=
  ⟨fun _ h => h, fun _ _ _ _ h => h, fun g hg => by rw [permMask_id g (gridM_lt g hg)]; exact hg⟩

theorem ptSym_comp {σ₁ σ₂ : Nat → Nat} (h₁ : PtSym σ₁) (h₂ : PtSym σ₂) : PtSym (fun p => σ₂ (σ₁ p)) :=
  ⟨fun p hp => h₂.lt _ (h₁.lt p hp),
   fun p p' hp hp' e => h₁.inj p p' hp hp' (h₂.inj _ _ (h₁.lt p hp) (h₁.lt p' hp') e),
   fun g hg => by rw [permMask_comp σ₁ σ₂ h₁.lt]; exact h₂.grid _ (h₁.grid g hg)⟩

theorem ptHom_id (hb : ∀ v, v < 1944 → ptsOf v < 2 ^ 34) : PtHom (fun v => v) :=
  ⟨⟨fun _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩,
   fun p => p, ptSym_id, fun v hv => (permMask_id _ (hb v hv)).symm⟩

theorem ptHom_comp {π₁ π₂ : Nat → Nat} (h₁ : PtHom π₁) (h₂ : PtHom π₂) : PtHom (fun v => π₂ (π₁ v)) := by
  obtain ⟨t₁, σ₁, s₁, p₁⟩ := h₁
  obtain ⟨t₂, σ₂, s₂, p₂⟩ := h₂
  refine ⟨⟨fun v hv => t₂.lt _ (t₁.lt v hv),
    fun u v hu hv h => t₂.disj _ _ (t₁.lt u hu) (t₁.lt v hv) (t₁.disj u v hu hv h),
    fun u v hu hv h => t₂.meet _ _ (t₁.lt u hu) (t₁.lt v hv) (t₁.meet u v hu hv h)⟩,
    fun p => σ₂ (σ₁ p), ptSym_comp s₁ s₂, fun v hv => ?_⟩
  rw [p₂ _ (t₁.lt v hv), p₁ v hv, permMask_comp σ₁ σ₂ s₁.lt]

end C41
