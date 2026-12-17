import Mask41
import PtHom41
import EngineDSound41
/-
  MaskMore41: further facts on masks of sets of chart points (bridge groundwork).
  (Jasonodomjr2 / Claude.)
-/
namespace C41
open Finset

theorem maskOf_lt (X : Finset (Fin 34)) (i : Nat) (h : bits (maskOf X) i) : i < 34 := by
  obtain ⟨p, _, rfl⟩ := (maskOf_bits X i).mp h
  exact p.isLt

theorem maskOf_mem (X : Finset (Fin 34)) (p : Fin 34) : bits (maskOf X) p.val ↔ p ∈ X := by
  rw [maskOf_bits]
  constructor
  · rintro ⟨q, hq, he⟩
    rwa [← Fin.ext he]
  · intro h
    exact ⟨p, h, rfl⟩

theorem maskOf_inj {X Y : Finset (Fin 34)} (h : maskOf X = maskOf Y) : X = Y := by
  ext p
  rw [← maskOf_mem X p, ← maskOf_mem Y p, h]

theorem maskOf_eq_zero {X : Finset (Fin 34)} : maskOf X = 0 ↔ X = ∅ :=
  ⟨fun h => maskOf_inj (h.trans maskOf_empty.symm), fun h => by rw [h, maskOf_empty]⟩

theorem maskOf_card6 {X : Finset (Fin 34)} (h : X.card = 6) : Card6 (maskOf X) := by
  unfold Card6
  have : (Finset.range 34).filter (fun i => (maskOf X).testBit i = true) = X.image Fin.val := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨_, hb⟩
      obtain ⟨p, hp, he⟩ := (maskOf_bits X i).mp hb
      exact ⟨p, hp, he⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.isLt, (maskOf_mem X p).mpr hp⟩
  rw [this, Finset.card_image_of_injective _ (fun a b hab => Fin.ext hab), h]

/-- The mask of the image of a point set under a point map. -/
theorem permMask_maskOf (σ : Nat → Nat) (σ' : Fin 34 → Fin 34) (h : ∀ y, (σ' y).val = σ y.val)
    (X : Finset (Fin 34)) : permMask σ (maskOf X) = maskOf (X.image σ') := by
  apply eq_of_bits
  intro q
  rw [permMask_bits, maskOf_bits]
  constructor
  · rintro ⟨p, hp, hb, rfl⟩
    exact ⟨σ' ⟨p, hp⟩, Finset.mem_image.mpr ⟨⟨p, hp⟩, (maskOf_mem X ⟨p, hp⟩).mp hb, rfl⟩, h ⟨p, hp⟩⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x.val, x.isLt, (maskOf_mem X x).mpr hx, (h x).symm⟩

end C41
