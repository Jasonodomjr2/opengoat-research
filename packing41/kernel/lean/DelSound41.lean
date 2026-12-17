import EngineDSound41
/-
  DelSound41: soundness of the deleted-block check `delCheck` of a path.  (Jasonodomjr2 / Claude.)
-/
namespace C41

/-- The class of rows built from a list of catalogue rows. -/
def clsOf (c : List Nat) : List Row3 := (c.map fun r => row3 (ptsOf r)).reverse

/-- The classes of a path, third class first. -/
def classesOf (path : List (List Nat)) : List (List Row3) := (path.map clsOf).reverse

theorem classK_eq {β : Type} : ∀ (rs : List Nat) (acc : List Row3) (k : List Row3 → β),
    classK rs acc k = k (clsOf rs ++ acc)
  | [], acc, k => by simp [classK, clsOf]
  | r :: rs, acc, k => by
    simp only [classK, rowK_eq]
    rw [classK_eq rs]
    simp [clsOf]

theorem classesK_eq {β : Type} : ∀ (cs : List (List Nat)) (acc : List (List Row3))
    (k : List (List Row3) → β), classesK cs acc k = k ((cs.map clsOf).reverse ++ acc)
  | [], acc, k => by simp [classesK]
  | c :: cs, acc, k => by
    simp only [classesK, classK_eq]
    rw [classesK_eq cs]
    simp

theorem delCheck_eq (path : List (List Nat)) :
    delCheck path = ROLES.all fun caps => roleCheck (pad5 (classesOf path)) caps := by
  unfold delCheck classesOf
  rw [classesK_eq]
  simp

theorem mem_pad5 {l : List (List Row3)} {c : List Row3} (h : c ∈ pad5 l) : c = [] ∨ c ∈ l := by
  unfold pad5 at h
  split at h <;> simp_all <;> tauto

theorem classesOf_ok (path : List (List Nat)) : ∀ c ∈ pad5 (classesOf path), ∀ r ∈ c, RowOK r := by
  intro c hc r hr
  rcases mem_pad5 hc with rfl | hc
  · simp at hr
  · unfold classesOf at hc
    obtain ⟨c0, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
    unfold clsOf at hr
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hr)
    exact row3_ok _

/-- **Soundness of the deleted-block check.** -/
theorem delCheck_sound {path : List (List Nat)} (h : delCheck path = true) :
    ∀ caps ∈ ROLES, ∀ slots, slotsOf caps (pad5 (classesOf path)) 0 = some slots →
      ¬ Placeable (pad5 (classesOf path)) slots (pad5 (classesOf path)) 5 := by
  intro caps hcaps slots hslots
  rw [delCheck_eq] at h
  have h1 := List.all_eq_true.mp h caps hcaps
  unfold roleCheck at h1
  rw [hslots] at h1
  exact place_sound _ (classesOf_ok path) slots _ 5 (classesOf_ok path) h1

end C41
