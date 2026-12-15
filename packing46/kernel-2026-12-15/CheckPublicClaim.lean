import Maximum46
open Finset
namespace StatementAudit
def admissible (S : Finset (Finset (Fin 46))) : Prop :=
  (∀ b ∈ S, b.card = 7) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card ≤ 1
theorem exact_answer :
    (∃ S, admissible S ∧ S.card = 45) ∧ (∀ S, admissible S → S.card ≤ 45) := by
  have h := Packing46.Review.maximum_packing
  constructor
  · obtain ⟨S, he, hs⟩ := h.1
    exact ⟨S, hs, he⟩
  · intro S hs
    exact h.2 (show S.card ∈ {m : ℕ | ∃ T : Finset (Finset (Fin 46)), T.card = m ∧ admissible T} from ⟨S, rfl, hs⟩)
theorem no_46 : ¬ ∃ S, admissible S ∧ S.card = 46 := by
  rintro ⟨S, h, e⟩
  have := exact_answer.2 S h
  omega
end StatementAudit
#check StatementAudit.exact_answer
#check StatementAudit.no_46
#print axioms StatementAudit.exact_answer
#print axioms StatementAudit.no_46
