import EngineD41
/-
  JoinD41: the statement "every listed core passes the deleted-block check" and its assembly lemmas.
  (Jasonodomjr2 / Claude.)
-/
namespace C41

/-- Every path of the list passes the deleted-block check. -/
def DelAll (L : List (List (List Nat))) : Prop := ∀ q ∈ L, delCheck q = true

theorem delAll_of_all {L : List (List (List Nat))} (h : L.all delCheck = true) : DelAll L := by
  intro q hq
  exact List.all_eq_true.mp h q hq

theorem delAll_nil : DelAll [] := by
  intro q hq; cases hq

theorem delAll_cons {q : List (List Nat)} {L : List (List (List Nat))} (h : delCheck q = true)
    (hl : DelAll L) : DelAll (q :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hl x hx

theorem delAll_append {L M : List (List (List Nat))} (h1 : DelAll L) (h2 : DelAll M) : DelAll (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

theorem delCores_nil : ∀ x ∈ ([] : List (List Nat × List (List (List Nat)))), DelAll x.2 := by
  intro x hx; cases hx

theorem delCores_cons {r : List Nat} {L : List (List (List Nat))} {l : List (List Nat × List (List (List Nat)))}
    (h : DelAll L) (hl : ∀ x ∈ l, DelAll x.2) : ∀ x ∈ (r, L) :: l, DelAll x.2 := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hl x hx

end C41
