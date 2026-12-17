import TableCheck41
/- TableJoin41: joining row ranges of the table check (Jasonodomjr2 / Claude). -/
namespace C41

theorem rows_range_of {s n e : Nat} (he : s + n = e) (h : rowsOK s n = true) :
    ∀ v, s ≤ v → v < e → rowOK v = true := by
  intro v h1 h2
  exact rowsOK_spec n s h v h1 (by omega)

theorem rows_range_append {a b c : Nat} (h1 : ∀ v, a ≤ v → v < b → rowOK v = true)
    (h2 : ∀ v, b ≤ v → v < c → rowOK v = true) : ∀ v, a ≤ v → v < c → rowOK v = true := by
  intro v ha hc
  by_cases hb : v < b
  · exact h1 v ha hb
  · exact h2 v (by omega) hc

end C41
