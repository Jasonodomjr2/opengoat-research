import TableSpec41
import TabAll
/-
  TableFinal41: obligation O1 of VERIFICATION_PLAN.md.  (Jasonodomjr2 / Claude.)

  For catalogue indices `u, v < 1944` the stored table says exactly what the stored point masks say:
    bit `u` of the first mask of row `v`   <->  rows `u` and `v` have no common point,
    bit `u` of the second mask of row `v`  <->  rows `u` and `v` have exactly one common point
  (`Single x`: `x ≠ 0 ∧ x &&& (x - 1) = 0`).  The kernel recomputed all 1944 table rows (`tables_ok`).
-/
namespace C41

theorem PTS_length : PTS.length = 1944 := by decide +kernel

theorem ptsOf_eq (u : Nat) (hu : u < 1944) : PTS[u]? = some (ptsOf u) := by
  have hlen : u < PTS.length := by rw [PTS_length]; exact hu
  have hget : PTS[u]? = some PTS[u] := List.getElem?_eq_getElem hlen
  have := ptsListOK_spec PTS 0 pts_list_ok u _ hget
  rw [Nat.zero_add] at this
  rw [hget, this]

theorem table_spec (u v : Nat) (hu : u < 1944) (hv : v < 1944) :
    (bits (rowOf v).1 u ↔ ptsOf u &&& ptsOf v = 0) ∧
    (bits (rowOf v).2 u ↔ Single (ptsOf u &&& ptsOf v)) := by
  obtain ⟨s0, s1⟩ := rowOK_spec (tables_ok v hv) u
  have hget := ptsOf_eq u hu
  rw [s0, s1]
  constructor
  · constructor
    · rintro ⟨k, p, hk, hi, h⟩
      rw [Nat.zero_add] at hi
      subst hi
      rw [hget] at hk
      cases hk
      exact h
    · intro h
      exact ⟨u, _, hget, (Nat.zero_add u).symm, h⟩
  · constructor
    · rintro ⟨k, p, hk, hi, h⟩
      rw [Nat.zero_add] at hi
      subst hi
      rw [hget] at hk
      cases hk
      exact h
    · intro h
      exact ⟨u, _, hget, (Nat.zero_add u).symm, h⟩

/-- No table bit outside the catalogue. -/
theorem table_bound (i v : Nat) (hv : v < 1944) (h : bits (rowOf v).1 i ∨ bits (rowOf v).2 i) :
    i < 1944 := by
  obtain ⟨s0, s1⟩ := rowOK_spec (tables_ok v hv) i
  have key : ∀ k p, PTS[k]? = some p → i = 0 + k → i < 1944 := by
    intro k p hk hi
    have hl : k < PTS.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hk
      cases hk
    rw [PTS_length] at hl
    omega
  rcases h with h | h
  · obtain ⟨k, p, hk, hi, _⟩ := s0.mp h
    exact key k p hk hi
  · obtain ⟨k, p, hk, hi, _⟩ := s1.mp h
    exact key k p hk hi

#print axioms table_spec
#print axioms table_bound

end C41
