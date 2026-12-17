import Join41
/- JoinPure41: top-level lemma for the general pure test (Jasonodomjr2 / Claude). -/
namespace C41

theorem pure_of {rows : List Nat} {n : Nat} {sizes : List Nat} {b : Nat} (hb : baseOf rows FULL = b)
    (h : refute tab hbit 100000 b n b sizes = true) : pureTest rows n sizes = true := by
  unfold pureTest
  rw [force_eq, hb]
  exact h

end C41
