import EngineP41
import Chart41
/-
  JoinP41: monotonicity of the plan engine in its leaf function, and the join lemmas for classification
  lists (the list of a state is the concatenation of the lists of its two successor states).
  (Jasonodomjr2 / Claude.)
-/
namespace C41

theorem refuteP_mono {T : Tab} {pick : Nat → Nat} {leaf leaf' : List (List Nat) → Bool}
    (h : ∀ p, leaf p = true → leaf' p = true) :
    ∀ (fuel : Nat) (plan : Plan) (cand need base cm : Nat) (path : List (List Nat)),
      refuteP T pick leaf fuel plan cand need base cm path = true →
      refuteP T pick leaf' fuel plan cand need base cm path = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro plan cand need base cm path hr
    rw [refuteP] at hr
    exact absurd hr Bool.false_ne_true
  | succ fuel ih =>
    intro plan cand need base cm path hr
    cases need with
    | zero =>
      cases plan with
      | del =>
        simp only [refuteP] at hr ⊢
        exact h _ hr
      | alt p q =>
        simp only [refuteP, Bool.and_eq_true] at hr ⊢
        exact ⟨ih _ _ _ _ _ _ hr.1, ih _ _ _ _ _ _ hr.2⟩
      | cls n flag next =>
        simp only [refuteP, force_eq] at hr ⊢
        exact ih _ _ _ _ _ _ hr
    | succ need' =>
      cases cand with
      | zero => simp only [refuteP]
      | succ c =>
        simp only [refuteP, force_eq] at hr ⊢
        cases hcut : (Nat.blt 0 need' && Nat.beq (Nat.land (c + 1) c) 0) with
        | true => simp only [Bool.cond_true]
        | false =>
          rw [hcut] at hr
          simp only [Bool.cond_false, Bool.and_eq_true] at hr ⊢
          exact ⟨ih _ _ _ _ _ _ hr.1, ih _ _ _ _ _ _ hr.2⟩

theorem inList_left {L M : List (List (List Nat))} (p : List (List Nat)) (h : inList L p = true) :
    inList (L ++ M) p = true := by
  unfold inList at h ⊢
  rw [List.any_append, h, Bool.true_or]

theorem inList_right {L M : List (List (List Nat))} (p : List (List Nat)) (h : inList M p = true) :
    inList (L ++ M) p = true := by
  unfold inList at h ⊢
  rw [List.any_append, h, Bool.or_true]

theorem joinPL {T : Tab} {pick : Nat → Nat} {L1 L2 : List (List (List Nat))} {fuel : Nat} {plan : Plan}
    {c need base cm : Nat} {path : List (List Nat)} {w c1 b1 c2 cm1 : Nat}
    (hcut : (Nat.blt 0 need && Nat.beq (Nat.land (c+1) c) 0) = false)
    (hs : splitOfP T pick (c+1) base cm = (w, c1, b1, c2, cm1))
    (h1 : refuteP T pick (inList L1) fuel plan c1 need b1 cm1 (push w path) = true)
    (h2 : refuteP T pick (inList L2) fuel plan c2 (need+1) base cm path = true) :
    refuteP T pick (inList (L1 ++ L2)) (fuel+1) plan (c+1) (need+1) base cm path = true :=
  joinP hcut hs (refuteP_mono inList_left _ _ _ _ _ _ _ h1) (refuteP_mono inList_right _ _ _ _ _ _ _ h2)

theorem altPL {T : Tab} {pick : Nat → Nat} {L1 L2 : List (List (List Nat))} {fuel : Nat} {p q : Plan}
    {cand base cm : Nat} {path : List (List Nat)}
    (h1 : refuteP T pick (inList L1) fuel p cand 0 base cm path = true)
    (h2 : refuteP T pick (inList L2) fuel q cand 0 base cm path = true) :
    refuteP T pick (inList (L1 ++ L2)) (fuel+1) (.alt p q) cand 0 base cm path = true :=
  altP (refuteP_mono inList_left _ _ _ _ _ _ _ h1) (refuteP_mono inList_right _ _ _ _ _ _ _ h2)

/-- Start of the classification for one third class: all rows meeting its rows exactly once. -/
def classify (L : List (List (List Nat))) (plan : Plan) (rows : List Nat) : Bool :=
  force (baseOf rows FULL) fun b => refuteP tab hbit (inList L) 100000 plan 0 0 b 0 [rows]

theorem classify_of {L : List (List (List Nat))} {plan : Plan} {rows : List Nat} {b : Nat}
    (hb : baseOf rows FULL = b)
    (h : refuteP tab hbit (inList L) 100000 plan 0 0 b 0 [rows] = true) : classify L plan rows = true := by
  unfold classify
  rw [force_eq, hb]
  exact h

end C41
