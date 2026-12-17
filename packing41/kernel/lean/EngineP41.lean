import Engine41
/-
  EngineP41: the refutation engine with plan trees, for the classification of pure cores.
  (Research direction: Jasonodomjr2.  Written by Claude, an AI system.)

  A *plan* says which classes are still to be chosen after the current one: `cls n flag next` is a
  class of `n` pairwise disjoint rows (if `flag`, all its rows lie below the largest row of the
  previous class — the ordering rule for classes of equal size), `alt p q` explores both plans, and
  `del` ends the core: there the function `leaf` is called with the *path* (the classes chosen, most
  recent first, each a list of rows, most recent first).

  `refuteP T pick leaf fuel plan cand need base cm path = true` is meant to say: every completion of
  the state ends in a path on which `leaf` returns `true`.  `cm` is one more than the largest row of
  the current class (0 if it has no row yet).  With `need ≥ 2` and at most one candidate left the
  state is dead (one-bit cut).  No fuel returns `false`.
-/
namespace C41

inductive Plan where
  | del : Plan
  | cls (n : Nat) (flag : Bool) (next : Plan) : Plan
  | alt (p q : Plan) : Plan

/-- Add a row to the current (first) class of the path. -/
def push (w : Nat) : List (List Nat) → List (List Nat)
  | [] => [[w]]
  | c :: rest => (w :: c) :: rest

/-- Candidates of a new class: all of `base`, or only the rows below the largest row of the previous class. -/
def startCand (flag : Bool) (base cm : Nat) : Nat :=
  bif flag then Nat.land base (Nat.sub (Nat.pow 2 (Nat.sub cm 1)) 1) else base

def refuteP (T : Tab) (pick : Nat → Nat) (leaf : List (List Nat) → Bool) :
    Nat → Plan → Nat → Nat → Nat → Nat → List (List Nat) → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, plan, cand, need, base, cm, path =>
    match need with
    | 0 =>
      match plan with
      | .del => leaf path
      | .alt p q =>
        refuteP T pick leaf fuel p cand 0 base cm path && refuteP T pick leaf fuel q cand 0 base cm path
      | .cls n flag next =>
        force (startCand flag base cm) fun c => refuteP T pick leaf fuel next c n base 0 ([] :: path)
    | need'+1 =>
      match cand with
      | 0 => true
      | c+1 =>
        bif Nat.blt 0 need' && Nat.beq (Nat.land (c+1) c) 0 then true
        else
          force (pick (c+1)) fun w =>
          force (Nat.xor (c+1) (Nat.land (c+1) (Nat.pow 2 w))) fun clr =>
          match T.row w with
          | (a0, a1) =>
            force (Nat.land clr a0) fun cand' =>
            force (Nat.land base a1) fun base' =>
            force (bif Nat.ble cm w then Nat.succ w else cm) fun cm' =>
              refuteP T pick leaf fuel plan cand' need' base' cm' (push w path)
                && refuteP T pick leaf fuel plan clr (need'+1) base cm path

/-- Equality test for paths. -/
def eqRow : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && eqRow l m
  | _, _ => false

def eqPath : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | a :: l, b :: m => eqRow a b && eqPath l m
  | _, _ => false

/-- The leaf used for classification: the path is one of the listed cores. -/
def inList (L : List (List (List Nat))) (p : List (List Nat)) : Bool := L.any fun q => eqPath q p

/-- One branching step as a function: `(row, candidates after taking it, base after taking it,
    candidates after discarding it, new class maximum)`. -/
def splitOfP (T : Tab) (pick : Nat → Nat) (cand base cm : Nat) : Nat × Nat × Nat × Nat × Nat :=
  force (pick cand) fun w =>
  force (Nat.xor cand (Nat.land cand (Nat.pow 2 w))) fun clr =>
  match T.row w with
  | (a0, a1) => (w, Nat.land clr a0, Nat.land base a1, clr, bif Nat.ble cm w then Nat.succ w else cm)

theorem joinP {T : Tab} {pick : Nat → Nat} {leaf : List (List Nat) → Bool} {fuel : Nat} {plan : Plan}
    {c need base cm : Nat} {path : List (List Nat)} {w c1 b1 c2 cm1 : Nat}
    (hcut : (Nat.blt 0 need && Nat.beq (Nat.land (c+1) c) 0) = false)
    (hs : splitOfP T pick (c+1) base cm = (w, c1, b1, c2, cm1))
    (h1 : refuteP T pick leaf fuel plan c1 need b1 cm1 (push w path) = true)
    (h2 : refuteP T pick leaf fuel plan c2 (need+1) base cm path = true) :
    refuteP T pick leaf (fuel+1) plan (c+1) (need+1) base cm path = true := by
  simp only [splitOfP, force_eq, Prod.mk.injEq] at hs
  obtain ⟨e0, e1, e2, e3, e4⟩ := hs
  subst e0 e1 e2 e3 e4
  simp only [refuteP, force_eq, hcut, Bool.cond_false, h1, h2, Bool.and_self]

theorem altP {T : Tab} {pick : Nat → Nat} {leaf : List (List Nat) → Bool} {fuel : Nat} {p q : Plan}
    {cand base cm : Nat} {path : List (List Nat)}
    (h1 : refuteP T pick leaf fuel p cand 0 base cm path = true)
    (h2 : refuteP T pick leaf fuel q cand 0 base cm path = true) :
    refuteP T pick leaf (fuel+1) (.alt p q) cand 0 base cm path = true := by
  simp only [refuteP, h1, h2, Bool.and_self]

theorem clsP {T : Tab} {pick : Nat → Nat} {leaf : List (List Nat) → Bool} {fuel n : Nat} {flag : Bool}
    {next : Plan} {cand base cm c : Nat} {path : List (List Nat)}
    (hc : startCand flag base cm = c)
    (h : refuteP T pick leaf fuel next c n base 0 ([] :: path) = true) :
    refuteP T pick leaf (fuel+1) (.cls n flag next) cand 0 base cm path = true := by
  subst hc
  simp only [refuteP, force_eq, h]

end C41
