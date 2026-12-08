import PinnedCount

namespace PinnedCount

/- The active set can be any residual induced graph. A deletion has to preserve
   the existence of a solution in both directions. -/
def On (G : Graph V) (S : V → Prop) (c : V → Color) :=
  ∀ x y, S x → S y → G x y = true → c x ≠ c y

def With (S : V → Prop) (v : V) (x : V) := x = v ∨ S x

theorem add_iff [DecidableEq V] (G : Graph V) (S : V → Prop) (v : V)
    (outside : ¬ S v) (loopless : G v v = false) (symm : ∀ x y, G x y = G y x)
    (chooseColor : ∀ c, On G S c → ∃ a, ∀ w, S w → G v w = true → a ≠ c w) :
    (∃ c, On G (With S v) c) ↔ ∃ c, On G S c := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,fun x y hx hy => h x y (Or.inr hx) (Or.inr hy)⟩
  · rintro ⟨c,h⟩
    obtain ⟨a, free⟩ := chooseColor c h
    refine ⟨fun x => if x = v then a else c x, ?_⟩
    intro x y hx hy edge
    rcases hx with xv | hx <;> rcases hy with yv | hy
    · subst x; subst y; simp [loopless] at edge
    · subst x
      have ne : y ≠ v := fun eq => outside (eq ▸ hy)
      simpa [ne] using free y hy edge
    · subst y
      have ne : x ≠ v := fun eq => outside (eq ▸ hx)
      simpa [ne] using Ne.symm (free x hx ((symm v x).trans edge))
    · have nx : x ≠ v := fun eq => outside (eq ▸ hx)
      have ny : y ≠ v := fun eq => outside (eq ▸ hy)
      simpa [nx,ny] using h x y hx hy edge

theorem peel_iff [DecidableEq V] (G : Graph V) (S : V → Prop) (v a b : V)
    (outside : ¬ S v) (loopless : G v v = false) (symm : ∀ x y, G x y = G y x)
    (degree : ∀ w, S w → G v w = true → w = a ∨ w = b) :
    (∃ c, On G (With S v) c) ↔ ∃ c, On G S c := by
  apply add_iff G S v outside loopless symm
  intro c _
  refine ⟨third (c a) (c b), ?_⟩
  intro w hw edge
  rcases degree w hw edge with rfl | rfl
  · exact third_left _ _
  · exact third_right _ _

theorem fold_iff [DecidableEq V] (G : Graph V) (S : V → Prop) (v u : V)
    (outside : ¬ S v) (inside : S u) (loopless : G v v = false)
    (symm : ∀ x y, G x y = G y x)
    (dominates : ∀ w, S w → G v w = true → G u w = true) :
    (∃ c, On G (With S v) c) ↔ ∃ c, On G S c := by
  apply add_iff G S v outside loopless symm
  intro c h
  exact ⟨c u, fun w hw edge => h u w inside hw (dominates w hw edge)⟩

/- The packed implementation computes the same saturation classes as the
   per-vertex counts. The next-position tie break is identical. -/
def satRank (a b c : Bool) : Nat :=
  if a && b && c then 3 else if (a && b) || (a && c) || (b && c) then 2
  else if a || b || c then 1 else 0

theorem packed_rank (a b c : Bool) : satRank a b c = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem update_forbidden (G : Graph V) (vertices : List V) (v x : V) :
    (v :: vertices).any (fun y => G x y) = (G x v || vertices.any (fun y => G x y)) :=
  rfl

/-- Two vertices joined to both ends of an edge must have the same third color. -/
theorem shared_edge_forces_equal (G : Graph V) (c : V → Color) (h : Proper G c)
    (u v x y : V) (uv : G u v = true) (xu : G x u = true) (xv : G x v = true)
    (yu : G y u = true) (yv : G y v = true) : c x = c y := by
  have unique (a b d e : Color) (ab : a ≠ b) (da : d ≠ a) (db : d ≠ b)
      (ea : e ≠ a) (eb : e ≠ b) : d = e := by
    cases a <;> cases b <;> cases d <;> cases e <;> simp_all
  exact unique _ _ _ _ (h _ _ uv) (h _ _ xu) (h _ _ xv) (h _ _ yu) (h _ _ yv)

/-- A book of triangles: two spine vertices, any set of tips. -/
def book (I : Type) : Graph (Sum Bool I)
  | .inl a, .inl b => a != b
  | .inr _, .inr _ => false
  | _, _ => true

theorem book_pins_iff (I : Type) (p : I → Option Color) :
    Extends (book I) (Sum.elim (fun _ => none) p) ↔
      ∃ a, ∀ i b, p i = some b → b = a := by
  constructor
  · rintro ⟨c,h,hp⟩
    by_cases existsTip : Nonempty I
    · obtain ⟨i⟩ := existsTip
      refine ⟨c (.inr i), ?_⟩
      intro j b hj
      have eq := shared_edge_forces_equal (book I) c h (.inl false) (.inl true)
        (.inr j) (.inr i) rfl rfl rfl rfl rfl
      exact (hp (.inr j) b hj).symm.trans eq
    · exact ⟨Color.red,fun i => False.elim (existsTip ⟨i⟩)⟩
  · rintro ⟨a, hp⟩
    let spine : Color → Bool → Color
      | .red, false | .blue, true => .green
      | .red, true | .green, false => .blue
      | _, _ => .red
    refine ⟨Sum.elim (spine a) (fun _ => a), ?_, ?_⟩
    · intro x y e
      cases x with
      | inl x =>
        cases y with
        | inl y => cases a <;> cases x <;> cases y <;> simp_all [book,spine]
        | inr _ => cases a <;> cases x <;> simp [spine]
      | inr _ =>
        cases y with
        | inl y => cases a <;> cases y <;> simp [spine]
        | inr _ => simp [book] at e
    · intro x b hx
      cases x with
      | inl x => contradiction
      | inr i => exact (hp i b hx).symm

end PinnedCount
