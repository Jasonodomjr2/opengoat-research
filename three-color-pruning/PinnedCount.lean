import OrderedColorCount
import Std.Tactic

/- jascal's ordered marked count from OpenGoat discussion 214682.
   A color pin is implemented by joining a vertex to the other two vertices
   of a fixed, named three-color palette. -/
namespace PinnedCount

inductive Color where | red | green | blue
  deriving DecidableEq, Repr
open Color

abbrev Graph (V : Type) := V → V → Bool
def Proper (G : Graph V) (c : V → Color) := ∀ x y, G x y = true → c x ≠ c y
def Colorable (G : Graph V) := ∃ c, Proper G c
def Covered (G : Graph V) := ∀ x y, G x y = true →
  ∃ z, G x z = true ∧ G y z = true

def countOn [DecidableEq V] (vs : List V) (G : Graph V) (less : V → V → Bool) : Nat :=
  let P u v := G u v && vs.all fun z => !(G u z && G v z)
  let EV u := vs.any fun v => P u v && vs.all fun w => !P u w || w == v
  let big p := vs.any fun q => P p q && less q p
  let Pi w := vs.any fun p => G w p && EV p && big p &&
    vs.all fun q => !(G w q && EV q && big q) || q == p
  let mark u := !EV u && vs.any fun v => P u v && !EV v && (Pi u == Pi v)
  (vs.filter mark).length

theorem upstream_count (n m : Nat) :
    countOn (List.range n) (OrderedColorCount.adj m) (fun a b => decide (a < b)) =
      OrderedColorCount.markedCount n m := rfl

theorem zero_on_covered [DecidableEq V] (vs : List V) (allV : ∀ v, v ∈ vs)
    (G : Graph V) (cover : Covered G) (order : V → V → Bool) :
    countOn vs G order = 0 := by
  have noP (x y : V) : (G x y && vs.all (fun z => !(G x z && G y z))) = false := by
    cases h : G x y with
    | false => simp
    | true =>
      obtain ⟨z, hx, hy⟩ := cover x y h
      simp only [Bool.true_and]
      apply Bool.eq_false_iff.mpr
      intro ha
      have htest := List.all_eq_true.mp ha z (allV z)
      simp [hx, hy] at htest
  simp only [countOn, noP, Bool.false_and]
  simp

def pinned (G : Graph V) (pins : V → Option Color) : Graph (Sum V Color)
  | .inl x, .inl y => G x y
  | .inl x, .inr b | .inr b, .inl x =>
      match pins x with | none => false | some a => decide (a ≠ b)
  | .inr a, .inr b => decide (a ≠ b)

def third : Color → Color → Color
  | red, green | green, red => blue
  | red, _ | _, red => green
  | _, _ => red

theorem third_left (a b : Color) : third a b ≠ a := by cases a <;> cases b <;> decide
theorem third_right (a b : Color) : third a b ≠ b := by cases a <;> cases b <;> decide

theorem pinning_covered (G : Graph V) (cover : Covered G) (p : V → Option Color) :
    Covered (pinned G p) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      obtain ⟨z,hx,hy⟩ := cover x y h
      exact ⟨.inl z,hx,hy⟩
    | inr b =>
      cases ha : p x with
      | none => simp [pinned, ha] at h
      | some a => exact ⟨.inr (third a b), by simp [pinned, ha, Ne.symm (third_left a b)],
                         by simp [pinned, Ne.symm (third_right a b)]⟩
  | inr a =>
    cases y with
    | inl y =>
      cases hb : p y with
      | none => simp [pinned, hb] at h
      | some b => exact ⟨.inr (third a b), by simp [pinned, Ne.symm (third_left a b)],
                         by simp [pinned, hb, Ne.symm (third_right a b)]⟩
    | inr b => exact ⟨.inr (third a b), by simp [pinned, Ne.symm (third_left a b)],
                         by simp [pinned, Ne.symm (third_right a b)]⟩

def Extends (G : Graph V) (p : V → Option Color) :=
  ∃ c, Proper G c ∧ ∀ x a, p x = some a → c x = a

theorem pinned_iff (G : Graph V) (p : V → Option Color) :
    (∃ c, Proper (pinned G p) c ∧ ∀ b, c (.inr b) = b) ↔ Extends G p := by
  constructor
  · rintro ⟨c,h,hpal⟩
    refine ⟨fun v => c (.inl v), fun u v hu => h (.inl u) (.inl v) hu, ?_⟩
    intro x a ha
    change c (.inl x) = a
    by_cases hn : c (.inl x) = a
    · exact hn
    apply False.elim
    have edge : pinned G p (.inl x) (.inr (c (.inl x))) = true := by
      simp [pinned, ha, Ne.symm hn]
    exact h _ _ edge (hpal _).symm
  · rintro ⟨c,h,hpins⟩
    refine ⟨Sum.elim c id, ?_, fun _ => rfl⟩
    intro x y e
    cases x with
    | inl x =>
      cases y with
      | inl y => exact h x y e
      | inr b =>
        cases ha : p x with
        | none => simp [pinned, ha] at e
        | some a => simpa [pinned, ha, hpins x a ha] using e
    | inr a =>
      cases y with
      | inr b => simpa [pinned] using e
      | inl y =>
        cases hb : p y with
        | none => simp [pinned, hb] at e
        | some b =>
          have ne : b ≠ a := by simpa [pinned, hb] using e
          simpa [hpins y b hb] using ne.symm

/-- Any proper palette can be renamed to the named palette. -/
theorem ordinary_pinned_iff (G : Graph V) (p : V → Option Color) :
    Colorable (pinned G p) ↔ Extends G p := by
  rw [← pinned_iff]
  constructor
  · rintro ⟨c, hc⟩
    let f (a : Color) := c (.inr a)
    have inj : ∀ a b, f a = f b → a = b := by
      intro a b eq
      by_cases same : a = b
      · exact same
      · exact False.elim (hc (.inr a) (.inr b) (by simp [pinned, same]) eq)
    let inv (x : Color) := if x = f red then red else if x = f green then green else blue
    have left (a : Color) : inv (f a) = a := by
      have nr : f green ≠ f red := fun h => Color.noConfusion (inj green red h)
      have nb : f blue ≠ f red := fun h => Color.noConfusion (inj blue red h)
      have ng : f blue ≠ f green := fun h => Color.noConfusion (inj blue green h)
      cases a <;> simp [inv, nr, nb, ng]
    have right (a : Color) : f (inv a) = a := by
      have drg : f red ≠ f green := fun h => Color.noConfusion (inj red green h)
      have drb : f red ≠ f blue := fun h => Color.noConfusion (inj red blue h)
      have dgb : f green ≠ f blue := fun h => Color.noConfusion (inj green blue h)
      have allColors (r g b x : Color) :
          r ≠ g → r ≠ b → g ≠ b → x = r ∨ x = g ∨ x = b := by
        cases r <;> cases g <;> cases b <;> cases x <;> decide
      rcases allColors _ _ _ a drg drb dgb with eq | eq | eq <;> rw [eq, left]
    refine ⟨fun v => inv (c v), ?_, left⟩
    intro x y e eq
    exact hc x y e ((right _).symm.trans ((congrArg f eq).trans (right _)))
  · rintro ⟨c,h,_⟩
    exact ⟨c,h⟩

theorem every_pinned_count_zero [DecidableEq V] (G : Graph V) (h : Covered G)
    (p : V → Option Color) (vs : List (Sum V Color)) (allV : ∀ v, v ∈ vs)
    (order : Sum V Color → Sum V Color → Bool) :
    countOn vs (pinned G p) order = 0 :=
  zero_on_covered vs allV _ (pinning_covered G h p) order

/- Add a new vertex at the third corner of every edge. The carrier below
   also allows inactive pair vertices; these are isolated and may be omitted. -/
def triangles [DecidableEq V] (G : Graph V) : Graph (Sum V (V × V))
  | .inl x, .inl y => G x y
  | .inl x, .inr (a,b) | .inr (a,b), .inl x =>
      G a b && (x == a || x == b)
  | .inr _, .inr _ => false

theorem triangles_covered [DecidableEq V] (G : Graph V)
    (symm : ∀ x y, G x y = G y x) : Covered (triangles G) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact ⟨.inr (x,y), by simp [triangles, show G x y = true from h],
                              by simp [triangles, show G x y = true from h]⟩
    | inr e =>
      rcases e with ⟨a,b⟩
      have hh : G a b = true ∧ (x = a ∨ x = b) := by simpa [triangles] using h
      rcases hh with ⟨ab, rfl | rfl⟩
      · exact ⟨.inl b, ab, by simp [triangles, ab]⟩
      · exact ⟨.inl a, (symm _ a).trans ab, by simp [triangles, ab]⟩
  | inr e =>
    rcases e with ⟨a,b⟩
    cases y with
    | inl y =>
      have hh : G a b = true ∧ (y = a ∨ y = b) := by simpa [triangles] using h
      rcases hh with ⟨ab, rfl | rfl⟩
      · exact ⟨.inl b, by simp [triangles, ab], ab⟩
      · exact ⟨.inl a, by simp [triangles, ab], (symm _ a).trans ab⟩
    | inr e => simp [triangles] at h

theorem triangles_iff [DecidableEq V] (G : Graph V) :
    Colorable (triangles G) ↔ Colorable G := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨fun x => c (.inl x), fun x y e => h (.inl x) (.inl y) e⟩
  · rintro ⟨c,h⟩
    refine ⟨Sum.elim c (fun (a,b) => third (c a) (c b)), ?_⟩
    intro x y edge
    cases x with
    | inl x =>
      cases y with
      | inl y => exact h x y edge
      | inr e =>
        rcases e with ⟨a,b⟩
        have hh : G a b = true ∧ (x = a ∨ x = b) := by simpa [triangles] using edge
        rcases hh.2 with rfl | rfl
        · exact Ne.symm (third_left _ _)
        · exact Ne.symm (third_right _ _)
    | inr e =>
      rcases e with ⟨a,b⟩
      cases y with
      | inr _ => simp [triangles] at edge
      | inl y =>
        have hh : G a b = true ∧ (y = a ∨ y = b) := by simpa [triangles] using edge
        rcases hh.2 with rfl | rfl
        · exact third_left _ _
        · exact third_right _ _

/- A diamond has all possible edges except the edge between its two tips, 0 and 1. -/
def diamond (x y : Fin 4) : Bool := x != y && !(x.val < 2 && y.val < 2)
def tips (b : Color) (x : Fin 4) : Option Color :=
  if x = 0 then some red else if x = 1 then some b else none

theorem diamond_covered : Covered diamond := by
  unfold Covered
  decide

theorem tips_proper (b : Color) : ∀ x y a d, tips b x = some a → tips b y = some d →
    diamond x y = true → a ≠ d := by
  intro x y a d hx hy e
  have tx : x = 0 ∨ x = 1 := by
    by_cases h : x = 0
    · exact Or.inl h
    · by_cases k : x = 1
      · exact Or.inr k
      · simp [tips,h,k] at hx
  have ty : y = 0 ∨ y = 1 := by
    by_cases h : y = 0
    · exact Or.inl h
    · by_cases k : y = 1
      · exact Or.inr k
      · simp [tips,h,k] at hy
  rcases tx with rfl | rfl <;> rcases ty with rfl | rfl <;> contradiction

theorem tips_extend_iff (b : Color) : Extends diamond (tips b) ↔ b = red := by
  constructor
  · rintro ⟨c,hp,hx⟩
    have r0 := hx 0 red rfl
    have rb := hx 1 b rfl
    have h02 := hp 0 2 (by decide)
    have h03 := hp 0 3 (by decide)
    have h12 := hp 1 2 (by decide)
    have h13 := hp 1 3 (by decide)
    have h23 := hp 2 3 (by decide)
    rw [r0] at h02 h03
    rw [rb] at h12 h13
    cases b <;> cases he : c 2 <;> cases hf : c 3 <;> simp_all
  · rintro rfl
    let c (v : Fin 4) := if v.val < 2 then red else if v = 2 then green else blue
    refine ⟨c, ?_, ?_⟩
    · unfold Proper
      decide
    · intro x a h
      by_cases h0 : x = 0
      · subst x; simpa [tips,c] using h
      · by_cases h1 : x = 1
        · subst x; simpa [tips,c] using h
        · simp [tips,h0,h1] at h

/- Exhaust the 4 possible pin states and three colors without trusting a native evaluator. -/
def colorList := [red, green, blue]
def pinList : List (Option Color) := [none, some red, some green, some blue]
def words (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => alphabet.flatMap fun a => (words alphabet k).map (a :: ·)

def agrees (p : List (Option Color)) (c : List Color) :=
  (p.zip c).all fun (a,b) => a.isNone || a == some b

def localOK (n m : Nat) (p : List (Option Color)) :=
  (List.range n).all fun x => (List.range n).all fun y =>
    !(OrderedColorCount.adj m x y && (p[x]?.join).isSome && p[x]?.join == p[y]?.join)

def properWord (n m : Nat) (c : List Color) :=
  (List.range n).all fun x => (List.range n).all fun y =>
    !(OrderedColorCount.adj m x y && c[x]? == c[y]?)

theorem all_smaller_prefixes_extend :
    ((List.range 4).all fun n => (List.range (2^(n*(n-1)/2))).all fun m =>
      (words pinList n).all fun p => !localOK n m p ||
        (words colorList n).any fun c => agrees p c && properWord n m c) = true := by decide

end PinnedCount
