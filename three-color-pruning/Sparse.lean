import Reductions
import Instances

namespace PinnedCount

/-- Expand a locally proper coloring from S over any listed vertices,
    keeping every color originally prescribed on S. -/
theorem fill_degree_two [DecidableEq V] (G : Graph V)
    (symm : ∀ x y, G x y = G y x) (loopless : ∀ x, G x x = false)
    (deg : ∀ v, ∃ a b, ∀ w, G v w = true → w = a ∨ w = b)
    (vs : List V) (S : V → Prop) (c : V → Color) (hc : On G S c) :
    ∃ d, On G (fun x => S x ∨ x ∈ vs) d ∧ ∀ x, S x → d x = c x := by
  classical
  induction vs with
  | nil => exact ⟨c, by simpa using hc, fun _ _ => rfl⟩
  | cons v rest ih =>
    obtain ⟨d,hd,hkeep⟩ := ih
    let T (x : V) := S x ∨ x ∈ rest
    by_cases present : T v
    · refine ⟨d, ?_, hkeep⟩
      intro x y sx sy edge
      have sub (z : V) (hz : S z ∨ z ∈ v :: rest) : T z := by
        rcases hz with hs | hm
        · exact Or.inl hs
        · rcases List.mem_cons.mp hm with ev | hr
          · exact ev ▸ present
          · exact Or.inr hr
      exact hd x y (sub x sx) (sub y sy) edge
    · obtain ⟨a,b,cover⟩ := deg v
      let k := third (d a) (d b)
      let d' (x : V) := if x = v then k else d x
      have differs (w : V) (edge : G v w = true) : k ≠ d w := by
        rcases cover w edge with rfl | rfl
        · exact third_left _ _
        · exact third_right _ _
      have old (w : V) (hw : S w ∨ w ∈ v :: rest) (ne : w ≠ v) : T w := by
        simpa [T, List.mem_cons,ne] using hw
      refine ⟨d', ?_, ?_⟩
      · intro x y hx hy edge
        by_cases xv : x = v <;> by_cases yv : y = v
        · subst x; subst y; simp [loopless] at edge
        · subst x; simpa [d',yv] using differs y edge
        · subst y; simpa [d',xv] using Ne.symm (differs x ((symm v x).trans edge))
        · simpa [d',xv,yv] using hd x y (old x hx xv) (old y hy yv) edge
      · intro x hx
        have ne : x ≠ v := fun e => present (Or.inl (e ▸ hx))
        simpa [d',ne] using hkeep x hx

/-- If all edges are among two listed unordered pairs, each vertex has at
    most two neighbors. Repetitions and unused pairs are allowed. -/
theorem degree_of_two_edges [DecidableEq V] (G : Graph V) (a b c d : V)
    (edges : ∀ v w, G v w = true →
      (v = a ∧ w = b) ∨ (v = b ∧ w = a) ∨ (v = c ∧ w = d) ∨ (v = d ∧ w = c)) :
    ∀ v, ∃ i j, ∀ w, G v w = true → w = i ∨ w = j := by
  intro v
  refine ⟨if v = a then b else a, if v = c then d else c, ?_⟩
  intro w e
  rcases edges v w e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp
  · by_cases h : v = w <;> simp_all
  · simp
  · by_cases h : v = w <;> simp_all

theorem two_edges_all_local_pins_extend [DecidableEq V] (G : Graph V)
    (vs : List V) (allV : ∀ x, x ∈ vs) (symm : ∀ x y, G x y = G y x)
    (loopless : ∀ x, G x x = false) (a b c d : V)
    (edges : ∀ v w, G v w = true →
      (v = a ∧ w = b) ∨ (v = b ∧ w = a) ∨ (v = c ∧ w = d) ∨ (v = d ∧ w = c))
    (p : V → Option Color)
    (localPins : ∀ x y i j, p x = some i → p y = some j → G x y = true → i ≠ j) :
    Extends G p := by
  let S (v : V) := (p v).isSome = true
  let old (v : V) := (p v).getD .red
  have init : On G S old := by
    intro x y hx hy edge
    cases ex : p x with
    | none => simp [S,ex] at hx
    | some i =>
      cases ey : p y with
      | none => simp [S,ey] at hy
      | some j => simpa [old,ex,ey] using localPins x y i j ex ey edge
  obtain ⟨col,proper,preserves⟩ := fill_degree_two G symm loopless
    (degree_of_two_edges G a b c d edges) vs S old init
  refine ⟨col, fun x y => proper x y (Or.inr (allV x)) (Or.inr (allV y)), ?_⟩
  intro x i ex
  simpa [old,ex] using preserves x (by simp [S,ex])

/-- Four-vertex claw. After red and green leaves, two colors for the last
    leaf allow an extension. Blue strands the center. All three actual
    seven-vertex pinned graphs receive count zero. -/
def claw (v w : Fin 4) := v != w && (v == 3 || w == 3)
def leafPins (b : Color) (x : Fin 4) : Option Color :=
  if x = 0 then some .red else if x = 1 then some .green else if x = 2 then some b else none

def clawMask : Color → Nat
  | .red => 1823928
  | .green => 1820088
  | .blue => 1693112

theorem concrete_claw_mask (b : Color) (u v : Sum (Fin 4) Color) :
    pinned claw (leafPins b) u v = OrderedColorCount.adj (clawMask b) (encode7 u) (encode7 v) := by
  cases b <;> cases u with
  | inl u =>
    cases v with
    | inl v => revert u v; decide
    | inr v => cases v <;> revert u <;> decide
  | inr u =>
    cases u <;> cases v with
    | inl v => revert v; decide
    | inr v => cases v <;> decide

theorem claw_prefix :
    ((colorList.map (fun b =>
       let p := [some Color.red,some Color.green,some b,none]
       (localOK 4 56 p, (words colorList 4).any (fun c => agrees p c && properWord 4 56 c),
        OrderedColorCount.markedCount 7 (clawMask b)))) =
        [(true,true,0),(true,true,0),(true,false,0)]) := by decide

end PinnedCount
