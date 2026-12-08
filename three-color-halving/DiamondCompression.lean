import Halving

/-! Contract the equal-colored tips of a diamond, then test the exhaustive
three-case list rule on a triangle-free family fixed by this preprocessing. -/

namespace DiamondCompression
open ThreeColorHalving

def Valid {V : Type*} (E : V → V → Prop) (f : V → Color) : Prop :=
  ∀ x y, E x y → f x ≠ f y

private theorem only_third : ∀ a b x y : Color,
    a ≠ b → a ≠ x → b ≠ x → a ≠ y → b ≠ y → x = y := by decide

def rep {V : Type*} [DecidableEq V] (u v : V) (uv : u ≠ v) (x : V) :
    {z : V // z ≠ v} :=
  if hx : x = v then ⟨u, uv⟩ else ⟨x, hx⟩

def Merged {V : Type*} [DecidableEq V] (E : V → V → Prop) (u v : V) (uv : u ≠ v)
    (s t : {z : V // z ≠ v}) : Prop :=
  ∃ x y, E x y ∧ rep u v uv x = s ∧ rep u v uv y = t

/-- All incident edges, including edges going outside the diamond, survive
in the quotient. In a simple graph with nonadjacent tips no loop is created. -/
theorem merge_iff {V : Type*} [DecidableEq V] (E : V → V → Prop) (a b u v : V)
    (uv : u ≠ v) (ab : E a b) (au : E a u) (bu : E b u)
    (av : E a v) (bv : E b v) :
    (∃ f, Valid E f) ↔ ∃ g, Valid (Merged E u v uv) g := by
  constructor
  · rintro ⟨f, hf⟩
    have same := only_third _ _ _ _ (hf _ _ ab) (hf _ _ au) (hf _ _ bu)
      (hf _ _ av) (hf _ _ bv)
    have lift (x) : f (rep u v uv x).val = f x := by
      by_cases h : x = v
      · subst x; simpa [rep] using same
      · simp [rep,h]
    refine ⟨fun s => f s.val, ?_⟩
    rintro _ _ ⟨x, y, he, rfl, rfl⟩
    simpa only [lift] using hf x y he
  · rintro ⟨g, hg⟩
    exact ⟨fun x => g (rep u v uv x), fun x y he => hg _ _ ⟨x,y,he,rfl,rfl⟩⟩

abbrev Layer := Fin 5
abbrev ProductVertex (k : Nat) := Vertex k × Layer

def step (i j : Layer) : Prop := j = i + 1 ∨ i = j + 1

def Edge {k} (u v : ProductVertex k) : Prop := Adj u.1 v.1 ∧ step u.2 v.2

theorem vertex_count (k) : Fintype.card (ProductVertex k) = 25*k := by
  rw [Fintype.card_prod, ThreeColorHalving.vertex_count, Fintype.card_fin]; omega

private theorem no_step_triangle :
    ∀ i j l, step i j → step j l → ¬ step i l := by unfold step; decide

theorem triangle_free {k} (x y z : ProductVertex k) (h : Edge x y) (g : Edge y z) :
    ¬ Edge x z := fun e => no_step_triangle _ _ _ h.2 g.2 e.2

/-- A shared edge and one attached tip already form a triangle.
The orientation below is also the one used by the merge rule. -/
theorem cannot_merge {k} (a b u v : ProductVertex k) :
    ¬(Edge a b ∧ Edge a u ∧ Edge b u ∧ Edge a v ∧ Edge b v) :=
  fun h => triangle_free a b u h.1 h.2.2.1 h.2.1

abbrev Lists (k : Nat) := ProductVertex k → Finset Color

def restrictSet {k} (B : Lists k) : Finset (ProductVertex k) :=
  Finset.univ.filter fun v => B v ≠ Finset.univ

def Half {k} (B : Lists k) := Fintype.card (ProductVertex k) ≤ 2*(restrictSet B).card

def Allows {k} (B : Lists k) (f : ProductVertex k → Color) := ∀ v, f v ∈ B v

def intersectLayers {k} (B : Lists k) : Branch k :=
  fun u => Finset.univ.filter fun c => ∀ j : Layer, c ∈ B (u,j)

private theorem half_down {k} (B : Lists k) (h : Half B) : Halves (intersectLayers B) := by
  classical
  have sub : restrictSet B ⊆ narrowed (intersectLayers B) ×ˢ (Finset.univ : Finset Layer) := by
    rintro ⟨u,j⟩ hu
    have hn := (Finset.mem_filter.mp hu).2
    simp only [Finset.mem_product, Finset.mem_univ, and_true, narrowed,
      Finset.mem_filter, true_and]
    intro hall
    apply hn
    apply Finset.eq_univ_iff_forall.mpr
    intro c
    have hc := Finset.eq_univ_iff_forall.mp hall c
    exact (Finset.mem_filter.mp hc).2 j
  have hc := Finset.card_le_card sub
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hc
  unfold Half at h
  rw [Fintype.card_prod, Fintype.card_fin] at h
  unfold Halves
  omega

private theorem allows_down {k} (B : Lists k) (f : Vertex k → Color)
    (h : Allows B (fun v => f v.1)) : Admits (intersectLayers B) f :=
  fun u => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => h (u,j)⟩

theorem three_halves_fail {k} (hk : 6 ≤ k) (bs : List (Lists k)) (size : bs.length ≤ 3)
    (half : ∀ B ∈ bs, Half B) :
    ∃ f, Valid Edge f ∧ ∀ B ∈ bs, ¬Allows B f := by
  obtain ⟨g, good, out⟩ := ThreeColorHalving.three_halves_fail hk
    (bs.map intersectLayers) (by simpa using size)
    (fun b hb => by obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hb; exact half_down B (half B hB))
  exact ⟨fun v => g v.1, fun _ _ he => good _ _ he.1,
    fun B hB h => out _ (List.mem_map_of_mem hB) (allows_down B g h)⟩

theorem three_halves_fail_up_to_permutation {k} (hk : 46 ≤ k) (bs : List (Lists k))
    (size : bs.length ≤ 3) (half : ∀ B ∈ bs, Half B) :
    ∃ f, Valid Edge f ∧ ∀ B ∈ bs, ∀ e : Equiv.Perm Color, ¬Allows B (e ∘ f) := by
  obtain ⟨g, good, out⟩ := ThreeColorHalving.three_halves_fail_up_to_permutation hk
    (bs.map intersectLayers) (by simpa using size)
    (fun b hb => by obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hb; exact half_down B (half B hB))
  exact ⟨fun v => g v.1, fun _ _ he => good _ _ he.1,
    fun B hB e h => out _ (List.mem_map_of_mem hB) e (allows_down B (e ∘ g) h)⟩

-- Every vertex has at least two neighbors in its original five-slot block.
private def localEdge (a b : Slot) : Bool :=
  match a, b with
  | some x, some y => decide (x ≠ y ∧ (2 ≤ x.val ∨ 2 ≤ y.val))
  | none, some y => y.val < 2
  | some x, none => x.val < 2
  | none, none => false

private theorem localSound {k} (i : Fin k) (a b : Slot) (h : localEdge a b = true) :
    Adj (i,a) (i,b) := by
  cases a <;> cases b <;> simp_all [localEdge, Adj, diamond]

private theorem two_local : ∀ a, ∃ b c, b ≠ c ∧ localEdge a b = true ∧ localEdge a c = true :=
  by decide

private theorem two_layer : ∀ i, ∃ a b, a ≠ b ∧ step i a ∧ step i b := by unfold step; decide

/-- In particular no vertex qualifies for degree-at-most-two peeling. -/
theorem three_neighbors {k} (v : ProductVertex k) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Edge v x ∧ Edge v y ∧ Edge v z := by
  rcases v with ⟨⟨i,s⟩,l⟩
  obtain ⟨b,c,bc,hb,hc⟩ := two_local s
  obtain ⟨p,q,pq,hp,hq⟩ := two_layer l
  exact ⟨((i,b),p), ((i,b),q), ((i,c),p),
    fun e => pq (congrArg Prod.snd e),
    fun e => bc (congrArg (fun x : ProductVertex k => x.1.2) e),
    fun e => bc (congrArg (fun x : ProductVertex k => x.1.2) e),
    ⟨localSound i _ _ hb,hp⟩, ⟨localSound i _ _ hb,hq⟩, ⟨localSound i _ _ hc,hp⟩⟩

inductive Walk {k : Nat} (u : ProductVertex k) : ProductVertex k → Prop
  | refl : Walk u u
  | stepTo {v w} : Walk u v → Edge v w → Walk u w

private theorem four_steps : ∀ i j, ∃ a b c, step i a ∧ step a b ∧ step b c ∧ step c j :=
  by unfold step; decide

private theorem within {k} (v : Vertex k) (i j : Layer) : Walk (v,i) (v,j) := by
  obtain ⟨t,_,_,ht,_⟩ := two_local v.2
  have sym : ∀ x y, localEdge x y = true → localEdge y x = true := by decide
  have forth := localSound v.1 _ _ ht
  have back := localSound v.1 _ _ (sym _ _ ht)
  obtain ⟨a,b,c,h₁,h₂,h₃,h₄⟩ := four_steps i j
  have w₁ : Walk (v,i) ((v.1,t),a) := Walk.stepTo .refl ⟨forth,h₁⟩
  have w₂ : Walk (v,i) (v,b) := w₁.stepTo ⟨back,h₂⟩
  have w₃ : Walk (v,i) ((v.1,t),c) := w₂.stepTo ⟨forth,h₃⟩
  exact w₃.stepTo ⟨back,h₄⟩

theorem connected (k) (u v : ProductVertex (k+1)) : Walk u v := by
  have lift {s t : Vertex (k+1)} (h : Reach s t) (i j : Layer) : Walk (s,i) (t,j) := by
    induction h generalizing j with
    | refl => exact within _ _ _
    | step _ he ih => exact (ih (j+1)).stepTo ⟨he, Or.inr rfl⟩
  exact lift (ThreeColorHalving.connected k u.1 v.1) u.2 v.2

private def slotOnCycle (j : Layer) : Slot :=
  if j.val = 0 ∨ j.val = 2 then some 0 else if j.val = 4 then some 3 else some 2
private theorem cycle_inside : ∀ i j, step i j → localEdge (slotOnCycle i) (slotOnCycle j) = true :=
  by unfold step; decide
private theorem c5_not_bipartite : ∀ f : Layer → Bool, ¬(∀ i j, step i j → f i ≠ f j) :=
  by
    intro f h
    have odd : ∀ a b c d e : Bool, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False := by
      intro a b c d e; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
    exact odd (f 0) (f 1) (f 2) (f 3) (f 4)
      (h 0 1 (by unfold step; decide)) (h 1 2 (by unfold step; decide))
      (h 2 3 (by unfold step; decide)) (h 3 4 (by unfold step; decide))
      (h 4 0 (by unfold step; decide))

theorem not_bipartite (k) : ¬ ∃ f : ProductVertex (k+1) → Bool,
    ∀ u v, Edge u v → f u ≠ f v := by
  rintro ⟨f,hf⟩
  let cycle (j : Layer) : ProductVertex (k+1) := ((0,slotOnCycle j),j)
  exact c5_not_bipartite (f ∘ cycle) (fun i j hij =>
    hf (cycle i) (cycle j) ⟨localSound 0 _ _ (cycle_inside i j hij),hij⟩)

-- Quotient of the original ring by identifying its two tips in every block.
-- Keep one tip, the two middle vertices, and the connector per block.
abbrev QVertex (k : Nat) := Fin k × Fin 4

private def tag : Slot → Fin 4
  | none => 3
  | some a => if a.val < 2 then 0 else if a.val = 2 then 1 else 2

def collapse {k} (v : Vertex k) : QVertex k := (v.1,tag v.2)

def QEdge {k} (p q : QVertex k) : Prop :=
  ∃ u v, Adj u v ∧ collapse u = p ∧ collapse v = q

private def possible (a : Fin 4) : List (Fin 4) :=
  if a = 0 then [] else if a = 1 then [0,2] else if a = 2 then [0,1] else [0]

-- Non-tips are peeled first. A tip is last and has no tip neighbors.
def atOrLater {k} (p q : QVertex k) : Prop := p.2 = 0 → q.2 = 0

def candidates {k} (p : QVertex k) : List (QVertex k) :=
  if p.2 = 3 then [(p.1,0),(next p.1,0)] else (possible p.2).map fun a => (p.1,a)

private theorem inside_tags : ∀ a b, diamond a b →
    (tag (some a) = 0 → tag (some b) = 0) → tag (some b) ∈ possible (tag (some a)) :=
  by unfold diamond; decide

theorem original_ring_peels {k} (p : QVertex k) :
    (candidates p).length ≤ 2 ∧ ∀ q, QEdge p q → atOrLater p q → q ∈ candidates p := by
  constructor
  · unfold candidates
    split
    · simp
    · simp only [List.length_map]
      exact (by decide : ∀ t : Fin 4, (possible t).length ≤ 2) _
  · rintro q ⟨⟨i,_ | a⟩,⟨j,_ | b⟩,he,rfl,rfl⟩ late
    · exact False.elim he
    · obtain ⟨hi,hb⟩ := he
      rcases hi with rfl | rfl <;> simp [candidates,collapse,tag,hb]
    · obtain ⟨_,ha⟩ := he
      have hh := late (by simp [collapse,tag,ha])
      exact False.elim (by change (3 : Fin 4) = 0 at hh; contradiction)
    · obtain ⟨rfl,hab⟩ := he
      have ha : tag (some a) ≠ 3 := (by decide : ∀ j : Fin 4, tag (some j) ≠ 3) a
      have hm := inside_tags a b hab late
      simp only [candidates,collapse,ha,ite_false,List.mem_map]
      exact ⟨_,hm,rfl⟩

#print axioms original_ring_peels

#print axioms merge_iff
#print axioms cannot_merge
#print axioms three_neighbors
#print axioms connected
#print axioms not_bipartite
#print axioms three_halves_fail
#print axioms three_halves_fail_up_to_permutation

end DiamondCompression
