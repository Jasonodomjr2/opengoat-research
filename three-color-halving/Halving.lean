import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.ByContra

/-! An obstruction to three-way, all-solutions-preserving list splits for graph
three-coloring. No computation on a sampled graph enters the family theorem. -/

namespace ThreeColorHalving

abbrev Color := Fin 3
abbrev Slot := Option (Fin 4)
abbrev Vertex (k : Nat) := Fin k × Slot
abbrev Branch (k : Nat) := Vertex k → Finset Color

-- Slot none is the connector. Slots 0 and 1 are the two nonadjacent tips
-- of a diamond, slots 2 and 3 its adjacent middle vertices.
def next {k : Nat} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def diamond (a b : Fin 4) : Prop := a ≠ b ∧ (2 ≤ a.val ∨ 2 ≤ b.val)

def Adj {k : Nat} (u v : Vertex k) : Prop :=
  match u.2, v.2 with
  | some a, some b => u.1 = v.1 ∧ diamond a b
  | none, some b => (v.1 = u.1 ∨ v.1 = next u.1) ∧ b.val < 2
  | some a, none => (u.1 = v.1 ∨ u.1 = next v.1) ∧ a.val < 2
  | none, none => False

def Proper {k : Nat} (f : Vertex k → Color) : Prop :=
  ∀ u v, Adj u v → f u ≠ f v

def Admits {k : Nat} (B : Branch k) (f : Vertex k → Color) : Prop :=
  ∀ v, f v ∈ B v

def narrowed {k : Nat} (B : Branch k) : Finset (Vertex k) :=
  Finset.univ.filter fun v => B v ≠ Finset.univ

def Halves {k : Nat} (B : Branch k) : Prop :=
  Fintype.card (Vertex k) ≤ 2 * (narrowed B).card

theorem vertex_count (k : Nat) : Fintype.card (Vertex k) = 5*k := by
  simp [Vertex, Slot, Nat.mul_comm]

def paint (r : Color) (a : Fin 4) : Color :=
  if a.val < 2 then r else if a.val = 2 then r + 1 else r + 2

private theorem paint_edges :
    ∀ r a b, diamond a b → paint r a ≠ paint r b := by unfold diamond; decide
private theorem paint_onto : ∀ a c, ∃ r, paint r a = c := by decide
private theorem tip_color : ∀ r a, a.val < 2 → paint r a = r := by decide

def spare (a b : Color) : Color :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

private theorem spare_ok : ∀ a b, spare a b ≠ a ∧ spare a b ≠ b := by decide

def coloring {k : Nat} (r : Fin k → Color) (v : Vertex k) : Color :=
  match v.2 with
  | none => spare (r v.1) (r (next v.1))
  | some j => paint (r v.1) j

theorem coloring_proper {k : Nat} (r : Fin k → Color) : Proper (coloring r) := by
  rintro ⟨i, _ | a⟩ ⟨j, _ | b⟩ h
  · exact False.elim h
  · obtain ⟨hij, hb⟩ := h
    change spare (r i) (r (next i)) ≠ paint (r j) b
    rw [tip_color _ _ hb]
    rcases hij with rfl | rfl
    · exact (spare_ok _ _).1
    · exact (spare_ok _ _).2
  · obtain ⟨hij, ha⟩ := h
    change paint (r i) a ≠ spare (r j) (r (next j))
    rw [tip_color _ _ ha]
    rcases hij with rfl | rfl
    · exact (spare_ok _ _).1.symm
    · exact (spare_ok _ _).2.symm
  · obtain ⟨rfl, he⟩ := h
    exact paint_edges _ _ _ he

/-- Outside a specified set of blocks there must be a diamond vertex with
a forbidden color: connectors account for at most k restrictions, and the
specified diamonds account for at most four each. -/
private theorem miss_outside {k : Nat} (B : Branch k) (hB : Halves B)
    (used : Finset (Fin k)) (small : 8*used.card < 3*k) :
    ∃ i ∉ used, ∃ (a : Fin 4) (c : Color), c ∉ B (i, some a) := by
  classical
  by_contra! all
  let tips : Finset Slot := Finset.univ.erase none
  have ht : tips.card = 4 := by decide
  have subset : narrowed B ⊆
      (Finset.univ : Finset (Fin k)) ×ˢ ({none} : Finset Slot) ∪ used ×ˢ tips := by
    rintro ⟨i, _ | a⟩ hv
    · simp
    · by_cases hi : i ∈ used
      · simp [hi, tips]
      · have he : B (i, some a) = Finset.univ := by
          ext c
          simp [all i hi a c]
        exact False.elim ((Finset.mem_filter.mp hv).2 he)
  have hcard := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Finset.card_singleton, Nat.mul_one, ht] at hcard
  unfold Halves at hB
  rw [vertex_count] at hB
  omega

private theorem escape {k : Nat} (bs : List (Branch k))
    (used : Finset (Fin k)) (old : Fin k → Color)
    (budget : 8*(used.card + bs.length) < 3*k+8)
    (halves : ∀ B ∈ bs, Halves B) :
    ∃ r, (∀ i ∈ used, r i = old i) ∧ ∀ B ∈ bs, ¬Admits B (coloring r) := by
  classical
  induction bs generalizing used old with
  | nil => exact ⟨old, by simp, by simp⟩
  | cons B bs ih =>
    simp only [List.length_cons] at budget
    obtain ⟨i, hi, a, c, hc⟩ := miss_outside B (halves B (by simp)) used (by omega)
    obtain ⟨shift, hs⟩ := paint_onto a c
    let assigned := Function.update old i shift
    have hb : 8*((insert i used).card + bs.length) < 3*k+8 := by
      rw [Finset.card_insert_of_notMem hi]; omega
    obtain ⟨r, fixed, rejects⟩ := ih (insert i used) assigned hb
      (fun b h => halves b (List.mem_cons_of_mem _ h))
    refine ⟨r, ?_, ?_⟩
    · intro j hj
      have ne : j ≠ i := fun he => hi (he ▸ hj)
      simpa [assigned, ne] using fixed j (Finset.mem_insert_of_mem hj)
    · intro b h
      rcases List.mem_cons.mp h with rfl | htail
      · intro hadmits
        have hr : r i = shift := by simpa [assigned] using fixed i (by simp)
        have hallowed := hadmits (i, some a)
        change paint (r i) a ∈ b (i, some a) at hallowed
        exact hc (by simpa [hr, hs] using hallowed)
      · exact rejects b htail

/-- Even overlapping list cases may be chosen with arbitrary knowledge of the graph. -/
theorem list_cover_fails {k : Nat} (bs : List (Branch k))
    (budget : 8*bs.length < 3*k+8) (halves : ∀ B ∈ bs, Halves B) :
    ∃ f, Proper f ∧ ∀ B ∈ bs, ¬Admits B f := by
  obtain ⟨r, _, out⟩ := escape bs ∅ (fun _ => 0) (by simpa using budget) halves
  exact ⟨coloring r, coloring_proper r, out⟩

theorem three_halves_fail {k : Nat} (hk : 6 ≤ k) (bs : List (Branch k))
    (hsize : bs.length ≤ 3) (h : ∀ B ∈ bs, Halves B) :
    ∃ f, Proper f ∧ ∀ B ∈ bs, ¬Admits B f :=
  list_cover_fails bs (by omega) h

theorem eighteen_halves_fail {k : Nat} (hk : 46 ≤ k) (bs : List (Branch k))
    (hsize : bs.length ≤ 18) (h : ∀ B ∈ bs, Halves B) :
    ∃ f, Proper f ∧ ∀ B ∈ bs, ¬Admits B f :=
  list_cover_fails bs (by omega) h

/-- A global permutation renames the same three colors at every vertex. -/
def pull {k : Nat} (e : Equiv.Perm Color) (B : Branch k) : Branch k :=
  fun v => Finset.univ.filter fun c => e c ∈ B v

private theorem pull_halves {k} (e : Equiv.Perm Color) (B : Branch k) :
    Halves (pull e B) ↔ Halves B := by
  have point (v) : pull e B v = Finset.univ ↔ B v = Finset.univ := by
    simp only [Finset.eq_univ_iff_forall, pull, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun h c => by simpa using h (e.symm c), fun h c => h (e c)⟩
  have same : narrowed (pull e B) = narrowed B := by
    ext v
    simp [narrowed, point]
  simp only [Halves, same]

theorem three_halves_fail_up_to_permutation {k : Nat} (hk : 46 ≤ k)
    (bs : List (Branch k)) (hsize : bs.length ≤ 3) (h : ∀ B ∈ bs, Halves B) :
    ∃ f, Proper f ∧ ∀ B ∈ bs, ∀ e : Equiv.Perm Color, ¬Admits B (e ∘ f) := by
  classical
  let perms := (Finset.univ : Finset (Equiv.Perm Color)).toList
  have plen : perms.length = 6 := by
    simp [perms, Fintype.card_perm, Color, Nat.factorial]
  let variants (xs : List (Branch k)) := xs.flatMap fun B => perms.map fun e => pull e B
  have vlen (xs : List (Branch k)) : (variants xs).length = 6*xs.length := by
    induction xs with
    | nil => simp [variants]
    | cons x xs ih =>
      change ((perms.map fun e => pull e x) ++ variants xs).length = _
      simp only [List.length_append, List.length_map, plen, ih, List.length_cons]; omega
  have vhalves : ∀ b ∈ variants bs, Halves b := by
    intro b hb
    obtain ⟨B, hB, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb
    exact (pull_halves e B).2 (h B hB)
  obtain ⟨f, hf, hout⟩ := eighteen_halves_fail hk (variants bs)
    (by rw [vlen]; omega) vhalves
  refine ⟨f, hf, ?_⟩
  intro B hB e hadmits
  have hm : e ∈ perms := by simp [perms]
  apply hout (pull e B) (List.mem_flatMap.mpr ⟨B, hB, List.mem_map.mpr ⟨e, hm, rfl⟩⟩)
  intro v
  simpa [pull] using hadmits v

/-- Undirected reachability. Each step must follow an edge of the defined graph. -/
inductive Reach {k : Nat} (u : Vertex k) : Vertex k → Prop
  | refl : Reach u u
  | step {v w} : Reach u v → Adj v w → Reach u w

private theorem adj_symm {k} {u v : Vertex k} (h : Adj u v) : Adj v u := by
  obtain ⟨i, _ | a⟩ := u <;> obtain ⟨j, _ | b⟩ := v
  · exact h
  · exact h
  · exact h
  · obtain ⟨h, hab, hc⟩ := h
    exact ⟨h.symm, hab.symm, hc.symm⟩

private theorem join_walk {k} {u v w : Vertex k} (uv : Reach u v) (vw : Reach v w) :
    Reach u w := by
  induction vw with
  | refl => exact uv
  | step _ e ih => exact ih.step e

private theorem reverse_walk {k} {u v : Vertex k} (h : Reach u v) : Reach v u := by
  induction h with
  | refl => exact .refl
  | step _ e ih => exact join_walk (.step .refl (adj_symm e)) ih

private def tip {k} (i : Fin k) : Vertex k := (i, some 0)

private theorem from_tip {k} (i : Fin k) (s : Slot) : Reach (tip i) (i, s) := by
  cases s with
  | none => exact .step .refl ⟨Or.inl rfl, by decide⟩
  | some a =>
    by_cases z : a = 0
    · subst a; exact .refl
    by_cases h : 2 ≤ a.val
    · exact .step .refl ⟨rfl, Ne.symm z, Or.inr h⟩
    · have ht : (2 : Fin 4) ≠ a := by
        intro he; subst a; exact h (by decide)
      have mid : Reach (tip i) (i, some 2) :=
        .step .refl ⟨rfl, by decide, Or.inr (by decide)⟩
      exact .step mid ⟨rfl, ht, Or.inl (by decide)⟩

private theorem around_ring {k} (i : Fin k) : Reach (tip i) (tip (next i)) :=
  (from_tip i none).step ⟨Or.inr rfl, by decide⟩

theorem connected (k : Nat) (u v : Vertex (k+1)) : Reach u v := by
  have base (i : Fin (k+1)) : Reach (tip (0 : Fin (k+1))) (tip i) := by
    induction i using Fin.induction with
    | zero => exact .refl
    | succ i ih =>
      have hn : next i.castSucc = i.succ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt (by have := i.isLt; change i.val+1 < k+1; omega)
      exact join_walk ih (hn ▸ around_ring i.castSucc)
  have all (w : Vertex (k+1)) : Reach (tip (0 : Fin (k+1))) w :=
    join_walk (base w.1) (from_tip w.1 w.2)
  exact join_walk (reverse_walk (all u)) (all v)

#print axioms ThreeColorHalving.connected
#print axioms ThreeColorHalving.three_halves_fail_up_to_permutation
#print axioms ThreeColorHalving.three_halves_fail
#print axioms ThreeColorHalving.eighteen_halves_fail

end ThreeColorHalving
