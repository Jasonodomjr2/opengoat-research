import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Exact 3-SAT and independent sets of degree at most three

Lean formalization by Jasonodomjr2. The clause-triangle / variable-cycle
reduction is classical (Garey, Johnson and Stockmeyer, 1976). On OpenGoat
task 0bfc49ba4f6a, lizthegrey proposed the occurrence-indexed version and
the split between graph correctness and a time-certified encoding machine.
GSJProgo reported an earlier unfinished Lean attempt in that thread.

* Original reduction: M. R. Garey, D. S. Johnson and L. Stockmeyer,
  "Some simplified NP-complete graph problems" (1976),
  https://doi.org/10.1016/0304-3975(76)90059-1 .
* OpenGoat discussion: https://opengoat.com/pnp/lemmas/og-0bfc49ba4f6a#history .

The entry point is `exact3SAT_subcubic_independentSet`. It uses the task's
decoded source and target predicates. The separate bit-string transducer
and its polynomial time certificate remain open in this development.
To reproduce, run `lake env lean SubcubicIndependentSet.lean` in a mathlib
v4.36.0 checkout with Lean v4.36.0. If you reuse this formalization, please
cite Jasonodomjr2 and this file alongside the construction's original authors
and lizthegrey's task note.
-/
namespace SubcubicIS

abbrev Slot (m : ℕ) := Fin m × Fin 3
abbrev Vertex (m : ℕ) := Slot m ⊕ (Slot m × Bool)
abbrev Block (m : ℕ) := Fin m ⊕ Slot m
variable {m : ℕ}

structure Formula (m : ℕ) where
  var : Slot m → ℕ
  sign : Slot m → Bool

def Sat (F : Formula m) : Prop :=
  ∃ a : ℕ → Bool, ∀ c, ∃ j, a (F.var (c,j)) = F.sign (c,j)

/-- The cycle follows input order within the occurrences of one variable. -/
def occurrences (F : Formula m) (x : ℕ) : List (Slot m) :=
  (((List.finRange m).flatMap fun c => (List.finRange 3).map (c, ·)).filter (fun p => F.var p == x)).dedup

@[simp] theorem mem_occurrences (F : Formula m) (x : ℕ) (p : Slot m) :
    p ∈ occurrences F x ↔ F.var p = x := by
  rcases p with ⟨c,j⟩
  simp [occurrences]

theorem nodup_occurrences (F : Formula m) (x : ℕ) : (occurrences F x).Nodup := by
  exact List.nodup_dedup _

def nextSlot (F : Formula m) (p : Slot m) := (occurrences F (F.var p)).formPerm p
def prevSlot (F : Formula m) (p : Slot m) := (occurrences F (F.var p)).formPerm.symm p

@[simp] theorem var_next (F : Formula m) (p : Slot m) : F.var (nextSlot F p) = F.var p :=
  (mem_occurrences ..).mp (List.formPerm_apply_mem_of_mem ((mem_occurrences ..).mpr rfl))

@[simp] theorem prev_next (F : Formula m) (p : Slot m) : prevSlot F (nextSlot F p) = p := by
  unfold prevSlot
  rw [var_next]
  exact Equiv.symm_apply_apply _ _

/-- A transition that can only go from false to true is constant on each cycle. -/
theorem propagate (F : Formula m) (P : Slot m → Prop)
    (step : ∀ p, P p → P (nextSlot F p)) {p q : Slot m}
    (same : F.var p = F.var q) (hp : P p) : P q := by
  let L := occurrences F (F.var p)
  have hpL : p ∈ L := (mem_occurrences ..).mpr rfl
  have hqL : q ∈ L := (mem_occurrences ..).mpr same.symm
  have cyc := (nodup_occurrences F (F.var p)).isCycleOn_formPerm
  obtain ⟨n, hn⟩ := cyc.exists_pow_eq' (Set.toFinite _) hpL hqL
  have walk (k : ℕ) : (L.formPerm ^ k) p ∈ L ∧ P ((L.formPerm ^ k) p) := by
    induction k with
    | zero => simpa using And.intro hpL hp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨List.formPerm_apply_mem_of_mem ih.1, ?_⟩
      have v := (mem_occurrences ..).mp ih.1
      simpa only [nextSlot, v, L] using step _ ih.2
  exact hn ▸ (walk n).2

/-- A clause slot touches the variable port that falsifies its literal. -/
def Adj (F : Formula m) : Vertex m → Vertex m → Prop
  | .inl p, .inl q => p.1 = q.1 ∧ p ≠ q
  | .inl p, .inr (q,b) | .inr (q,b), .inl p => p = q ∧ b ≠ F.sign p
  | .inr (p,true), .inr (q,false) => p = q ∨ nextSlot F p = q
  | .inr (p,false), .inr (q,true) => q = p ∨ nextSlot F q = p
  | .inr (_,true), .inr (_,true) | .inr (_,false), .inr (_,false) => False

instance (F : Formula m) (u v : Vertex m) : Decidable (Adj F u v) := by
  rcases u with p | ⟨p,b⟩ <;> rcases v with q | ⟨q,d⟩
  · dsimp [Adj]; infer_instance
  · dsimp [Adj]; infer_instance
  · dsimp [Adj]; infer_instance
  · cases b <;> cases d <;> dsimp [Adj] <;> infer_instance

theorem adj_symm (F : Formula m) {u v} : Adj F u v → Adj F v u := by
  rcases u with p | ⟨p,b⟩ <;> rcases v with q | ⟨q,d⟩
  · exact fun h => ⟨h.1.symm, Ne.symm h.2⟩
  · exact id
  · exact id
  · cases b <;> cases d <;> exact id

def Independent (F : Formula m) (I : Finset (Vertex m)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ Adj F u v

def block : Vertex m → Block m
  | .inl p => .inl p.1
  | .inr (p,_) => .inr p

@[simp] theorem blockCount : Fintype.card (Block m) = 4*m := by
  simp [Block, Slot, Fintype.card_sum, Fintype.card_prod]; omega

@[simp] theorem vertexCount : Fintype.card (Vertex m) = 9*m := by
  simp [Vertex, Slot, Fintype.card_sum, Fintype.card_prod]; omega

private theorem separate {F : Formula m} {I} (hi : Independent F I) :
    Set.InjOn block (I : Set (Vertex m)) := by
  intro u hu v hv e
  rcases u with p | ⟨p,b⟩ <;> rcases v with q | ⟨q,d⟩
  · have h : p.1 = q.1 := Sum.inl.inj e
    by_contra ne
    exact hi _ hu _ hv ⟨h, fun eq => ne (congrArg Sum.inl eq)⟩
  · cases e
  · cases e
  · obtain rfl : p = q := Sum.inr.inj e
    cases b <;> cases d <;> first | rfl | exact False.elim (hi _ hu _ hv (Or.inl rfl))

private theorem complete {F : Formula m} {I} (hi : Independent F I) (hk : I.card = 4*m)
    (b : Block m) : ∃ v ∈ I, block v = b := by
  have h : I.image block = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_image_of_injOn (separate hi), hk, Finset.card_univ, blockCount])
  exact Finset.mem_image.mp (h ▸ Finset.mem_univ b)

private theorem true_propagates {F : Formula m} {I} (hi : Independent F I)
    (hk : I.card = 4*m) (p : Slot m) (hp : Sum.inr (p,true) ∈ I) :
    Sum.inr (nextSlot F p,true) ∈ I := by
  obtain ⟨v,hv,e⟩ := complete hi hk (.inr (nextSlot F p))
  rcases v with q | ⟨q,b⟩
  · cases e
  · obtain rfl : q = nextSlot F p := Sum.inr.inj e
    cases b
    · exact False.elim (hi _ hp _ hv (Or.inr rfl))
    · exact hv

theorem decode {F : Formula m} {I} (hi : Independent F I) (hk : I.card = 4*m) : Sat F := by
  classical
  let a (x : ℕ) := decide (∃ p, F.var p = x ∧ Sum.inr (p,true) ∈ I)
  have true_iff (p : Slot m) : a (F.var p) = true ↔ Sum.inr (p,true) ∈ I := by
    simp only [a, decide_eq_true_eq]
    constructor
    · rintro ⟨q,hq,h⟩
      exact propagate F _ (true_propagates hi hk) hq h
    · exact fun h => ⟨p,rfl,h⟩
  refine ⟨a, fun c => ?_⟩
  obtain ⟨v,hv,e⟩ := complete hi hk (.inl c)
  rcases v with ⟨d,j⟩ | ⟨q,b⟩
  · have ed : d = c := Sum.inl.inj e
    subst d
    refine ⟨j, ?_⟩
    obtain ⟨w,hw,ew⟩ := complete hi hk (.inr (c,j))
    rcases w with q | ⟨q,b⟩
    · cases ew
    · obtain rfl : q = (c,j) := Sum.inr.inj ew
      have sign : b = F.sign (c,j) := by
        by_contra h; exact hi _ hv _ hw ⟨rfl,h⟩
      rw [← sign]
      cases b
      · cases ha : a (F.var (c,j)) with
        | false => rfl
        | true => exact False.elim (hi _ ((true_iff _).mp ha) _ hw (Or.inl rfl))
      · exact (true_iff _).mpr hw
  · cases e

theorem encode {F : Formula m} (hs : Sat F) :
    ∃ I : Finset (Vertex m), I.card = 4*m ∧ Independent F I := by
  classical
  obtain ⟨a,ha⟩ := hs
  choose pick hp using ha
  let rep : Block m → Vertex m
    | .inl c => .inl (c,pick c)
    | .inr p => .inr (p,a (F.var p))
  have left (b : Block m) : block (rep b) = b := by cases b <;> rfl
  refine ⟨Finset.univ.image rep, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (Function.LeftInverse.injective left),
        Finset.card_univ, blockCount]
  · intro u hu v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    cases i with
    | inl c =>
      cases j with
      | inl d => change ¬ (c = d ∧ _); rintro ⟨rfl,h⟩; exact h rfl
      | inr q => change ¬ ((c,pick c) = q ∧ _); rintro ⟨rfl,h⟩; exact h (hp c)
    | inr p =>
      cases j with
      | inl d => change ¬ ((d,pick d) = p ∧ _); rintro ⟨rfl,h⟩; exact h (hp d)
      | inr q =>
        change ¬ Adj F (.inr (p,a (F.var p))) (.inr (q,a (F.var q)))
        cases h : a (F.var p) <;> cases h' : a (F.var q) <;> simp only [Adj, not_false_eq_true]
        all_goals rintro (rfl | rfl) <;> simp_all

theorem sat_iff {F : Formula m} :
    Sat F ↔ ∃ I : Finset (Vertex m), I.card = 4*m ∧ Independent F I :=
  ⟨encode, fun ⟨_,hk,hi⟩ => decode hi hk⟩

/-- An explicit upper bound on the neighbors of a vertex. For a singleton cycle
the two opposite ports are joined only once. -/
def near (F : Formula m) : Vertex m → Finset (Vertex m)
  | .inl (c,j) =>
    insert (.inr ((c,j), !F.sign (c,j)))
      ((Finset.univ.erase j).image fun i => Sum.inl (c,i))
  | .inr (p,true) => {.inr (p,false), .inr (nextSlot F p,false), .inl p}
  | .inr (p,false) => {.inr (p,true), .inr (prevSlot F p,true), .inl p}

theorem near_bound (F : Formula m) (u : Vertex m) : (near F u).card ≤ 3 := by
  rcases u with ⟨c,j⟩ | ⟨p,b⟩
  · apply (Finset.card_insert_le ..).trans
    have h := Finset.card_image_le (f := fun i : Fin 3 => (Sum.inl (c,i) : Vertex m))
      (s := Finset.univ.erase j)
    have e : (Finset.univ.erase j).card = 2 := by simp
    omega
  · cases b <;> exact Finset.card_le_three

theorem mem_near (F : Formula m) {u v} (h : Adj F u v) : v ∈ near F u := by
  rcases u with ⟨c,j⟩ | ⟨p,b⟩ <;> rcases v with ⟨d,i⟩ | ⟨q,t⟩
  · obtain ⟨rfl,ne⟩ := h
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr
      ⟨fun e => ne (by cases e; rfl), Finset.mem_univ _⟩, rfl⟩
  · obtain ⟨rfl,ne⟩ := h
    have e : t = !F.sign (c,j) := by cases t <;> cases s : F.sign (c,j) <;> simp_all
    simp [near,e]
  · obtain ⟨e,_⟩ := h
    subst p
    cases b <;> simp [near]
  · cases b <;> cases t <;> simp only [Adj] at h
    · rcases h with rfl | rfl <;> simp [near]
    · rcases h with rfl | rfl <;> simp [near]

/-- Number the three vertices per occurrence in clause-major order. -/
def number : Vertex m → ℕ
  | .inl (c,j) => 9*c.val + 3*j.val
  | .inr ((c,j),false) => 9*c.val + 3*j.val + 1
  | .inr ((c,j),true) => 9*c.val + 3*j.val + 2

theorem number_lt (v : Vertex m) : number v < 9*m := by
  rcases v with ⟨c,j⟩ | ⟨⟨c,j⟩,b⟩ <;> first | cases b <;> simp [number] <;> omega | simp [number]; omega

theorem number_inj : Function.Injective (@number m) := by
  intro u v
  rcases u with ⟨⟨c,hc⟩,⟨i,hi⟩⟩ | ⟨⟨⟨c,hc⟩,⟨i,hi⟩⟩,b⟩ <;>
    rcases v with ⟨⟨d,hd⟩,⟨j,hj⟩⟩ | ⟨⟨⟨d,hd⟩,⟨j,hj⟩⟩,t⟩ <;>
    try cases b
  all_goals try cases t
  all_goals simp [number]; omega

theorem number_onto {n : ℕ} (hn : n < 9*m) : ∃ v : Vertex m, number v = n := by
  let p : Slot m := (⟨n/9, by omega⟩, ⟨n/3%3, by omega⟩)
  rcases Nat.mod_lt n (by decide : 0 < 3) |> (fun h => show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with h|h|h
  · exact ⟨.inl p, by simp [number,p]; omega⟩
  · exact ⟨.inr (p,false), by simp [number,p]; omega⟩
  · exact ⟨.inr (p,true), by simp [number,p]; omega⟩

def vertices (m : ℕ) : List (Vertex m) :=
  (List.finRange m).flatMap fun c => (List.finRange 3).flatMap fun j =>
    [.inl (c,j), .inr ((c,j),false), .inr ((c,j),true)]

@[simp] theorem mem_vertices (v : Vertex m) : v ∈ vertices m := by
  rcases v with ⟨c,j⟩ | ⟨⟨c,j⟩,b⟩
  · simp [vertices]
  · cases b <;> simp [vertices]

/-- Candidate neighbor list used by the executable edge writer. -/
def candidates (F : Formula m) : Vertex m → List (Vertex m)
  | .inl (c,j) => .inr ((c,j), !F.sign (c,j)) ::
      (((List.finRange 3).filter (· != j)).map fun i => .inl (c,i))
  | .inr (p,true) => [.inr (p,false), .inr (nextSlot F p,false), .inl p]
  | .inr (p,false) => [.inr (p,true), .inr (prevSlot F p,true), .inl p]

private theorem mem_candidates (F : Formula m) (u v : Vertex m) :
    v ∈ candidates F u ↔ v ∈ near F u := by
  rcases u with ⟨c,j⟩ | ⟨p,b⟩
  · simp [candidates,near]
  · cases b <;> simp [candidates,near]

/-- Enumerate each undirected edge once, with its smaller endpoint first. -/
def edges (F : Formula m) : List (ℕ × ℕ) :=
  ((vertices m).flatMap fun u =>
    (((candidates F u).filter (fun v => decide (number u < number v ∧ Adj F u v))).map
      fun v => (number u, number v))).dedup

theorem mem_edges (F : Formula m) {i j} : (i,j) ∈ edges F ↔
    i < j ∧ ∃ u v : Vertex m, number u = i ∧ number v = j ∧ Adj F u v := by
  simp only [edges, List.mem_dedup, List.mem_flatMap, List.mem_map,
    List.mem_filter, mem_vertices, mem_candidates, true_and, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨u,v,⟨_,lt,h⟩,rfl,rfl⟩
    exact ⟨lt,u,v,rfl,rfl,h⟩
  · rintro ⟨lt,u,v,rfl,rfl,h⟩
    exact ⟨u,v,⟨mem_near F h,lt,h⟩,rfl,rfl⟩

def pairWith (i j : ℕ) := (min i j, max i j)

private theorem adj_irrefl (F : Formula m) (u : Vertex m) : ¬ Adj F u u := by
  rcases u with p | ⟨p,b⟩
  · simp [Adj]
  · cases b <;> simp [Adj]

theorem edge_of_adj (F : Formula m) {u v} (h : Adj F u v) :
    pairWith (number u) (number v) ∈ edges F := by
  have ne : number u ≠ number v := fun e => adj_irrefl F u (number_inj e ▸ h)
  rcases lt_or_gt_of_ne ne with hl|hl
  · simpa [pairWith, hl.le] using (mem_edges F).2 ⟨hl,u,v,rfl,rfl,h⟩
  · simpa [pairWith, hl.le] using (mem_edges F).2 ⟨hl,v,u,rfl,rfl,adj_symm F h⟩

theorem degree_le_three (F : Formula m) (i : ℕ) (hi : i < 9*m) :
    ((edges F).filter (fun e => e.1 == i || e.2 == i)).length ≤ 3 := by
  obtain ⟨u,rfl⟩ := number_onto hi
  let incident := (edges F).filter (fun e => e.1 == number u || e.2 == number u)
  have nodup : incident.Nodup := List.Nodup.filter _ (by exact List.nodup_dedup _)
  change incident.length ≤ 3
  rw [← List.toFinset_card_of_nodup nodup]
  apply le_trans (Finset.card_le_card (t := (near F u).image (fun w => pairWith (number u) (number w))) ?_)
    (Finset.card_image_le.trans (near_bound F u))
  rintro ⟨i,j⟩ h
  have ⟨he,hit⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
  obtain ⟨hlt,v,w,rfl,rfl,adj⟩ := (mem_edges F).mp he
  simp only [Bool.or_eq_true, beq_iff_eq] at hit
  rcases hit with same|same
  · obtain rfl := number_inj same
    exact Finset.mem_image.mpr ⟨w,mem_near F adj,by simp [pairWith,hlt.le]⟩
  · obtain rfl := number_inj same
    exact Finset.mem_image.mpr ⟨v,mem_near F (adj_symm F adj),by simp [pairWith,hlt.le]⟩

/-- This is the target's decoded edge-list predicate, including its exact
cardinality condition and its count of incident list entries. -/
def Target (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  (∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) ∧
  (∀ v < n, (E.filter (fun e => e.1 == v || e.2 == v)).length ≤ 3) ∧
  ∃ I : Finset ℕ, I.card = k ∧ (∀ v ∈ I, v < n) ∧ ∀ e ∈ E, ¬ (e.1 ∈ I ∧ e.2 ∈ I)

theorem sat_iff_target (F : Formula m) : Sat F ↔ Target (9*m) (edges F) (4*m) := by
  classical
  constructor
  · intro hs
    obtain ⟨I,hk,hi⟩ := encode hs
    refine ⟨?_,degree_le_three F, I.image number, ?_, ?_, ?_⟩
    · rintro ⟨i,j⟩ h
      obtain ⟨lt,u,v,rfl,rfl,_⟩ := (mem_edges F).mp h
      exact ⟨number_lt u,number_lt v,lt.ne⟩
    · rwa [Finset.card_image_of_injective _ number_inj]
    · intro v hv
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hv
      exact number_lt u
    · rintro ⟨i,j⟩ h ⟨h1,h2⟩
      obtain ⟨_,u,v,rfl,rfl,adj⟩ := (mem_edges F).mp h
      obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp h1
      obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp h2
      exact hi _ (number_inj ex ▸ hx) _ (number_inj ey ▸ hy) adj
  · rintro ⟨_,_,J,hk,hbound,hind⟩
    let I := Finset.univ.filter (fun v : Vertex m => number v ∈ J)
    have memI (u : Vertex m) : u ∈ I ↔ number u ∈ J := by simp [I]
    have image_eq : I.image number = J := by
      ext i
      constructor
      · intro hi; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi; exact (memI _).mp hu
      · intro hi; obtain ⟨u,rfl⟩ := number_onto (hbound i hi)
        exact Finset.mem_image.mpr ⟨u,(memI _).mpr hi,rfl⟩
    apply decode (I := I)
    · intro u hu v hv adj
      have bad := hind _ (edge_of_adj F adj)
      have a := (memI _).mp hu
      have b := (memI _).mp hv
      rcases le_total (number u) (number v) with h|h <;> simp [pairWith,h,a,b] at bad
    · rwa [← Finset.card_image_of_injective I number_inj, image_eq]

/-- Literals are signed integers, in the precise decoded input convention of
the task. Index by clause and slot before looking up a literal. -/
def literal (L : List (List ℤ)) (p : Slot L.length) : ℤ := (L.get p.1).getD p.2 0

def fromList (L : List (List ℤ)) : Formula L.length where
  var p := (literal L p).natAbs
  sign p := decide (0 < literal L p)

def ListSat (L : List (List ℤ)) : Prop :=
  ∃ a : ℕ → Bool, ∀ C ∈ L, ∃ l ∈ C,
    (0 < l ∧ a l.natAbs = true) ∨ (l < 0 ∧ a l.natAbs = false)

def WellFormed (n : ℕ) (L : List (List ℤ)) : Prop :=
  ∀ C ∈ L, C.length = 3 ∧ ∀ l ∈ C, l ≠ 0 ∧ l.natAbs ≤ n

private theorem truth_iff (a : ℕ → Bool) (l : ℤ) (nz : l ≠ 0) :
    a l.natAbs = decide (0 < l) ↔
      (0 < l ∧ a l.natAbs = true) ∨ (l < 0 ∧ a l.natAbs = false) := by
  by_cases h : 0 < l
  · have h' : ¬ l < 0 := by omega
    simp [h,h']
  · have h' : l < 0 := by omega
    simp [h,h']

theorem listSat_iff {n : ℕ} {L : List (List ℤ)} (wf : WellFormed n L) :
    ListSat L ↔ Sat (fromList L) := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a, fun c => ?_⟩
    let C := L.get c
    have hC : C ∈ L := List.get_mem ..
    obtain ⟨l,hl,truth⟩ := ha C hC
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hl
    have hlen := (wf C hC).1
    let j : Fin 3 := ⟨i, by omega⟩
    have lit : literal L (c,j) = l := by
      change C.getD i 0 = l
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using he
    refine ⟨j, ?_⟩
    change a (literal L (c,j)).natAbs = decide (0 < literal L (c,j))
    rw [lit]; exact (truth_iff a l ((wf C hC).2 l hl).1).mpr truth
  · rintro ⟨a,ha⟩
    refine ⟨a, fun C hC => ?_⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_iff_getElem.mp hC
    obtain ⟨j,hj⟩ := ha ⟨c,hc⟩
    have len := (wf _ (List.getElem_mem hc)).1
    have hjlt : j.val < L[c].length := by rw [len]; exact j.isLt
    have lit : literal L (⟨c,hc⟩,j) = L[c][j.val] := by
      simp [literal,List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]
    have mem := List.getElem_mem hjlt
    refine ⟨_, mem, (truth_iff _ _ ((wf _ (List.getElem_mem hc)).2 _ mem).1).mp ?_⟩
    change a (literal L (⟨c,hc⟩,j)).natAbs = decide (0 < literal L (⟨c,hc⟩,j)) at hj
    rwa [lit] at hj

/-- Main theorem. No uniqueness or consistent-sign hypothesis on a clause.
Unused and binary-large variable names do not increase the graph order. -/
theorem exact3SAT_subcubic_independentSet {n : ℕ} {L : List (List ℤ)} (wf : WellFormed n L) :
    ListSat L ↔ Target (9 * L.length) (edges (fromList L)) (4 * L.length) :=
  (listSat_iff wf).trans (sat_iff_target _)

/-- Opposite signs in one clause, with a repeated positive literal. -/
example : Target 9 (edges (fromList [[1,-1,1]])) 4 := by
  apply (exact3SAT_subcubic_independentSet (n := 1) (by simp [WellFormed])).mp
  exact ⟨fun _ => true, by simp⟩

/-- Repetition cannot make a contradictory pair of unit constraints satisfiable. -/
example : ¬ Target 18 (edges (fromList [[1,1,1],[-1,-1,-1]])) 8 := by
  intro h
  obtain ⟨a,ha⟩ := (exact3SAT_subcubic_independentSet (n := 1) (by simp [WellFormed])).mpr h
  have hp := ha [1,1,1] (by simp)
  have hn := ha [-1,-1,-1] (by simp)
  simp at hp hn
  grind

#print axioms exact3SAT_subcubic_independentSet

end SubcubicIS
