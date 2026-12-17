import CoverSteps41
/-
  Cover41: checker for the extension certificates of the representative coverage (obligation O4).
  (Jasonodomjr2 / Claude.)

  Generators are given as index maps (radix trees) together with their point maps; `GenOK` collects the
  kernel-checkable facts that make such an index map relation-preserving (`tabHom_of_gen`).  A word of
  generators is applied by `wordMap`.  `stepLoop` runs through all rows that are disjoint from the rows
  of a stage representative and checks one certificate per row; `step_of_loop` turns a successful run
  into the statement needed by `StepCert`.
-/
namespace C41

def treeMap (t : Tr) (v : Nat) : Nat :=
  match t.get 1024 v with
  | .leaf a _ _ => a
  | .node _ _ => 0

def sigOf (l : List Nat) (p : Nat) : Nat := l.getD p 0

structure GenOK (t : Tr) (sig : List Nat) : Prop where
  lt : ∀ v, v < 1944 → treeMap t v < 1944
  inv : ∀ p, p < 34 → sigOf sig (sigOf sig p) = p
  pts : ∀ v, v < 1944 → ptsOf (treeMap t v) = permMask (sigOf sig) (ptsOf v)

theorem tabHom_of_gen {t : Tr} {sig : List Nat} (h : GenOK t sig) : TabHom (treeMap t) :=
  tabHom_of_points _ (sigOf sig) h.lt
    (fun p p' hp hp' e => by
      have a := h.inv p hp
      have b := h.inv p' hp'
      rw [e] at a
      exact a.symm.trans b)
    h.pts pts_bound

/-- Kernel test for `GenOK.lt` and `GenOK.pts` on the rows `s .. s+n-1`. -/
def genRows (t : Tr) (sig : List Nat) (s n : Nat) : Bool :=
  (List.range' s n).all fun v =>
    force (treeMap t v) fun i => Nat.blt i 1944 && Nat.beq (ptsOf i) (permMask (sigOf sig) (ptsOf v))

def sigInv (sig : List Nat) : Bool :=
  (List.range 34).all fun p => Nat.beq (sigOf sig (sigOf sig p)) p

theorem genRows_spec {t : Tr} {sig : List Nat} {s n e : Nat} (he : s + n = e)
    (h : genRows t sig s n = true) :
    ∀ v, s ≤ v → v < e →
      treeMap t v < 1944 ∧ ptsOf (treeMap t v) = permMask (sigOf sig) (ptsOf v) := by
  intro v h1 h2
  have hv := List.all_eq_true.mp h v (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  rw [force_eq, Bool.and_eq_true] at hv
  exact ⟨by simpa [Nat.blt_eq] using hv.1, Nat.eq_of_beq_eq_true hv.2⟩

theorem range_append {P : Nat → Prop} {a b c : Nat} (h1 : ∀ v, a ≤ v → v < b → P v)
    (h2 : ∀ v, b ≤ v → v < c → P v) : ∀ v, a ≤ v → v < c → P v := by
  intro v ha hc
  by_cases hb : v < b
  · exact h1 v ha hb
  · exact h2 v (by omega) hc

theorem genOK_of {t : Tr} {sig : List Nat} (hi : sigInv sig = true)
    (hr : ∀ v, 0 ≤ v → v < 1944 →
      treeMap t v < 1944 ∧ ptsOf (treeMap t v) = permMask (sigOf sig) (ptsOf v)) : GenOK t sig where
  lt := fun v hv => (hr v (Nat.zero_le v) hv).1
  inv := fun p hp => Nat.eq_of_beq_eq_true (List.all_eq_true.mp hi p (List.mem_range.mpr hp))
  pts := fun v hv => (hr v (Nat.zero_le v) hv).2

/-- Apply a word of generators (given by a list of trees) to a catalogue index. -/
def genAt (gens : List (Tr × List Nat)) (g v : Nat) : Nat :=
  match gens[g]? with
  | some x => treeMap x.1 v
  | none => v

def wordMap (gen : Nat → Nat → Nat) : List Nat → Nat → Nat
  | [], v => v
  | g :: w, v => wordMap gen w (gen g v)

theorem tabHom_genAt {gens : List (Tr × List Nat)} (h : ∀ x ∈ gens, GenOK x.1 x.2) (g : Nat) :
    TabHom (genAt gens g) := by
  unfold genAt
  cases hg : gens[g]? with
  | none => exact tabHom_id
  | some x => exact tabHom_of_gen (h x (List.mem_of_getElem? hg))

theorem tabHom_word {gen : Nat → Nat → Nat} (hg : ∀ g, TabHom (gen g)) :
    ∀ w : List Nat, TabHom (wordMap gen w)
  | [] => tabHom_id
  | g :: w => by
    have h := tabHom_comp (hg g) (tabHom_word hg w)
    exact h

/-- Kernel test: the point map of a generator stays inside the chart and permutes the grid blocks. -/
def sigPt (sig : List Nat) : Bool :=
  ((List.range 34).all fun p => Nat.blt (sigOf sig p) 34) &&
    GRIDM.all fun g => GRIDM.any fun g' => Nat.beq g' (permMask (sigOf sig) g)

theorem ptSym_of_gen {t : Tr} {sig : List Nat} (h : GenOK t sig) (hp : sigPt sig = true) :
    PtSym (sigOf sig) := by
  unfold sigPt at hp
  rw [Bool.and_eq_true] at hp
  refine ⟨fun p hp' => ?_, fun p p' hp1 hp2 e => ?_, fun g hg => ?_⟩
  · have := List.all_eq_true.mp hp.1 p (List.mem_range.mpr hp')
    simpa [Nat.blt_eq] using this
  · have a := h.inv p hp1
    have b := h.inv p' hp2
    rw [e] at a
    exact a.symm.trans b
  · have := List.all_eq_true.mp hp.2 g hg
    obtain ⟨g', hg', he⟩ := List.any_eq_true.mp this
    rw [← Nat.eq_of_beq_eq_true he]
    exact hg'

theorem ptHom_of_gen {t : Tr} {sig : List Nat} (h : GenOK t sig) (hp : sigPt sig = true) :
    PtHom (treeMap t) :=
  ⟨tabHom_of_gen h, sigOf sig, ptSym_of_gen h hp, h.pts⟩

theorem ptHom_genAt {gens : List (Tr × List Nat)} (h : ∀ x ∈ gens, GenOK x.1 x.2)
    (hp : ∀ x ∈ gens, sigPt x.2 = true) (g : Nat) : PtHom (genAt gens g) := by
  unfold genAt
  cases hg : gens[g]? with
  | none => exact ptHom_id pts_bound
  | some x => exact ptHom_of_gen (h x (List.mem_of_getElem? hg)) (hp x (List.mem_of_getElem? hg))

theorem ptHom_word {gen : Nat → Nat → Nat} (hg : ∀ g, PtHom (gen g)) :
    ∀ w : List Nat, PtHom (wordMap gen w)
  | [] => ptHom_id pts_bound
  | g :: w => by
    have h := ptHom_comp (hg g) (ptHom_word hg w)
    exact h

/-- Rows disjoint from every row of the list. -/
def candOf : List Nat → Nat → Nat
  | [], b => b
  | r :: rs, b => force (Nat.land b (rowOf r).1) fun b' => candOf rs b'

theorem bits_candOf : ∀ (rows : List Nat) (b i : Nat),
    bits (candOf rows b) i ↔ bits b i ∧ ∀ r ∈ rows, bits (rowOf r).1 i
  | [], b, i => by simp [candOf]
  | r :: rs, b, i => by
      simp only [candOf, force_eq]
      rw [bits_candOf rs, and_bits]
      simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

/-- One certificate: the word carries `R` and `w` onto the `k`-th list of `R1`. -/
def certOK (gen : Nat → Nat → Nat) (R : List Nat) (R1 : List (List Nat)) (w : Nat)
    (word : List Nat) (k : Nat) : Bool :=
  match R1[k]? with
  | none => false
  | some T =>
    force (wordMap gen word w) fun w' =>
      T.all fun q' => Nat.beq q' w' || R.any fun q => Nat.beq (wordMap gen word q) q'

theorem certOK_spec {gen : Nat → Nat → Nat} {R : List Nat} {R1 : List (List Nat)} {w : Nat}
    {word : List Nat} {k : Nat} (h : certOK gen R R1 w word k = true) :
    ∃ R' ∈ R1, ∀ q' ∈ R', q' = wordMap gen word w ∨ ∃ q ∈ R, wordMap gen word q = q' := by
  unfold certOK at h
  cases hk : R1[k]? with
  | none => rw [hk] at h; exact absurd h Bool.false_ne_true
  | some T =>
    rw [hk] at h
    simp only [force_eq, List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at h
    refine ⟨T, List.mem_of_getElem? hk, fun q' hq' => ?_⟩
    rcases h q' hq' with h1 | ⟨q, hq, h2⟩
    · exact Or.inl (Nat.eq_of_beq_eq_true h1)
    · exact Or.inr ⟨q, hq, Nat.eq_of_beq_eq_true h2⟩

/-- Run through the set bits of `cand`, one certificate per bit. -/
def stepLoop (gen : Nat → Nat → Nat) (R : List Nat) (R1 : List (List Nat)) :
    Nat → Nat → List (List Nat × Nat) → Bool
  | 0, _, _ => false
  | f+1, cand, certs =>
    match cand with
    | 0 => true
    | c+1 =>
      match certs with
      | [] => false
      | ck :: rest =>
        force (hbit (c+1)) fun w =>
          certOK gen R R1 w ck.1 ck.2 &&
            force (Nat.xor (c+1) (Nat.land (c+1) (Nat.pow 2 w))) fun clr => stepLoop gen R R1 f clr rest

theorem stepLoop_spec (gen : Nat → Nat → Nat) (R : List Nat) (R1 : List (List Nat)) :
    ∀ (fuel cand : Nat) (certs : List (List Nat × Nat)), stepLoop gen R R1 fuel cand certs = true →
      ∀ w, bits cand w → ∃ word k, certOK gen R R1 w word k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro cand certs h
    rw [stepLoop] at h
    exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro cand certs h w hb
    cases cand with
    | zero => simp [bits] at hb
    | succ c =>
      cases certs with
      | nil =>
        rw [stepLoop] at h
        exact absurd h Bool.false_ne_true
      | cons ck rest =>
        simp only [stepLoop, force_eq, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        by_cases hw : w = hbit (c + 1)
        · rw [hw]; exact ⟨ck.1, ck.2, h1⟩
        · exact ih _ _ h2 w ((clr_bits _ _ _).mpr ⟨hb, hw⟩)

theorem step_of_loop {gen : Nat → Nat → Nat} (hg : ∀ g, PtHom (gen g)) {R : List Nat}
    {R1 : List (List Nat)} {certs : List (List Nat × Nat)}
    (h : stepLoop gen R R1 4000 (candOf R FULL) certs = true) :
    ∀ w, w < 1944 → (∀ q ∈ R, bits (rowOf q).1 w) →
      ∃ π : Nat → Nat, PtHom π ∧ ∃ R' ∈ R1, ∀ q' ∈ R', q' = π w ∨ ∃ q ∈ R, π q = q' := by
  intro w hw hd
  have hb : bits (candOf R FULL) w := (bits_candOf R FULL w).mpr ⟨(bits_FULL w).mpr hw, hd⟩
  obtain ⟨word, k, hc⟩ := stepLoop_spec gen R R1 _ _ _ h w hb
  exact ⟨wordMap gen word, ptHom_word hg word, certOK_spec hc⟩

/-- Assembling a statement over a list of stage representatives. -/
theorem stage_nil (P : List Nat → Prop) : ∀ R ∈ ([] : List (List Nat)), P R := by
  intro R hR; cases hR

theorem stage_cons {P : List Nat → Prop} {R : List Nat} {l : List (List Nat)} (h : P R)
    (hl : ∀ x ∈ l, P x) : ∀ x ∈ R :: l, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hl x hx

end C41
