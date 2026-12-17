import ExtFinal41
/-
  EngineDSound41: soundness of the deleted-block engine `place`.  (Jasonodomjr2 / Claude.)

  `Placeable core slots classes budget` says that the deleted blocks of the slots can be added one after
  the other: for a slot `k` a 6-subset `T` of the 34 chart points, disjoint from the rows of class `k`,
  meeting every other row (grid rows included) in at most one point, disjoint from at least one row of
  `core` outside class `k`; the numbers of such disjoint rows add up to at most `budget`.
  If `place core slots classes budget = true` (and all rows carry their correct incidence masks), then
  nothing is placeable.
-/
namespace C41
open Finset

/-- The incidence masks of a row are correct (for the second mask only one direction is needed). -/
def RowOK (r : Row3) : Prop :=
  ∀ t, t < NX → (bits r.2.1 t ↔ extPts t &&& r.1 ≠ 0) ∧
    (bits r.2.2 t → ¬ (extPts t &&& r.1 = 0 ∨ Single (extPts t &&& r.1)))

theorem incAux_fst (pm t : Nat) : ∀ (l : List (Nat × Nat)) (h1 h2 : Nat),
    bits (incAux l pm h1 h2).1 t ↔ bits h1 t ∨ ∃ bp ∈ l, pm &&& bp.1 ≠ 0 ∧ bits bp.2 t
  | [], h1, h2 => by simp [incAux]
  | (b, p) :: l, h1, h2 => by
    rw [incAux]
    cases hz : Nat.beq (Nat.land pm b) 0 with
    | true =>
      simp only [Bool.cond_true]
      rw [incAux_fst pm t l h1 h2]
      have hz' : pm &&& b = 0 := Nat.eq_of_beq_eq_true hz
      constructor
      · rintro (h | ⟨bp, hbp, hg⟩)
        · exact Or.inl h
        · exact Or.inr ⟨bp, List.mem_cons_of_mem _ hbp, hg⟩
      · rintro (h | ⟨bp, hbp, hg⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hbp with rfl | hbp
          · exact absurd hz' hg.1
          · exact Or.inr ⟨bp, hbp, hg⟩
    | false =>
      simp only [Bool.cond_false, force_eq]
      rw [incAux_fst pm t l _ _, lor_bits]
      have hz' : pm &&& b ≠ 0 := Nat.ne_of_beq_eq_false hz
      constructor
      · rintro ((h | h) | ⟨bp, hbp, hg⟩)
        · exact Or.inl h
        · exact Or.inr ⟨(b, p), List.mem_cons_self, hz', h⟩
        · exact Or.inr ⟨bp, List.mem_cons_of_mem _ hbp, hg⟩
      · rintro (h | ⟨bp, hbp, hg⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hbp with rfl | hbp
          · exact Or.inl (Or.inr hg.2)
          · exact Or.inr ⟨bp, hbp, hg⟩

theorem incAux_snd (pm t : Nat) : ∀ (l : List (Nat × Nat)) (h1 h2 : Nat),
    bits (incAux l pm h1 h2).2 t →
      bits h2 t ∨ (bits h1 t ∧ ∃ bp ∈ l, pm &&& bp.1 ≠ 0 ∧ bits bp.2 t) ∨
      ∃ l1 bp l2, l = l1 ++ bp :: l2 ∧ (pm &&& bp.1 ≠ 0 ∧ bits bp.2 t) ∧
        ∃ bp' ∈ l2, pm &&& bp'.1 ≠ 0 ∧ bits bp'.2 t
  | [], h1, h2 => by
    intro h
    exact Or.inl (by simpa [incAux] using h)
  | (b, p) :: l, h1, h2 => by
    rw [incAux]
    cases hz : Nat.beq (Nat.land pm b) 0 with
    | true =>
      simp only [Bool.cond_true]
      intro h
      rcases incAux_snd pm t l h1 h2 h with h | ⟨h, bp, hbp, hg⟩ | ⟨l1, bp, l2, he, hg, hr⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h, bp, List.mem_cons_of_mem _ hbp, hg⟩)
      · exact Or.inr (Or.inr ⟨(b, p) :: l1, bp, l2, by rw [he]; rfl, hg, hr⟩)
    | false =>
      simp only [Bool.cond_false, force_eq]
      have hz' : pm &&& b ≠ 0 := Nat.ne_of_beq_eq_false hz
      intro h
      rcases incAux_snd pm t l _ _ h with h | ⟨h, bp, hbp, hg⟩ | ⟨l1, bp, l2, he, hg, hr⟩
      · rcases (lor_bits _ _ _).mp h with h | h
        · exact Or.inl h
        · have := (land_bits h1 p t).mp h
          exact Or.inr (Or.inl ⟨this.1, (b, p), List.mem_cons_self, hz', this.2⟩)
      · rcases (lor_bits _ _ _).mp h with h | h
        · exact Or.inr (Or.inl ⟨h, bp, List.mem_cons_of_mem _ hbp, hg⟩)
        · exact Or.inr (Or.inr ⟨[], (b, p), l, rfl, ⟨hz', h⟩, bp, hbp, hg⟩)
      · exact Or.inr (Or.inr ⟨(b, p) :: l1, bp, l2, by rw [he]; rfl, hg, hr⟩)

theorem xptl_mem {bp : Nat × Nat} (h : bp ∈ XPTL) : ∃ x, x < 34 ∧ bp.1 = 2 ^ x := by
  have : bp.1 ∈ XPTL.map Prod.fst := List.mem_map.mpr ⟨bp, h, rfl⟩
  rw [XPTL_fst] at this
  obtain ⟨x, hx, he⟩ := List.mem_map.mp this
  exact ⟨x, List.mem_range.mp hx, he.symm⟩

theorem xptl_get {x : Nat} (hx : x < 34) : ∃ bp ∈ XPTL, bp.1 = 2 ^ x := by
  have : 2 ^ x ∈ (List.range 34).map (fun x => 2 ^ x) := List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩
  rw [← XPTL_fst] at this
  obtain ⟨bp, hbp, he⟩ := List.mem_map.mp this
  exact ⟨bp, hbp, he⟩

theorem xptl_nodup : (XPTL.map Prod.fst).Nodup := by
  rw [XPTL_fst]
  exact List.Nodup.map (Nat.pow_right_injective (le_refl 2)) List.nodup_range

/-- The incidence masks computed by the engine are correct. -/
theorem row3_ok (pm : Nat) : RowOK (row3 pm) := by
  intro t ht
  obtain ⟨he, hx⟩ := xpt_spec t ht
  constructor
  · show bits (incAux XPTL pm 0 0).1 t ↔ extPts t &&& pm ≠ 0
    rw [incAux_fst]
    constructor
    · rintro (h | ⟨bp, hbp, hg1, hg2⟩)
      · exact absurd h (bits_zero t)
      · obtain ⟨x, _, hbx⟩ := xptl_mem hbp
        have h1 : bits pm x := (and_pow_ne_zero pm x).mp (hbx ▸ hg1)
        have h2 : bits (extPts t) x := (and_pow_ne_zero _ x).mp (hbx ▸ (hx bp hbp).mp hg2)
        exact ne_zero_of_bits ((land_bits _ _ x).mpr ⟨h2, h1⟩)
    · intro h
      obtain ⟨i, hi⟩ := exists_bits_of_ne_zero h
      have hi' := (land_bits _ _ i).mp hi
      obtain ⟨bp, hbp, hbx⟩ := xptl_get (bits_lt_of_lt he hi'.1)
      refine Or.inr ⟨bp, hbp, ?_, ?_⟩
      · rw [hbx]; exact (and_pow_ne_zero pm i).mpr hi'.2
      · refine (hx bp hbp).mpr ?_
        rw [hbx]; exact (and_pow_ne_zero _ i).mpr hi'.1
  · show bits (incAux XPTL pm 0 0).2 t → _
    intro h
    rcases incAux_snd pm t XPTL 0 0 h with h | ⟨h, _⟩ | ⟨l1, bp, l2, hl, ⟨hg1, hg2⟩, bp', hbp', hg1', hg2'⟩
    · exact absurd h (bits_zero t)
    · exact absurd h (bits_zero t)
    · have hbp : bp ∈ XPTL := by rw [hl]; simp
      have hbp'' : bp' ∈ XPTL := by rw [hl]; simp [hbp']
      obtain ⟨x, _, hbx⟩ := xptl_mem hbp
      obtain ⟨y, _, hby⟩ := xptl_mem hbp''
      have hne : x ≠ y := by
        rintro rfl
        have hnd := xptl_nodup
        rw [hl, List.map_append, List.map_cons] at hnd
        have h2 := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
        exact h2 (List.mem_map.mpr ⟨bp', hbp', by rw [hby, hbx]⟩)
      have hx1 : bits (extPts t &&& pm) x := (land_bits _ _ x).mpr
        ⟨(and_pow_ne_zero _ x).mp (hbx ▸ (hx bp hbp).mp hg2), (and_pow_ne_zero pm x).mp (hbx ▸ hg1)⟩
      have hy1 : bits (extPts t &&& pm) y := (land_bits _ _ y).mpr
        ⟨(and_pow_ne_zero _ y).mp (hby ▸ (hx bp' hbp'').mp hg2'), (and_pow_ne_zero pm y).mp (hby ▸ hg1')⟩
      intro hcon
      exact hne ((atMostOne_iff _).mp hcon x y hx1 hy1)

theorem rowK_eq {β : Type} (pm : Nat) (k : Row3 → β) : rowK pm k = k (row3 pm) := by
  unfold rowK row3
  simp only [force_eq]

theorem gridR_mem {r : Row3} (h : r ∈ GRIDR) : ∃ g ∈ GRIDM, r = (g, (incAux XPTL g 0 0).1, 0) := by
  rw [GRIDR_eq] at h
  obtain ⟨g, hg, he⟩ := List.mem_map.mp h
  exact ⟨g, hg, he.symm⟩

theorem gridR_ok {r : Row3} (h : r ∈ GRIDR) : RowOK r := by
  obtain ⟨g, _, rfl⟩ := gridR_mem h
  intro t ht
  exact ⟨(row3_ok g t ht).1, fun hb => absurd hb (bits_zero t)⟩

theorem gridR_of_gridM {g : Nat} (h : g ∈ GRIDM) : (g, (incAux XPTL g 0 0).1, 0) ∈ GRIDR := by
  rw [GRIDR_eq]
  exact List.mem_map.mpr ⟨g, h, rfl⟩

/-! ### membership in the lists built by the engine -/

theorem mem_ownOf : ∀ (classes : List (List Row3)) (k : Nat) (r : Row3),
    r ∈ ownOf classes k → ∃ c ∈ classes, r ∈ c
  | [], _, r, h => by simp [ownOf] at h
  | c :: _, 0, r, h => ⟨c, List.mem_cons_self, by simpa [ownOf] using h⟩
  | _ :: l, k+1, r, h => by
    obtain ⟨c, hc, hr⟩ := mem_ownOf l k r (by simpa [ownOf] using h)
    exact ⟨c, List.mem_cons_of_mem _ hc, hr⟩

theorem mem_othersOf : ∀ (classes : List (List Row3)) (i k : Nat) (r : Row3),
    r ∈ othersOf classes i k → r ∈ GRIDR ∨ ∃ c ∈ classes, r ∈ c
  | [], _, _, r, h => Or.inl (by simpa [othersOf] using h)
  | c :: l, i, k, r, h => by
    rw [othersOf] at h
    cases hb : Nat.beq i k with
    | true =>
      rw [hb] at h
      rcases mem_othersOf l _ k r (by simpa using h) with h | ⟨c', hc', hr⟩
      · exact Or.inl h
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hr⟩
    | false =>
      rw [hb] at h
      simp only [Bool.cond_false, List.mem_append] at h
      rcases h with h | h
      · exact Or.inr ⟨c, List.mem_cons_self, h⟩
      · rcases mem_othersOf l _ k r h with h | ⟨c', hc', hr⟩
        · exact Or.inl h
        · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hr⟩

theorem gridR_sub_others : ∀ (classes : List (List Row3)) (i k : Nat) (r : Row3),
    r ∈ GRIDR → r ∈ othersOf classes i k
  | [], _, _, r, h => by simpa [othersOf] using h
  | c :: l, i, k, r, h => by
    rw [othersOf]
    cases hb : Nat.beq i k with
    | true => simpa using gridR_sub_others l _ k r h
    | false =>
      simp only [Bool.cond_false, List.mem_append]
      exact Or.inr (gridR_sub_others l _ k r h)

theorem mem_addTo : ∀ (classes : List (List Row3)) (k : Nat) (r : Row3) (c : List Row3),
    c ∈ addTo classes k r → ∀ x ∈ c, x = r ∨ ∃ c' ∈ classes, x ∈ c'
  | [], 0, r, c, h, x, hx => by
    simp only [addTo, List.mem_singleton] at h
    subst h
    exact Or.inl (by simpa using hx)
  | [], k+1, r, c, h, x, hx => by
    simp only [addTo, List.mem_cons] at h
    rcases h with rfl | h
    · simp at hx
    · rcases mem_addTo [] k r c h x hx with h | ⟨c', hc', _⟩
      · exact Or.inl h
      · simp at hc'
  | c0 :: l, 0, r, c, h, x, hx => by
    simp only [addTo, List.mem_cons] at h
    rcases h with rfl | h
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr ⟨c0, List.mem_cons_self, hx⟩
    · exact Or.inr ⟨c, List.mem_cons_of_mem _ h, hx⟩
  | c0 :: l, k+1, r, c, h, x, hx => by
    simp only [addTo, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr ⟨c, List.mem_cons_self, hx⟩
    · rcases mem_addTo l k r c h x hx with h | ⟨c', hc', hx'⟩
      · exact Or.inl h
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hx'⟩

/-! ### the bit-parallel filter -/

theorem ownFold_bits (t : Nat) : ∀ (l : List Row3) (ok : Nat),
    bits (ownFold l ok) t ↔ bits ok t ∧ ∀ r ∈ l, ¬ bits r.2.1 t
  | [], ok => by simp [ownFold]
  | (q, h1, h2) :: l, ok => by
    simp only [ownFold, force_eq]
    rw [ownFold_bits t l, andNot_bits]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

theorem okFold_bits (t : Nat) : ∀ (l : List Row3) (ok : Nat),
    bits (okFold l ok) t ↔ bits ok t ∧ ∀ r ∈ l, ¬ bits r.2.2 t
  | [], ok => by simp [okFold]
  | (q, h1, h2) :: l, ok => by
    simp only [okFold, force_eq]
    rw [okFold_bits t l, andNot_bits]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- Counter invariant for the partial row `t`: entry number `j` (from 0) of the list says whether
    `t` misses at least `b + j + 1` of the rows seen so far; `M` is the number it misses. -/
def CntInv (t : Nat) : List Nat → Nat → Nat → Prop
  | [], _, _ => True
  | c :: cs, b, M => (bits c t ↔ b + 1 ≤ M) ∧ CntInv t cs (b + 1) M

theorem cntInv_replicate (t : Nat) : ∀ (n b : Nat), CntInv t (List.replicate n 0) b 0
  | 0, _ => trivial
  | n+1, b => ⟨⟨fun h => absurd h (bits_zero t), fun h => by omega⟩, cntInv_replicate t n (b + 1)⟩

theorem cntUpd_inv (t miss : Nat) : ∀ (cs : List Nat) (prev b M M' : Nat),
    (bits prev t ↔ b ≤ M) → CntInv t cs b M →
    ((M' = M ∧ ¬ bits miss t) ∨ (M' = M + 1 ∧ bits miss t)) → CntInv t (cntUpd miss prev cs) b M'
  | [], _, _, _, _, _, _, _ => trivial
  | c :: cs, prev, b, M, M', hp, ⟨hc, hcs⟩, hm => by
    simp only [cntUpd, force_eq]
    refine ⟨?_, cntUpd_inv t miss cs c (b + 1) M M' hc hcs hm⟩
    rw [lor_bits]
    have hl : bits (Nat.land prev miss) t ↔ bits prev t ∧ bits miss t := land_bits prev miss t
    rw [hl]
    rcases hm with ⟨rfl, hmiss⟩ | ⟨rfl, hmiss⟩
    · constructor
      · rintro (h | ⟨_, h⟩)
        · exact hc.mp h
        · exact absurd h hmiss
      · intro h; exact Or.inl (hc.mpr h)
    · constructor
      · rintro (h | ⟨h, _⟩)
        · have := hc.mp h; omega
        · have := hp.mp h; omega
      · intro h
        exact Or.inr ⟨hp.mpr (by omega), hmiss⟩

theorem cntUpd_length (miss : Nat) : ∀ (cs : List Nat) (prev : Nat), (cntUpd miss prev cs).length = cs.length
  | [], _ => rfl
  | c :: cs, prev => by simp only [cntUpd, force_eq, List.length_cons, cntUpd_length miss cs c]

theorem cntFold_length : ∀ (l : List Row3) (cs : List Nat), (cntFold l cs).length = cs.length
  | [], _ => rfl
  | (q, h1, h2) :: l, cs => by
    simp only [cntFold, force_eq]
    rw [cntFold_length l, cntUpd_length]

theorem cntFold_inv (t : Nat) (ht : t < NX) : ∀ (l : List Row3) (cs : List Nat) (M : Nat),
    (∀ r ∈ l, RowOK r) → CntInv t cs 0 M → CntInv t (cntFold l cs) 0 (missCount (extPts t) l M)
  | [], cs, M, _, h => by simpa [cntFold, missCount] using h
  | (q, h1, h2) :: l, cs, M, hr, h => by
    simp only [cntFold, force_eq]
    have hq : bits h1 t ↔ extPts t &&& q ≠ 0 := (hr (q, h1, h2) List.mem_cons_self t ht).1
    have hmiss : bits (Nat.xor XFULL (Nat.land XFULL h1)) t ↔ extPts t &&& q = 0 := by
      rw [andNot_bits, hq]
      constructor
      · intro h; exact not_not.mp h.2
      · intro h; exact ⟨(bits_XFULL t).mpr ht, not_not.mpr h⟩
    have hrest : ∀ r ∈ l, RowOK r := fun r hr' => hr r (List.mem_cons_of_mem _ hr')
    rw [missCount]
    cases hz : Nat.beq (Nat.land (extPts t) q) 0 with
    | true =>
      have hz' : extPts t &&& q = 0 := Nat.eq_of_beq_eq_true hz
      simp only [Bool.cond_true]
      refine cntFold_inv t ht l _ _ hrest (cntUpd_inv t _ cs XFULL 0 M (M + 1) ?_ h (Or.inr ⟨rfl, hmiss.mpr hz'⟩))
      exact ⟨fun _ => Nat.zero_le _, fun _ => (bits_XFULL t).mpr ht⟩
    | false =>
      have hz' : extPts t &&& q ≠ 0 := Nat.ne_of_beq_eq_false hz
      simp only [Bool.cond_false]
      refine cntFold_inv t ht l _ _ hrest (cntUpd_inv t _ cs XFULL 0 M M ?_ h (Or.inl ⟨rfl, fun hb => hz' (hmiss.mp hb)⟩))
      exact ⟨fun _ => Nat.zero_le _, fun _ => (bits_XFULL t).mpr ht⟩

theorem cntInv_last (t : Nat) : ∀ (cs : List Nat) (c b M : Nat), CntInv t (c :: cs) b M →
    (bits (lastOr c cs) t ↔ b + cs.length + 1 ≤ M)
  | [], c, b, M, h => by simpa [lastOr] using h.1
  | c' :: cs, c, b, M, h => by
    have := cntInv_last t cs c' (b + 1) M h.2
    simp only [lastOr, List.length_cons]
    rw [this]
    omega

theorem finalCand_bits (t ok c1 : Nat) (cs : List Nat) :
    bits (finalCand ok (c1 :: cs)) t ↔ (bits ok t ∧ bits c1 t) ∧ ¬ bits (lastOr c1 cs) t := by
  simp only [finalCand, force_eq]
  rw [andNot_bits]
  have : bits (Nat.land ok c1) t ↔ bits ok t ∧ bits c1 t := land_bits ok c1 t
  rw [this]

theorem candLoop_sound (K : Nat → Nat → Bool) (others : List Row3) : ∀ (fuel cand : Nat),
    candLoop K others fuel cand = true →
    ∀ t, bits cand t → K (extPts t) (missCount (extPts t) others 0) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro cand h
    rw [candLoop] at h
    exact absurd h Bool.false_ne_true
  | succ fuel ih =>
    intro cand h t ht
    cases cand with
    | zero => exact absurd ht (bits_zero t)
    | succ c =>
      simp only [candLoop, force_eq, Bool.and_eq_true] at h
      by_cases he : t = hbitX (c + 1)
      · rw [he]; exact h.1
      · exact ih _ h.2 t ((clr_bits _ _ _).mpr ⟨ht, he⟩)

/-! ### the specification and the soundness theorem -/

/-- The point set `T` has exactly six points (all among the 34 chart points). -/
def Card6 (T : Nat) : Prop := ((Finset.range 34).filter (fun i => T.testBit i = true)).card = 6

def Placeable (core : List (List Row3)) : List Nat → List (List Row3) → Nat → Prop
  | [], _, _ => True
  | k :: slots, classes, budget =>
      ∃ T : Nat, (∀ i, bits T i → i < 34) ∧ Card6 T ∧
        (∀ r ∈ ownOf classes k, T &&& r.1 = 0) ∧
        (∀ r ∈ othersOf classes 0 k, T &&& r.1 = 0 ∨ Single (T &&& r.1)) ∧
        1 ≤ missCount T (othersOf core 0 k) 0 ∧
        missCount T (othersOf core 0 k) 0 ≤ budget ∧
        Placeable core slots (addTo classes k (row3 T)) (budget - missCount T (othersOf core 0 k) 0)

theorem placeable_len (core : List (List Row3)) : ∀ (slots : List Nat) (classes : List (List Row3))
    (budget : Nat), Placeable core slots classes budget → slots.length ≤ budget
  | [], _, _, _ => Nat.zero_le _
  | _ :: slots, _, budget, ⟨_, _, _, _, _, h1, h2, hr⟩ => by
    have := placeable_len core slots _ _ hr
    simp only [List.length_cons]
    omega

/-- **Soundness of the deleted-block engine.** -/
theorem place_sound (core : List (List Row3)) (hcore : ∀ c ∈ core, ∀ r ∈ c, RowOK r) :
    ∀ (slots : List Nat) (classes : List (List Row3)) (budget : Nat),
      (∀ c ∈ classes, ∀ r ∈ c, RowOK r) → place core slots classes budget = true →
      ¬ Placeable core slots classes budget
  | [], classes, budget, _, h, _ => by simp [place] at h
  | k :: slots, classes, budget, hcl, h, ⟨T, hTb, hT6, hown, hoth, hm1, hm2, hrest⟩ => by
    have hlen := placeable_len core slots _ _ hrest
    obtain ⟨here, hhere⟩ : ∃ here, Nat.sub budget slots.length = here + 1 :=
      ⟨budget - slots.length - 1, by show budget - slots.length = _; omega⟩
    simp only [place, hhere, force_eq] at h
    have hgrid : ∀ g ∈ GRIDM, T &&& g = 0 ∨ Single (T &&& g) := fun g hg =>
      hoth _ (gridR_sub_others classes 0 k _ (gridR_of_gridM hg))
    obtain ⟨t, ht, hte⟩ := ext_complete T hTb hT6 hgrid
    have hrow_oth : ∀ r ∈ othersOf classes 0 k, RowOK r := by
      intro r hr
      rcases mem_othersOf classes 0 k r hr with hr | ⟨c, hc, hr⟩
      · exact gridR_ok hr
      · exact hcl c hc r hr
    have hrow_core : ∀ r ∈ othersOf core 0 k, RowOK r := by
      intro r hr
      rcases mem_othersOf core 0 k r hr with hr | ⟨c, hc, hr⟩
      · exact gridR_ok hr
      · exact hcore c hc r hr
    -- `t` passes the filter
    have hok : bits (okFold (othersOf classes 0 k) (ownFold (ownOf classes k) XFULL)) t := by
      rw [okFold_bits, ownFold_bits]
      refine ⟨⟨(bits_XFULL t).mpr ht, ?_⟩, ?_⟩
      · intro r hr hb
        obtain ⟨c, hc, hrc⟩ := mem_ownOf classes k r hr
        have := ((hcl c hc r hrc) t ht).1.mp hb
        rw [hte] at this
        exact this (hown r hr)
      · intro r hr hb
        have := ((hrow_oth r hr) t ht).2 hb
        rw [hte] at this
        exact this (hoth r hr)
    have hinv : CntInv t (cntFold (othersOf core 0 k) (List.replicate (here + 2) 0)) 0
        (missCount T (othersOf core 0 k) 0) := by
      have := cntFold_inv t ht (othersOf core 0 k) (List.replicate (here + 2) 0) 0 hrow_core
        (cntInv_replicate t (here + 2) 0)
      rw [hte] at this
      exact this
    have hlen2 : (cntFold (othersOf core 0 k) (List.replicate (here + 2) 0)).length = here + 2 := by
      rw [cntFold_length, List.length_replicate]
    have hcand : bits (finalCand (okFold (othersOf classes 0 k) (ownFold (ownOf classes k) XFULL))
        (cntFold (othersOf core 0 k) (List.replicate (here + 2) 0))) t := by
      generalize cntFold (othersOf core 0 k) (List.replicate (here + 2) 0) = cs at hinv hlen2
      cases cs with
      | nil => simp at hlen2
      | cons c1 rest =>
        have hrl : rest.length = here + 1 := by simpa using hlen2
        rw [finalCand_bits]
        refine ⟨⟨hok, hinv.1.mpr (by omega)⟩, ?_⟩
        rw [cntInv_last t rest c1 0 _ hinv, hrl]
        have hsub : budget - slots.length = here + 1 := hhere
        omega
    have hK := candLoop_sound _ _ _ _ h t hcand
    rw [hte, rowK_eq] at hK
    refine place_sound core hcore slots _ _ ?_ hK hrest
    intro c hc r hr
    rcases mem_addTo classes k (row3 T) c hc r hr with rfl | ⟨c', hc', hr'⟩
    · exact row3_ok T
    · exact hcl c' hc' r hr'

end C41
