import Mathlib.Data.Multiset.Dedup
import CfgPlace41
import PlanOK41
import JoinD41
import T5Chart41
/-
  NoCoreChart41: a configuration whose first class is a classified third class and whose other four
  classes are in the order of the plan cannot exist.  (Jasonodomjr2 / Claude.)

  Input: the classification of the third class `rows` (`classify L plan rows = true`), the deleted-block
  check of every listed core (`DelAll L`), and the plan test for the sizes of the configuration.
-/
namespace C41
open Finset

/-- No catalogue row meets itself in exactly one point (kernel computation over the table). -/
theorem noSelf2_check :
    (List.range 1944).all (fun v => !((rowOf v).2.testBit v)) = true := by decide +kernel

theorem noSelf2 (v : Nat) (hv : v < 1944) : ¬ Single (ptsOf v) := by
  have h := List.all_eq_true.mp noSelf2_check v (List.mem_range.mpr hv)
  intro hs
  have hb : bits (rowOf v).2 v := (table_spec v v hv hv).2.mpr (by rw [Nat.and_self]; exact hs)
  unfold bits at hb
  rw [hb] at h
  exact Bool.false_ne_true h

theorem eqRow_eq : ∀ a b : List Nat, eqRow a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqRow] at h
  | _ :: _, [], h => by simp [eqRow] at h
  | a :: l, b :: m, h => by
    simp only [eqRow, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqRow_eq l m h.2]

theorem eqPath_eq : ∀ a b : List (List Nat), eqPath a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqPath] at h
  | _ :: _, [], h => by simp [eqPath] at h
  | a :: l, b :: m, h => by
    simp only [eqPath, Bool.and_eq_true] at h
    rw [eqRow_eq a b h.1, eqPath_eq l m h.2]

theorem inList_mem {L : List (List (List Nat))} {p : List (List Nat)} (h : inList L p = true) : p ∈ L := by
  unfold inList at h
  obtain ⟨q, hq, he⟩ := List.any_eq_true.mp h
  rw [← eqPath_eq q p he]
  exact hq

theorem chain_of (T : Tab) : ∀ (l : List (Finset Nat)) (Q : Nat → Prop) (prev m : Nat),
    (∀ S ∈ l, Disj T S ∧ (∀ r ∈ S, Q r)) →
    l.Pairwise (fun S S' => (∀ r ∈ S', Meets T S r) ∧
      (S'.card = S.card → ∀ r ∈ S', r + 1 < S.sup (· + 1))) →
    (∀ S ∈ l, S.card = prev → ∀ r ∈ S, r + 1 < m) →
    ChainOK T Q prev m l
  | [], _, _, _, _, _, _ => trivial
  | S :: rest, Q, prev, m, h1, h2, h3 => by
    have hp := List.pairwise_cons.mp h2
    refine ⟨(h1 S List.mem_cons_self).2, (h1 S List.mem_cons_self).1, h3 S List.mem_cons_self, ?_⟩
    refine chain_of T rest _ _ _ ?_ hp.2 ?_
    · intro S' hS'
      exact ⟨(h1 S' (List.mem_cons_of_mem _ hS')).1,
        fun r hr => ⟨(h1 S' (List.mem_cons_of_mem _ hS')).2 r hr, (hp.1 S' hS').1 r hr⟩⟩
    · intro S' hS' hcard r hr
      exact (hp.1 S' hS').2 hcard r hr

theorem forall₂_of_map_eq : ∀ (rl : List (List Nat)) (comp : List (Finset Nat)),
    (rl.map fun l => (l.toFinset, l.length)) = comp.map (fun C => (C, C.card)) →
    List.Forall₂ (fun l C => l.toFinset = C ∧ l.length = C.card) rl comp
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | l :: rl, C :: comp, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    exact List.Forall₂.cons ⟨h.1.1, h.1.2⟩ (forall₂_of_map_eq rl comp h.2)

theorem classesOf_snoc (ps : List (List Nat)) (p0 : List Nat) :
    classesOf (ps ++ [p0]) = clsOf p0 :: ps.reverse.map clsOf := by
  simp [classesOf, List.map_reverse]

theorem nodup_of_card {l : List Nat} {S : Finset Nat} (h1 : l.toFinset = S) (h2 : l.length = S.card) :
    l.Nodup := by
  have : (l : Multiset Nat).toFinset.card = Multiset.card (l : Multiset Nat) := by
    rw [Multiset.coe_card]
    exact (congrArg Finset.card h1).trans h2.symm
  exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp this)

theorem filt_pos (S : Finset Nat) (l : List (Finset Nat)) (h : S.card ≠ 0) :
    List.filter ((fun s => s != 0) ∘ Finset.card) (S :: l) =
      S :: List.filter ((fun s => s != 0) ∘ Finset.card) l :=
  List.filter_cons_of_pos (by simpa using h)

theorem filt_zero (S : Finset Nat) (l : List (Finset Nat)) (h : S.card = 0) :
    List.filter ((fun s => s != 0) ∘ Finset.card) (S :: l) =
      List.filter ((fun s => s != 0) ∘ Finset.card) l :=
  List.filter_cons_of_neg (by simp [h])

/-- **The chart theorem for one classified third class.** -/
theorem sorted_false (plan : Plan) (rows : List Nat) (L : List (List (List Nat)))
    (hcl : classify L plan rows = true) (hdl : DelAll L)
    (c : Cfg) (hc : CfgOK c) (hroot : c.R 0 = rows.toFinset) (hnd : rows.Nodup)
    (hplan : planOK plan 0 ([(c.R 1).card, (c.R 2).card, (c.R 3).card, (c.R 4).card].filter
      (fun s => s != 0)) = true)
    (hsort : ∀ i j : Fin 5, 0 < i → i < j → (c.R j).card ≤ (c.R i).card ∧
      ((c.R j).card = (c.R i).card → (c.R j).sup (· + 1) ≤ (c.R i).sup (· + 1))) : False := by
  have hrows_mem : ∀ q ∈ rows, q ∈ c.R 0 := fun q hq => by rw [hroot]; exact List.mem_toFinset.mpr hq
  have hrows_lt : ∀ q ∈ rows, q < 1944 := fun q hq => hc.lt 0 q (hrows_mem q hq)
  have F1 : ∀ j : Fin 5, j ≠ 0 → ∀ r ∈ c.R j, bits (baseOf rows FULL) r := by
    intro j hj r hr
    rw [bits_baseOf]
    refine ⟨(bits_FULL r).mpr (hc.lt j r hr), fun q hq => ?_⟩
    exact (table_spec r q (hc.lt j r hr) (hrows_lt q hq)).2.mpr (hc.meet j 0 hj r hr q (hrows_mem q hq))
  have F2 : ∀ i j : Fin 5, i ≠ j → ∀ r ∈ c.R j, Meets tab (c.R i) r := by
    intro i j hij r hr r' hr'
    exact (table_spec r r' (hc.lt j r hr) (hc.lt i r' hr')).2.mpr (hc.meet j i (Ne.symm hij) r hr r' hr')
  have F3 : ∀ j : Fin 5, Disj tab (c.R j) := by
    intro j r hr r' hr' hne
    exact (table_spec r' r (hc.lt j r' hr') (hc.lt j r hr)).1.mpr (hc.disj j r' hr' r hr (Ne.symm hne))
  have Fdisj : ∀ i j : Fin 5, i ≠ j → ∀ r ∈ c.R i, r ∉ c.R j := by
    intro i j hij r hr hr'
    have := hc.meet i j hij r hr r hr'
    rw [Nat.and_self] at this
    exact noSelf2 r (hc.lt i r hr) this
  have F4 : ∀ i j : Fin 5, 0 < i → i < j → (c.R j).card = (c.R i).card →
      ∀ r ∈ c.R j, r + 1 < (c.R i).sup (· + 1) := by
    intro i j hi hij hcard r hr
    have hle := (hsort i j hi hij).2 hcard
    have hjne : (c.R j).Nonempty := ⟨r, hr⟩
    have hine : (c.R i).Nonempty := by
      rw [← Finset.card_pos, ← hcard]; exact Finset.card_pos.mpr hjne
    obtain ⟨x, hx, hxs⟩ := Finset.exists_mem_eq_sup (c.R j) hjne (· + 1)
    obtain ⟨y, hy, hys⟩ := Finset.exists_mem_eq_sup (c.R i) hine (· + 1)
    have hr1 : r + 1 ≤ (c.R j).sup (· + 1) := Finset.le_sup (f := (· + 1)) hr
    have hxy : x ≠ y := fun e => Fdisj i j (ne_of_lt hij) y hy (e ▸ hx)
    have hxs' : (c.R j).sup (· + 1) = x + 1 := hxs
    have hys' : (c.R i).sup (· + 1) = y + 1 := hys
    rw [hxs'] at hle hr1
    rw [hys'] at hle ⊢
    omega
  -- the completion
  obtain ⟨comp, hcomp⟩ : ∃ comp, comp = [c.R 1, c.R 2, c.R 3, c.R 4].filter
      ((fun s => s != 0) ∘ Finset.card) := ⟨_, rfl⟩
  have hcompmap : comp.map Finset.card =
      [(c.R 1).card, (c.R 2).card, (c.R 3).card, (c.R 4).card].filter (fun s => s != 0) := by
    rw [hcomp]
    exact (List.filter_map (f := Finset.card) (p := fun s => s != 0)
      (l := [c.R 1, c.R 2, c.R 3, c.R 4])).symm
  have hpw : [c.R 1, c.R 2, c.R 3, c.R 4].Pairwise (fun S S' => (∀ r ∈ S', Meets tab S r) ∧
      (S'.card = S.card → ∀ r ∈ S', r + 1 < S.sup (· + 1))) := by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons ?_ List.Pairwise.nil)))
    · intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · exact ⟨F2 1 2 (by decide), F4 1 2 (by decide) (by decide)⟩
      · exact ⟨F2 1 3 (by decide), F4 1 3 (by decide) (by decide)⟩
      · exact ⟨F2 1 4 (by decide), F4 1 4 (by decide) (by decide)⟩
    · intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · exact ⟨F2 2 3 (by decide), F4 2 3 (by decide) (by decide)⟩
      · exact ⟨F2 2 4 (by decide), F4 2 4 (by decide) (by decide)⟩
    · intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      subst hS
      exact ⟨F2 3 4 (by decide), F4 3 4 (by decide) (by decide)⟩
    · intro S hS
      simp at hS
  have hchain : ChainOK tab (fun i => bits (baseOf rows FULL) i ∧ Meets tab ∅ i) 0
      (max 0 ((∅ : Finset Nat).sup (· + 1))) comp := by
    rw [hcomp]
    refine chain_of tab _ _ 0 _ ?_ (hpw.filter _) ?_
    · intro S hS
      have hS' := (List.mem_filter.mp hS).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
      have hM : ∀ r : Nat, Meets tab ∅ r := fun r q hq => absurd hq (Finset.notMem_empty q)
      rcases hS' with rfl | rfl | rfl | rfl
      · exact ⟨F3 1, fun r hr => ⟨F1 1 (by decide) r hr, hM r⟩⟩
      · exact ⟨F3 2, fun r hr => ⟨F1 2 (by decide) r hr, hM r⟩⟩
      · exact ⟨F3 3, fun r hr => ⟨F1 3 (by decide) r hr, hM r⟩⟩
      · exact ⟨F3 4, fun r hr => ⟨F1 4 (by decide) r hr, hM r⟩⟩
    · intro S hS hcard
      have := (List.mem_filter.mp hS).2
      simp [hcard] at this
  have hsol : SolPlan tab plan (fun i => bits (baseOf rows FULL) i ∧ Meets tab ∅ i)
      (max 0 ((∅ : Finset Nat).sup (· + 1))) comp :=
    solPlan_of tab plan 0 comp _ _ (by rw [hcompmap]; exact hplan) hchain
  have hcl' : refuteP tab hbit (inList L) 100000 plan 0 0 (baseOf rows FULL) 0 [rows] = true := by
    unfold classify at hcl
    simpa only [force_eq] using hcl
  obtain ⟨p0, ps, hleaf, hp0, hlen, hseg⟩ := refuteP_sound tab hbit (inList L) 100000 plan 0 0
    (baseOf rows FULL) 0 rows [] hcl' ∅ comp rfl
    (fun r hr => absurd hr (Finset.notMem_empty r)) (fun r hr => absurd hr (Finset.notMem_empty r)) hsol
  have hmem : ps ++ [p0] ∈ L := inList_mem hleaf
  have hd : delCheck (ps ++ [p0]) = true := hdl _ hmem
  have hno := delCheck_sound hd
  have e0 : p0.toFinset = c.R 0 := by rw [hp0, Finset.empty_union, hroot]
  have len0 : p0.length = (c.R 0).card := by
    rw [hlen, hroot, List.toFinset_card_of_nodup hnd]; rfl
  have hF := forall₂_of_map_eq ps.reverse comp hseg
  have s12 := (hsort 1 2 (by decide) (by decide)).1
  have s23 := (hsort 2 3 (by decide) (by decide)).1
  have s34 := (hsort 3 4 (by decide) (by decide)).1
  obtain ⟨L1, L2, L3, L4, hpad, hl1, hl2, hl3, hl4⟩ : ∃ L1 L2 L3 L4 : List Nat,
      pad5 (classesOf (ps ++ [p0])) = [clsOf p0, clsOf L1, clsOf L2, clsOf L3, clsOf L4] ∧
      (L1.toFinset = c.R 1 ∧ L1.length = (c.R 1).card) ∧
      (L2.toFinset = c.R 2 ∧ L2.length = (c.R 2).card) ∧
      (L3.toFinset = c.R 3 ∧ L3.length = (c.R 3).card) ∧
      (L4.toFinset = c.R 4 ∧ L4.length = (c.R 4).card) := by
    rw [classesOf_snoc]
    generalize ps.reverse = rl at hF
    have emp : ∀ j : Fin 5, (c.R j).card = 0 →
        ([] : List Nat).toFinset = c.R j ∧ ([] : List Nat).length = (c.R j).card := by
      intro j hj
      exact ⟨by rw [Finset.card_eq_zero.mp hj]; rfl, by rw [hj]; rfl⟩
    by_cases h1 : (c.R 1).card = 0
    · have h2 : (c.R 2).card = 0 := by omega
      have h3 : (c.R 3).card = 0 := by omega
      have h4 : (c.R 4).card = 0 := by omega
      have hc0 : comp = [] := by
        rw [hcomp, filt_zero _ _ h1, filt_zero _ _ h2, filt_zero _ _ h3, filt_zero _ _ h4]; rfl
      rw [hc0] at hF
      cases hF
      exact ⟨[], [], [], [], rfl, emp 1 h1, emp 2 h2, emp 3 h3, emp 4 h4⟩
    · by_cases h2 : (c.R 2).card = 0
      · have h3 : (c.R 3).card = 0 := by omega
        have h4 : (c.R 4).card = 0 := by omega
        have hc0 : comp = [c.R 1] := by
          rw [hcomp, filt_pos _ _ h1, filt_zero _ _ h2, filt_zero _ _ h3, filt_zero _ _ h4]; rfl
        rw [hc0] at hF
        cases hF with
        | cons ha hF =>
          cases hF
          exact ⟨_, [], [], [], rfl, ha, emp 2 h2, emp 3 h3, emp 4 h4⟩
      · by_cases h3 : (c.R 3).card = 0
        · have h4 : (c.R 4).card = 0 := by omega
          have hc0 : comp = [c.R 1, c.R 2] := by
            rw [hcomp, filt_pos _ _ h1, filt_pos _ _ h2, filt_zero _ _ h3, filt_zero _ _ h4]; rfl
          rw [hc0] at hF
          cases hF with
          | cons ha hF =>
            cases hF with
            | cons hb hF =>
              cases hF
              exact ⟨_, _, [], [], rfl, ha, hb, emp 3 h3, emp 4 h4⟩
        · by_cases h4 : (c.R 4).card = 0
          · have hc0 : comp = [c.R 1, c.R 2, c.R 3] := by
              rw [hcomp, filt_pos _ _ h1, filt_pos _ _ h2, filt_pos _ _ h3, filt_zero _ _ h4]; rfl
            rw [hc0] at hF
            cases hF with
            | cons ha hF =>
              cases hF with
              | cons hb hF =>
                cases hF with
                | cons hcc hF =>
                  cases hF
                  exact ⟨_, _, _, [], rfl, ha, hb, hcc, emp 4 h4⟩
          · have hc0 : comp = [c.R 1, c.R 2, c.R 3, c.R 4] := by
              rw [hcomp, filt_pos _ _ h1, filt_pos _ _ h2, filt_pos _ _ h3, filt_pos _ _ h4]; rfl
            rw [hc0] at hF
            cases hF with
            | cons ha hF =>
              cases hF with
              | cons hb hF =>
                cases hF with
                | cons hcc hF =>
                  cases hF with
                  | cons hdd hF =>
                    cases hF
                    exact ⟨_, _, _, _, rfl, ha, hb, hcc, hdd⟩
  rw [hpad] at hno
  exact explicit_false c hc p0 L1 L2 L3 L4 e0 (nodup_of_card e0 len0)
    hl1.1 (nodup_of_card hl1.1 hl1.2) hl2.1 (nodup_of_card hl2.1 hl2.2)
    hl3.1 (nodup_of_card hl3.1 hl3.2) hl4.1 (nodup_of_card hl4.1 hl4.2) hno

end C41
