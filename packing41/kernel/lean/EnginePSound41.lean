import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import EngineSound41
import EngineP41
import SingleBit41
/-
  EnginePSound41: soundness of the plan engine `refuteP`.  (Jasonodomjr2 / Claude.)

  A *completion* of a plan is a list of classes (finite sets of rows), one for every `cls` node on a
  branch of the plan ending in `del`: the rows of a class are pairwise disjoint, lie in `Q` and meet
  every row of the earlier classes of the completion exactly once; a flagged class lies entirely below
  the largest row of the class before it.  If `refuteP … = true`, then for every completion of the state
  the leaf function is `true` on a path which lists exactly the classes of the completion (each class as
  a list with the right elements and the right length).  This holds for every table, every branching
  rule and every amount of fuel.
-/
namespace C41
open Finset

/-- Completions of a plan inside `Q`; `m` is one more than the largest row of the class before. -/
def SolPlan (T : Tab) : Plan → (Nat → Prop) → Nat → List (Finset Nat) → Prop
  | .del, _, _, comp => comp = []
  | .alt p q, Q, m, comp => SolPlan T p Q m comp ∨ SolPlan T q Q m comp
  | .cls n flag next, Q, m, comp =>
      ∃ S comp', comp = S :: comp' ∧ S.card = n ∧ (∀ r ∈ S, Q r) ∧ Disj T S ∧
        (flag = true → ∀ r ∈ S, r + 1 < m) ∧
        SolPlan T next (fun i => Q i ∧ Meets T S i) (S.sup (· + 1)) comp'

theorem SolPlan.mono (T : Tab) : ∀ (plan : Plan) (Q Q' : Nat → Prop) (m m' : Nat) (comp : List (Finset Nat)),
    (∀ i, Q i → Q' i) → m ≤ m' → SolPlan T plan Q m comp → SolPlan T plan Q' m' comp
  | .del, _, _, _, _, _, _, _, h => h
  | .alt p q, Q, Q', m, m', comp, hQ, hm, h => by
      rcases h with h | h
      · exact Or.inl (SolPlan.mono T p Q Q' m m' comp hQ hm h)
      · exact Or.inr (SolPlan.mono T q Q Q' m m' comp hQ hm h)
  | .cls _ _ next, _, _, _, _, _, hQ, hm, ⟨S, comp', he, hc, hS, hd, hf, hr⟩ =>
      ⟨S, comp', he, hc, fun r hr' => hQ r (hS r hr'), hd,
        fun hfl r hr' => lt_of_lt_of_le (hf hfl r hr') hm,
        SolPlan.mono T next _ _ _ _ comp' (fun i hi => ⟨hQ i hi.1, hi.2⟩) le_rfl hr⟩

/-- The classes of a path segment, oldest first, with their lengths. -/
def segOf (ps : List (List Nat)) : List (Finset Nat × Nat) := ps.reverse.map fun l => (l.toFinset, l.length)

theorem bits_startCand (flag : Bool) (base cm r : Nat) (hb : bits base r) (hf : flag = true → r + 1 < cm) :
    bits (startCand flag base cm) r := by
  unfold startCand
  cases flag with
  | false => simpa using hb
  | true =>
    have h1 : r < cm - 1 := by have := hf rfl; omega
    show bits (Nat.land base (Nat.sub (Nat.pow 2 (Nat.sub cm 1)) 1)) r
    refine (and_bits _ _ _).mpr ⟨hb, ?_⟩
    show (2 ^ (cm - 1) - 1).testBit r = true
    rw [Nat.testBit_two_pow_sub_one]
    simpa using h1

theorem one_bit {c : Nat} (h : Nat.land (c + 1) c = 0) {i j : Nat} (hi : bits (c + 1) i) (hj : bits (c + 1) j) :
    i = j := by
  have hs : Single (c + 1) := ⟨Nat.succ_ne_zero c, by simpa using h⟩
  obtain ⟨p, hp⟩ := (single_iff _).mp hs
  unfold bits at hi hj
  rw [hp, Nat.testBit_two_pow] at hi hj
  have e1 : p = i := by simpa using hi
  have e2 : p = j := by simpa using hj
  omega

/-- **Soundness of the plan engine.** -/
theorem refuteP_sound (T : Tab) (pick : Nat → Nat) (leaf : List (List Nat) → Bool) :
    ∀ (fuel : Nat) (plan : Plan) (cand need base cm : Nat) (c0 : List Nat) (rest : List (List Nat)),
      refuteP T pick leaf fuel plan cand need base cm (c0 :: rest) = true →
      ∀ (S : Finset Nat) (comp : List (Finset Nat)),
        S.card = need → (∀ r ∈ S, bits cand r) → Disj T S →
        SolPlan T plan (fun i => bits base i ∧ Meets T S i) (max cm (S.sup (· + 1))) comp →
        ∃ (p0 : List Nat) (ps : List (List Nat)),
          leaf (ps ++ p0 :: rest) = true ∧ p0.toFinset = S ∪ c0.toFinset ∧ p0.length = c0.length + need ∧
          segOf ps = comp.map fun C => (C, C.card) := by
  intro fuel
  induction fuel with
  | zero =>
    intro plan cand need base cm c0 rest h
    rw [refuteP] at h
    exact absurd h Bool.false_ne_true
  | succ fuel ih =>
    intro plan cand need base cm c0 rest h S comp hc hS hd hsol
    cases need with
    | zero =>
      have hSe : S = ∅ := Finset.card_eq_zero.mp hc
      subst hSe
      cases plan with
      | del =>
        simp only [refuteP] at h
        have hcomp : comp = [] := hsol
        subst hcomp
        exact ⟨c0, [], by simpa using h, by simp, by simp, by simp [segOf]⟩
      | alt p q =>
        simp only [refuteP, Bool.and_eq_true] at h
        rcases hsol with hs | hs
        · exact ih p cand 0 base cm c0 rest h.1 ∅ comp hc hS hd hs
        · exact ih q cand 0 base cm c0 rest h.2 ∅ comp hc hS hd hs
      | cls n flag next =>
        simp only [refuteP, force_eq] at h
        obtain ⟨S', comp', he, hc', hS', hd', hf, hr⟩ := hsol
        subst he
        have hsol' : SolPlan T next (fun i => bits base i ∧ Meets T S' i) (max 0 (S'.sup (· + 1))) comp' :=
          SolPlan.mono T next _ _ _ _ comp' (fun i hi => ⟨hi.1.1, hi.2⟩) (le_max_right _ _) hr
        have hcand : ∀ r ∈ S', bits (startCand flag base cm) r := by
          intro r hr'
          refine bits_startCand flag base cm r (hS' r hr').1 ?_
          intro hfl
          have := hf hfl r hr'
          simpa using this
        obtain ⟨p0, ps, hl, hp0, hlen, hseg⟩ := ih next _ n base 0 [] (c0 :: rest) h S' comp' hc' hcand hd' hsol'
        refine ⟨c0, ps ++ [p0], ?_, by simp, by simp, ?_⟩
        · simpa using hl
        · have e1 : p0.toFinset = S' := by simpa using hp0
          have e2 : p0.length = S'.card := by rw [hc']; simpa using hlen
          simp only [segOf, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append, List.map_cons, e1, e2] at hseg ⊢
          rw [hseg]
    | succ need' =>
      cases cand with
      | zero =>
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨r, hr⟩ := hne
        have := hS r hr
        simp [bits] at this
      | succ c =>
        simp only [refuteP, force_eq] at h
        cases hcut : (Nat.blt 0 need' && Nat.beq (Nat.land (c + 1) c) 0) with
        | true =>
          exfalso
          simp only [Bool.and_eq_true] at hcut
          have h0 : Nat.land (c + 1) c = 0 := Nat.eq_of_beq_eq_true hcut.2
          have hn : 0 < need' := by simpa using hcut.1
          have h2 : 1 < S.card := by omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
          exact hab (one_bit h0 (hS a ha) (hS b hb))
        | false =>
          rw [hcut] at h
          simp only [Bool.cond_false, Bool.and_eq_true] at h
          obtain ⟨h1, h2⟩ := h
          by_cases hwS : pick (c + 1) ∈ S
          · -- the picked row belongs to the completion: first branch
            have h1' : refuteP T pick leaf fuel plan
                (Nat.land (Nat.xor (c + 1) (Nat.land (c + 1) (Nat.pow 2 (pick (c + 1))))) (T.row (pick (c + 1))).1)
                need' (Nat.land base (T.row (pick (c + 1))).2)
                (bif Nat.ble cm (pick (c + 1)) then Nat.succ (pick (c + 1)) else cm)
                ((pick (c + 1) :: c0) :: rest) = true := h1
            have hcm : cm ≤ (bif Nat.ble cm (pick (c + 1)) then Nat.succ (pick (c + 1)) else cm) ∧
                pick (c + 1) + 1 ≤ (bif Nat.ble cm (pick (c + 1)) then Nat.succ (pick (c + 1)) else cm) := by
              cases hb : Nat.ble cm (pick (c + 1)) with
              | true =>
                have : cm ≤ pick (c + 1) := Nat.le_of_ble_eq_true hb
                simp only [Bool.cond_true]
                omega
              | false =>
                have : ¬ cm ≤ pick (c + 1) := fun hle => by
                  rw [Nat.ble_eq_true_of_le hle] at hb
                  exact Bool.noConfusion hb
                simp only [Bool.cond_false]
                omega
            have hsol' : SolPlan T plan
                (fun i => bits (Nat.land base (T.row (pick (c + 1))).2) i ∧ Meets T (S.erase (pick (c + 1))) i)
                (max (bif Nat.ble cm (pick (c + 1)) then Nat.succ (pick (c + 1)) else cm)
                  ((S.erase (pick (c + 1))).sup (· + 1))) comp := by
              refine SolPlan.mono T plan _ _ _ _ comp ?_ ?_ hsol
              · intro i hi
                exact ⟨(and_bits _ _ _).mpr ⟨hi.1, hi.2 _ hwS⟩,
                  fun r hr => hi.2 r (Finset.mem_of_mem_erase hr)⟩
              · refine max_le (le_trans hcm.1 (le_max_left _ _)) (Finset.sup_le ?_)
                intro r hr
                by_cases hrw : r = pick (c + 1)
                · subst hrw
                  exact le_trans hcm.2 (le_max_left _ _)
                · exact le_trans (Finset.le_sup (f := (· + 1)) (Finset.mem_erase.mpr ⟨hrw, hr⟩)) (le_max_right _ _)
            obtain ⟨p0, ps, hl, hp0, hlen, hseg⟩ := ih plan _ need' _ _ (pick (c + 1) :: c0) rest h1'
              (S.erase (pick (c + 1))) comp
              (by rw [Finset.card_erase_of_mem hwS, hc]; rfl)
              (by
                intro r hr
                have hr' := Finset.mem_erase.mp hr
                exact (and_bits _ _ _).mpr
                  ⟨(clr_bits _ _ _).mpr ⟨hS r hr'.2, hr'.1⟩, hd _ hwS r hr'.2 (fun e => hr'.1 e.symm)⟩)
              (fun r hr r' hr' hne => hd r (Finset.mem_of_mem_erase hr) r' (Finset.mem_of_mem_erase hr') hne)
              hsol'
            refine ⟨p0, ps, hl, ?_, ?_, hseg⟩
            · rw [hp0]
              ext x
              simp only [Finset.mem_union, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
              constructor
              · rintro (⟨_, hx⟩ | rfl | hx)
                · exact Or.inl hx
                · exact Or.inl hwS
                · exact Or.inr hx
              · rintro (hx | hx)
                · by_cases hxw : x = pick (c + 1)
                  · exact Or.inr (Or.inl hxw)
                  · exact Or.inl ⟨hxw, hx⟩
                · exact Or.inr (Or.inr hx)
            · rw [hlen]; simp only [List.length_cons]; omega
          · -- the picked row is not used: second branch
            exact ih plan _ (need' + 1) base cm c0 rest h2 S comp hc
              (fun r hr => (clr_bits _ _ _).mpr ⟨hS r hr, fun e => hwS (e ▸ hr)⟩) hd hsol

end C41
