import Terminal24

/- Jasonodomjr2 with ChatGPT. Soundness of the terminal matching test. -/
namespace Packing43.Seeds
open Finset

theorem noAgreement_iff (w v : Tail) : noAgreement w v = true ↔ overlap w v = 0 := by
  have iff : overlap w v = 0 ↔ ∀ i, w i ≠ v i := by
    unfold overlap
    simp [filter_eq_empty_iff]
  rw [iff]
  simp only [noAgreement,Bool.and_eq_true,bne_iff_ne,Ne,Fin.val_inj]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ i
    fin_cases i <;> assumption
  · exact fun h => ⟨⟨⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩,h 4⟩,h 5⟩

private theorem nodupFromCard (L : List Tail) (h : L.toFinset.card = L.length) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons w ws ih =>
    rw [List.toFinset_cons,List.length_cons] at h
    have no : w ∉ ws.toFinset := by
      intro yes
      rw [insert_eq_of_mem yes] at h
      have := ws.toFinset_card_le
      omega
    rw [card_insert_of_notMem no] at h
    exact List.nodup_cons.mpr ⟨fun h => no (List.mem_toFinset.mpr h),ih (by omega)⟩


theorem greedyPairs_ok (n : ℕ) (L : List Tail) (X : Finset Tail) (nd : L.Nodup)
    (cover : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → overlap u v ≠ 0 → u ∈ X ∨ v ∈ X) :
    greedyPairs n L ≤ X.card := by
  induction n generalizing L X with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases L with
    | nil => exact Nat.zero_le _
    | cons w ws =>
      obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
      rw [greedyPairs]
      split
      · next z pick =>
        have yes := List.mem_of_find?_eq_some pick
        have ne : w ≠ z := fun eq => fresh (eq ▸ yes)
        have hit : overlap w z ≠ 0 := by
          have t := List.find?_some pick
          simpa [← noAgreement_iff] using t
        let R := ws.filter fun u => encode u != encode z
        have sel : ∃ r ∈ X, r ∉ R := by
          rcases cover w List.mem_cons_self z (List.mem_cons_of_mem _ yes) ne hit with hw|hz
          · exact ⟨w,hw,fun h => fresh (List.mem_filter.mp h).1⟩
          · exact ⟨z,hz,by simp [R]⟩
        obtain ⟨r,rx,rr⟩ := sel
        have bound : greedyPairs n R ≤ (X.erase r).card := by
          refine ih R (X.erase r) (distinct.filter _) ?_
          intro u hu v hv uv d
          have left := List.mem_cons_of_mem w (List.mem_filter.mp hu).1
          have right := List.mem_cons_of_mem w (List.mem_filter.mp hv).1
          exact (cover u left v right uv d).imp
            (fun h => mem_erase.mpr ⟨fun e => rr (e ▸ hu),h⟩)
            (fun h => mem_erase.mpr ⟨fun e => rr (e ▸ hv),h⟩)
        change 1 + greedyPairs n R ≤ X.card
        have := card_erase_add_one rx
        omega
      · refine ih ws X distinct ?_
        exact fun u hu v hv => cover u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)


theorem pairPrice_ok (U : List Tail) (nd : U.Nodup) (g : Tail → Fin 6)
    (group : ∀ w ∈ U.toFinset, ∀ v ∈ U.toFinset, w ≠ v → g w = g v → overlap w v = 0)
    (w : Tail) (hw : w ∈ U.toFinset) :
    pairPrice U w + ((U.toFinset.filter fun v => g w = g v).card - 1) ≤
      (U.toFinset.filter fun v => overlap w v = 0).card := by
  let N := U.toFinset.filter fun v => overlap w v = 0
  let C := U.toFinset.filter fun v => g w = g v
  have sub : C.erase w ⊆ N := by
    intro v hv
    obtain ⟨ne,h⟩ := mem_erase.mp hv
    obtain ⟨vu,eq⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨vu,group w hw v vu (Ne.symm ne) eq⟩
  have cost : pairPrice U w ≤ (N \ C.erase w).card := by
    refine greedyPairs_ok _ _ _ (nd.filter _) ?_
    intro u hu v hv ne hit
    obtain ⟨hu,wu⟩ := List.mem_filter.mp hu
    obtain ⟨hv,wv⟩ := List.mem_filter.mp hv
    have us := List.mem_toFinset.mpr hu
    have vs := List.mem_toFinset.mpr hv
    by_cases x : g w = g u
    · refine .inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨vs,(noAgreement_iff w v).mp wv⟩,?_⟩)
      intro h
      exact hit (group u us v vs ne (x.symm.trans (mem_filter.mp (mem_erase.mp h).2).2))
    · exact .inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨us,(noAgreement_iff w u).mp wu⟩,
        fun h => x (mem_filter.mp (mem_erase.mp h).2).2⟩)
  have eq := card_sdiff_add_card_eq_card sub
  rw [card_erase_of_mem (show w ∈ C from mem_filter.mpr ⟨hw,rfl⟩)] at eq
  exact (Nat.add_le_add_right cost _).trans eq.le


theorem terminalSound (U : List Tail) (ok : terminalOK U = true) {D T : Finset Tail}
    (h : SeedSix24 D T) (eq : D ∪ T = U.toFinset) : False := by
  simp only [terminalOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  have nd := nodupFromCard U (by
    rw [←eq,card_union_of_disjoint h.separate,h.seedSize,h.restSize,ok.1])
  obtain ⟨g,group,budget⟩ := h.budget
  rw [eq] at group budget
  have lb := sum_le_sum (pairPrice_ok U nd g group)
  rw [sum_add_distrib,List.sum_toFinset (pairPrice U) nd] at lb
  unfold misses24 at budget
  omega

#print axioms terminalSound
end Packing43.Seeds

