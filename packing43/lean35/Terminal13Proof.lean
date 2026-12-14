import Terminal13
import Terminal24Proof

/- Jasonodomjr2 with ChatGPT.
   An independent triple inside a neighborhood would provide three
   pairwise deranged tails. If none exists at most two neighbors
   can have the first symbol of this row. -/
namespace Packing43.Seeds
open Finset
private theorem nodupFromCard13 (L : List Tail) (h : L.toFinset.card = L.length) : L.Nodup := by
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

theorem noTriple13 (V : List Tail) (none : tripleExists V = false)
    (M : Finset Tail) (sub : ∀ v ∈ M, v ∈ V)
    (pair : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → overlap u v = 0) : M.card ≤ 2 := by
  by_contra large
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < M.card by omega)
  obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp (show 1 < (M.erase a).card by
    rw [card_erase_of_mem ha]; omega)
  obtain ⟨ba,bm⟩ := mem_erase.mp hb
  obtain ⟨ca,cm⟩ := mem_erase.mp hc
  have found : tripleExists V = true := by
    simp only [tripleExists,List.any_eq_true,Bool.and_eq_true,noAgreement_iff]
    exact ⟨a,sub a ha,b,sub b bm,pair a ha b bm ba.symm,
      c,sub c cm,pair a ha c cm ca.symm,pair b bm c cm bc⟩
  simp [none] at found

theorem price13_ok (U : List Tail) (nd : U.Nodup) (g : Tail → Fin 6)
    (group : ∀ w ∈ U.toFinset, ∀ v ∈ U.toFinset, w ≠ v → g w = g v → overlap w v = 0)
    (w : Tail) (hw : w ∈ U.toFinset) :
    price13 U w + ((U.toFinset.filter fun v => g w = g v).card - 1) ≤
      (U.toFinset.filter fun v => overlap w v = 0).card := by
  let C := U.toFinset.filter fun v => g w = g v
  let V := U.filter (noAgreement w)
  have b := pairPrice_ok U nd g group w hw
  change (if tripleExists V then pairPrice U w else V.length - 2) + (C.card - 1) ≤ _
  cases h : tripleExists V with
  | true => exact b
  | false =>
    have bound : (C.erase w).card ≤ 2 := by
      apply noTriple13 V h
      · intro v hv
        obtain ⟨ne,x⟩ := mem_erase.mp hv
        obtain ⟨inU,eq⟩ := mem_filter.mp x
        exact List.mem_filter.mpr ⟨List.mem_toFinset.mp inU,
           (noAgreement_iff w v).mpr (group w hw v inU ne.symm eq)⟩
      · intro u hu v hv ne
        obtain ⟨us,gu⟩ := mem_filter.mp (mem_erase.mp hu).2
        obtain ⟨vs,gv⟩ := mem_filter.mp (mem_erase.mp hv).2
        exact group u us v vs ne (gu.symm.trans gv)
    have eq : V.toFinset = (U.toFinset.filter fun v => overlap w v = 0) := by
      ext v
      simp only [V,List.mem_toFinset,List.mem_filter,noAgreement_iff,mem_filter]
    have card := List.toFinset_card_of_nodup (nd.filter (noAgreement w))
    change V.toFinset.card = V.length at card
    rw [eq] at card
    rw [card_erase_of_mem (show w ∈ C from mem_filter.mpr ⟨hw,rfl⟩)] at bound
    change pairPrice U w + (C.card - 1) ≤ _ at b
    simp only [Bool.false_eq_true,ite_false]
    omega

theorem terminalSound13 (U : List Tail) (ok : terminalOK13 U = true) {D T : Finset Tail}
    (h : SeedSix24Big D T) (eq : D ∪ T = U.toFinset) : False := by
  simp only [terminalOK13,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  have nd := nodupFromCard13 U (by
    rw [←eq,card_union_of_disjoint h.separate,h.seedSize,h.restSize,ok.1])
  obtain ⟨g,group,budget⟩ := h.budget
  rw [eq] at group budget
  have lb := sum_le_sum (price13_ok U nd g group)
  rw [sum_add_distrib,List.sum_toFinset (price13 U) nd] at lb
  unfold misses24 at budget
  omega

#print axioms terminalSound13
end Packing43.Seeds

