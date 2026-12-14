import RunExtra
import RunBasics

/- Jasonodomjr2 with ChatGPT. Completeness of the extra-row search.
   The search visits the next qualifying extra of smallest label.
   All extras meet at the common zero, so their only cost is the
   number of missing agreements with permutations. -/
namespace Packing43.Run
open Finset Seeds Sparse

namespace Extra

structure Rows (xs : List Pair) (P : Finset T) (g : T → Fin 6) : Prop where
  nodup : (xs.map Prod.fst).Nodup
  exactRows : (xs.map Prod.fst).toFinset = P
  labels : ∀ x ∈ xs, x.2 = (g x.1).val

variable {U P E : Finset T} {g : T → Fin 6} {xs : List Pair}

theorem Rows.member (h : Rows xs P g) (x : Pair) (hx : x ∈ xs) : x.1 ∈ P := by
  rw [← h.exactRows]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem hx)

theorem Rows.prepend (h : Rows xs P g) (w : T) (fresh : w ∉ P) :
    Rows ((w,(g w).val)::xs) (insert w P) g := by
  refine ⟨List.nodup_cons.mpr ⟨?_,h.nodup⟩,?_,?_⟩
  · intro hw
    exact fresh (h.exactRows ▸ List.mem_toFinset.mpr hw)
  · rw [List.map_cons,List.toFinset_cons,h.exactRows]
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · rfl
    exact h.labels x hx

theorem mark (v : Fin 6) (nv : v ≠ 0) : v.val ∈ marks := by
  have t : ∀ a : Fin 6, a ≠ 0 → a.val ∈ marks := by decide
  exact t _ nv

theorem together_eq (w : T) (x : Pair) (h : x.2 = (g x.1).val) :
    together (g w).val (fact w x) = score g w x.1 := by
  simp only [together,fact,h,agr_eq,Fin.val_inj,score]

theorem Rows.oneCost_eq (h : Rows xs P g) (w : T) :
    oneCost (xs.map (fact w)) (g w).val = misses P g w := by
  have eq : oneCost (xs.map (fact w)) (g w).val =
      ((xs.map Prod.fst).filter fun v => score g w v == 0).length := by
    rw [oneCost,List.filter_map,List.length_map,List.filter_map,List.length_map]
    apply congrArg List.length
    refine List.filter_congr fun x hx => ?_
    simp only [Function.comp_apply,together_eq w x (h.labels x hx)]
  rw [eq,← List.toFinset_card_of_nodup (h.nodup.filter _),List.toFinset_filter,
      h.exactRows,misses]
  simp only [beq_iff_eq]

theorem Rows.rowCost_eq (h : Rows xs P g) (x : Pair) (hx : x ∈ xs) :
    rowCost xs x = misses P g x.1 := by
  rw [rowCost,h.labels x hx,h.oneCost_eq]

theorem Rows.total (h : Rows xs P g) :
    (xs.map (rowCost xs)).sum = price P g := by
  have eq : xs.map (rowCost xs) = (xs.map Prod.fst).map (misses P g) := by
    rw [List.map_map]
    exact List.map_congr_left fun x hx => h.rowCost_eq x hx
  rw [eq,← List.sum_toFinset _ h.nodup,h.exactRows]
  rfl

theorem scan_eq (w : T) (fits : ∀ x ∈ xs, agr w x.1 ≤ 1) :
    scan w xs = some (xs.map (fact w)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have le := fits x List.mem_cons_self
    rw [scan,ite_eq_right (by omega),ih (fun u hu => fits u (List.mem_cons_of_mem _ hu))]
    rfl

theorem choices_mem (h : Rows xs P g) (sub : P ⊆ U) (lab : Labeled U g)
    (w : T) (hw : w ∈ U) (fresh : w ∉ P)
    (b : Nat) (small : misses P g w ≤ b) :
    ((w,(g w).val),misses P g w) ∈ choices xs b w := by
  have s (x : Pair) (hx : x ∈ xs) : score g w x.1 ≤ 1 :=
    lab.sparse w hw _ (sub (h.member x hx)) (fun e => fresh (e.symm ▸ h.member x hx))
  have fits : ∀ x ∈ xs, agr w x.1 ≤ 1 := by
    intro x hx
    rw [agr_eq]
    have t := s x hx
    unfold score at t
    omega
  have ok : ((xs.map (fact w)).all fun r => decide (together (g w).val r ≤ 1)) = true := by
    refine List.all_eq_true.mpr fun r hr => decide_eq_true ?_
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    rw [together_eq w x (h.labels x hx)]
    exact s x hx
  rw [choices,scan_eq w fits]
  refine List.mem_filterMap.mpr ⟨_,mark _ (lab.labels w hw),?_⟩
  simp only [ok,ite_true,h.oneCost_eq,ite_eq_left small]

theorem hole_ok (h : Rows xs U g) (four : FourCase U g) : hole xs = true := by
  obtain ⟨_,_,_,⟨a,v,nv,cell⟩,_⟩ := four
  refine List.any_eq_true.mpr ⟨a,all_vals a,List.any_eq_true.mpr
    ⟨v.val,mark v nv,List.all_eq_true.mpr ?_⟩⟩
  intro x hx
  have eq : (vals.filter fun j => j != a && x.1 j == 0).toFinset =
      (univ.erase a).filter fun j => x.1 j = 0 := by
    ext j
    simp [all_vals]
  refine decide_eq_true ?_
  rw [← List.toFinset_card_of_nodup ((show vals.Nodup by decide).filter _),eq,h.labels x hx]
  simp only [Fin.val_inj]
  exact cell x.1 (h.member x hx)

theorem smallCost_ok (h : Rows xs U g) (four : FourCase U g) : smallCost xs = true := by
  obtain ⟨_,_,_,_,bound,mat⟩ := four
  simp only [smallCost,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,h.total]
  refine ⟨bound,mat.imp_right ?_⟩
  intro m
  refine List.all_eq_true.mpr fun c hc => decide_eq_true ?_
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
  rw [h.rowCost_eq x hx]
  exact m _ (h.member x hx)

theorem extraMeet (lab : Labeled U g) (four : FourCase U g)
    (w : T) (hw : w ∈ U) (nw : ¬Function.Injective w)
    (v : T) (hv : v ∈ U) (nv : ¬Function.Injective v) (ne : w ≠ v) :
    g w ≠ g v ∧ agr w v = 1 := by
  obtain ⟨a,_,_,_,atZero,diff⟩ := restrict lab four
  have eq : w a = v a := (atZero w hw nw).2.1.trans (atZero v hv nv).2.1.symm
  have pos : 0 < overlap w v := card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  have le := lab.sparse w hw v hv ne
  unfold score at le
  rw [agr_eq]
  exact ⟨diff w hw nw v hv nv ne,by omega⟩

def pick (g : T → Fin 6) (f : T → Nat) (w : T) : Entry :=
  ((w,(g w).val),f w)

theorem search_ok (lab : Labeled U g) (four : FourCase U g) (f : T → Nat)
    {pool : List Entry} {n b : Nat}
    (h : Rows xs (U \ E) g)
    (rem : E ⊆ U.filter fun w => ¬Function.Injective w)
    (cover : ∀ w ∈ E, pick g f w ∈ pool)
    (count : n = E.card)
    (budget : (∑ w ∈ E, f w) ≤ b)
    (ok : search xs pool n b = true) : False := by
  induction n generalizing E xs pool b with
  | zero =>
    have empty := card_eq_zero.mp count.symm
    rw [empty,sdiff_empty] at h
    rw [search,hole_ok h four,smallCost_ok h four] at ok
    contradiction
  | succ n ih =>
    have enough : E.card ≤ pool.length := by
      classical
      refine le_trans (card_le_card_of_injOn (pick g f) ?_ ?_) pool.toFinset_card_le
      · exact fun w hw => List.mem_toFinset.mpr (cover w hw)
      · exact fun w _ v _ eq => congrArg (fun c : Entry => c.1.1) eq
    obtain ⟨w,hw,least⟩ := exists_min_image E (fun t => (g t).val) (card_pos.mp (by omega))
    obtain ⟨wu,nw⟩ := mem_filter.mp (rem hw)
    have fw := (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hw).trans budget
    have cost : ∑ v ∈ E.erase w, f v ≤ b - f w := by
      have := sum_erase_add E f hw
      omega
    rw [search,decide_eq_false (show ¬ pool.length ≤ n by omega),Bool.false_or] at ok
    have step := List.all_eq_true.mp ok _ (cover w hw)
    have choose : (pick g f w).2 ≤ b := fw
    rw [ite_eq_left choose] at step
    refine ih (E:=E.erase w) ?_ ((erase_subset w E).trans rem) ?_
      (by rw [card_erase_of_mem hw]; omega) cost step
    · rw [sdiff_erase wu]
      exact h.prepend w fun t => (mem_sdiff.mp t).2 hw
    · intro v hv
      obtain ⟨vw,ve⟩ := mem_erase.mp hv
      obtain ⟨vu,nv⟩ := mem_filter.mp (rem ve)
      have bound := (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hv).trans cost
      obtain ⟨diff,once⟩ := extraMeet lab four w wu nw v vu nv vw.symm
      have lt : (g w).val < (g v).val :=
        lt_of_le_of_ne (least v ve) (fun eq => diff (Fin.ext eq))
      refine List.mem_filter.mpr ⟨cover v ve,?_⟩
      simp only [next,pick,Bool.and_eq_true,beq_iff_eq]
      exact ⟨⟨decide_eq_true lt,decide_eq_true bound⟩,once⟩

end Extra

theorem finish_ok {U : Finset T} {g : T → Fin 6} {xs : List Pair} {pool : List T} {n b : ℕ}
    (lab : Labeled U g) (four : FourCase U g)
    (nodup : (xs.map Prod.fst).Nodup)
    (exactRows : (xs.map Prod.fst).toFinset = U.filter Function.Injective)
    (labels : ∀ x ∈ xs, x.2 = (g x.1).val)
    (poolOK : ∀ w ∈ U, ¬ Function.Injective w → w ∈ pool)
    (count : n = (U.filter fun w => ¬Function.Injective w).card)
    (budget : price U g ≤ price (U.filter Function.Injective) g + 2*b)
    (ok : finish xs pool n b = true) : False := by
  let E := U.filter fun w => ¬ Function.Injective w
  let P := U.filter Function.Injective
  have rows : Extra.Rows xs P g := ⟨nodup,exactRows,labels⟩
  have sep : Disjoint P E := disjoint_left.mpr fun _ h t =>
    (mem_filter.mp t).2 (mem_filter.mp h).2
  have union : P ∪ E = U := by
    ext w
    simp only [P,E,mem_union,mem_filter]
    tauto
  have eq : U \ E = P := by
    rw [←union,union_sdiff_cancel_right sep]
  have lim : (∑ w ∈ E, misses P g w) ≤ b := by
    have v : price U g = price P g + 2 * (∑ w ∈ E, misses P g w) + price E g :=
      (congrArg (fun s => price s g) union.symm).trans (joinPrice sep g)
    change price U g ≤ price P g + 2*b at budget
    omega
  refine Extra.search_ok lab four (misses P g) (E:=E) (eq.symm ▸ rows)
    Subset.rfl ?_ count lim ok
  intro w hw
  obtain ⟨wu,nw⟩ := mem_filter.mp hw
  have small := (single_le_sum (f:=misses P g) (fun _ _ => Nat.zero_le _) hw).trans lim
  exact List.mem_flatMap.mpr ⟨w,poolOK w wu nw,Extra.choices_mem rows (filter_subset _ _) lab w wu
    (disjoint_left.mp sep.symm hw) b small⟩

end Packing43.Run
#print axioms Packing43.Run.finish_ok
