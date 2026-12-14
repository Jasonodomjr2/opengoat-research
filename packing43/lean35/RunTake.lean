import RunState
import RunStep
import RunRebate

/- Jasonodomjr2 with ChatGPT. A putative completion survives a step
   that fixes the next ordinary permutation in a class. -/
namespace Packing43.Run
open Finset Seeds Sparse

variable {U P Q X : Finset T} {g : T → Fin 6} {env : Env}
    {k b lo : Nat} {cur L : List T} {R : List (List T)}
    {xs : List Pair} {cand : List Item} {m : Masks} {fuel : Nat}

theorem taggedLower {w : T} (tags : Tagged g k R) (hw : w ∈ R.flatten) :
    k ≤ (g w).val := by
  induction R generalizing k with
  | nil => simp at hw
  | cons l ls ih =>
    rw [Tagged] at tags
    rw [List.flatten_cons, List.mem_append] at hw
    rcases hw with hw|hw
    · exact (tags.1 w hw).ge
    · exact le_trans (Nat.le_succ k) (ih tags.2 hw)

theorem restrictLab (lab : Labeled U g) (sub : P ⊆ U) : Labeled P g :=
  ⟨fun _ h => lab.labels _ (sub h), fun _ h _ t => lab.sparse _ (sub h) _ (sub t)⟩

theorem discountLabel {w : T} (eq : (g w).val = k)
    (curr : cur.toFinset = P.filter fun u => (g u).val = k) :
    labelSet P g w = cur.toFinset := by
  rw [curr]
  exact filter_congr fun u _ => ⟨fun a => a ▸ eq, fun a => Fin.ext (eq.trans a.symm)⟩

theorem spendBound (dis : Disjoint P (Q ∪ X)) (sep : Disjoint Q X)
    (priceBound : price (P ∪ (Q ∪ X)) g ≤ price P g + 2*b)
    (masks : MaskOK env.pool m P X g k) (ex : env.ex = X.card) (small : X.card ≤ 4) :
    (∑ w ∈ Q, misses P g w) + (if env.ex = 0 then 0 else env.ex - free m) ≤ b := by
  rw [joinPrice dis, sum_union sep] at priceBound
  have e := nonfreeBound (g := g) (U := P) (E := X)
    (Z := X.filter fun w => misses P g w = 0) (fun _ h z => mem_filter.mpr ⟨h,z⟩)
  have f := freeOK masks small
  have bound : (∑ w ∈ Q, misses P g w) + (∑ w ∈ X, misses P g w) ≤ b := by
    have aux : 2 * ((∑ w ∈ Q, misses P g w) + (∑ w ∈ X, misses P g w)) ≤ 2*b := by
      apply Nat.le_of_add_le_add_left (a := price P g)
      exact le_trans (Nat.le_add_right _ _) priceBound
    omega
  have bound₂ : X.card ≤ free m + (∑ w ∈ X, misses P g w) := e.trans (Nat.add_le_add_right f _)
  clear e priceBound
  split <;> omega

theorem takeOne {x : T}
    (st : State U P Q X g env k b lo cur (x :: L) R xs cand m)
    (test : dfs env (fuel+1) k (x :: L).length Q.card b lo (cur.map pack) xs cand m = true) :
    ∃ Q' b' out mm,
      State U (insert x P) Q' X g env k b' (key x + 1) (x::cur) L R ((x,k)::xs) out mm ∧
      dfs env fuel k L.length Q'.card b' (key x + 1) ((x::cur).map pack)
        ((x,k)::xs) out mm = true := by
  let D := (L::R).flatten.toFinset
  have nd := st.nodup
  have rest := st.rest
  change (x :: (L :: R).flatten).Nodup at nd
  change (x :: (L :: R).flatten).toFinset = Q at rest
  have xd : x ∉ D := fun h => (List.nodup_cons.mp nd).1 (List.mem_toFinset.mp h)
  have eqQ : insert x D = Q := (List.toFinset_cons).symm.trans rest
  have xq : x ∈ Q := eqQ ▸ mem_insert_self _ _
  have dq : D ⊆ Q := eqQ ▸ subset_insert _ _
  have fresh : x ∉ P := fun h => disjoint_left.mp st.dis h (mem_union_left _ xq)
  have xX : x ∉ X := disjoint_left.mp st.sep xq
  have dis : Disjoint (insert x P) (D ∪ X) := by
    refine disjoint_left.mpr ?_
    intro w hw he
    rcases mem_insert.mp hw with rfl|hw
    · exact (mem_union.mp he).elim xd xX
    · exact disjoint_left.mp st.dis hw (union_subset_union dq (Subset.refl _) he)
  have part : U = insert x P ∪ (D ∪ X) := by
    rw [st.part,← eqQ,insert_union,union_insert,insert_union]
  have perm : insert x P ∪ D = U.filter Function.Injective := by
    rw [← st.perm,← eqQ,insert_union,union_insert]
  have pSub : insert x P ⊆ U := part.symm ▸ subset_union_left
  have oldLab := restrictLab st.lab pSub
  have gx : (g x).val = k := st.here x List.mem_cons_self
  have cx := discountLabel gx st.current
  have notCur : x ∉ cur := by
    intro h
    have ht := List.mem_toFinset.mpr h
    rw [st.current] at ht
    exact fresh (mem_filter.mp ht).1
  have fit : fits (cur.map pack) lo (pack x) = true := by
    refine fits_ok (st.floor x List.mem_cons_self) ?_
    intro y hy
    have yp := List.mem_toFinset.mpr hy
    rw [← cx] at yp
    exact disjointTails oldLab (mem_insert_self _ _) (mem_insert_of_mem (mem_filter.mp yp).1)
      (fun e => fresh (e.symm ▸ (mem_filter.mp yp).1)) (mem_filter.mp yp).2
  let cost := tailMiss P x - cur.length
  have spent : price (insert x P) g = price P g + 2*cost := by
    rw [extendPrice fresh oldLab,cx,List.toFinset_card_of_nodup st.nd]
  have upper := st.priceBound
  rw [part,joinPrice dis] at upper
  have afford : cost ≤ b := by omega
  let after := b - cost
  have money : price U g ≤ price (insert x P) g + 2*after := by
    have := st.priceBound
    unfold after
    omega
  let mm := if env.ex = 0 then m else add m (env.mask.lookup x)
  have masks : MaskOK env.pool mm (insert x P) X g k := by
    unfold mm
    split
    · rename_i z
      have emp := card_eq_zero.mp (st.ex.symm.trans z)
      rw [emp]
      exact emptyOK
    · rw [st.cache]
      apply addOK st.masks gx (dis.mono_right subset_union_right)
      apply restrictLab st.lab
      rw [part]
      exact union_subset_union (Subset.refl _) subset_union_right
  let d := if env.ex = 0 then 0 else env.ex - free mm
  have cheap : (∑ w ∈ D, misses (insert x P) g w) + d ≤ after :=
    spendBound dis (st.sep.mono_left dq) (by rwa [← part]) masks st.ex st.small
  have dc : ¬ after < d := by omega
  have newCur : (x::cur).toFinset = (insert x P).filter fun v => (g v).val = k := by
    rw [List.toFinset_cons,st.current,filter_insert,ite_eq_left gx]
  have past : ∀ v ∈ insert x P, (g v).val ≤ k := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact gx.le
    · exact st.past v hv
  have here : ∀ v ∈ L, (g v).val = k :=
    fun v hv => st.here v (List.mem_cons_of_mem x hv)
  have same : ∀ w ∈ L.toFinset, labelSet (insert x P) g w = insert x cur.toFinset := by
    intro w hw
    rw [discountLabel (here w (List.mem_toFinset.mp hw)) newCur, List.toFinset_cons]
  have diff : ∀ w ∈ D, w ∉ L.toFinset → labelSet (insert x P) g w = ∅ := by
    intro w hw hn
    have h := List.mem_toFinset.mp hw
    rw [List.flatten_cons,List.mem_append] at h
    have lower := taggedLower st.later (h.resolve_left (fun t => hn (List.mem_toFinset.mpr t)))
    refine eq_empty_of_forall_notMem ?_
    intro v hv
    have p := past v (mem_filter.mp hv).1
    have e : g w = g v := (mem_filter.mp hv).2
    rw [e] at lower
    omega
  have ord := List.pairwise_cons.mp st.increasing
  have lnd : L.Nodup := (List.nodup_append.mp (List.nodup_cons.mp nd).2).1
  have sub : L.toFinset ⊆ D := fun w hw =>
    List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hw))
  have currentND := List.nodup_cons.mpr ⟨notCur, st.nd⟩
  have low : (∑ w ∈ D, misses (insert x P) g w) ≤ after - d := by omega
  have cover := step_ok (restrictLab st.lab (perm ▸ filter_subset _ _))
    (dis.mono_right subset_union_left) fresh
    (fun w hw => st.candidates w (dq hw)) same diff currentND
    (fun w hw => ord.1 w (List.mem_toFinset.mp hw))
    (low.trans (Nat.sub_le after d))
  have cq : Q.card = D.card + 1 := by rw [←eqQ,card_insert_of_notMem xd]
  let out := if Q.card = 1 then [] else
    cand.filterMap (step (pack x) (cur.map pack) cur.length L.length after)
  have cc : ∀ w ∈ D, ∃ i ∈ out, i.row = pack w ∧ i.full = tailMiss (insert x P) w ∧
      i.low ≤ misses (insert x P) g w ∧ (w ∈ L.toFinset → i.here = true) := by
    intro w hw
    have ne : Q.card ≠ 1 := by
      have h : 0 < D.card := card_pos.mpr ⟨w,hw⟩
      omega
    unfold out
    rw [ite_eq_right ne, ← List.toFinset_card_of_nodup lnd]
    exact cover w hw
  have en := enough_ok cc sub low
  rw [List.toFinset_card_of_nodup lnd] at en
  refine ⟨D,after,out,mm,?_,?_⟩
  · refine ⟨st.lab,part,perm,st.extras,dis,st.sep.mono_left dq,money,st.ex,st.small,
      st.four,st.pool,st.cache,masks,?_,?_,?_,past,newCur,currentND,rfl,(List.nodup_cons.mp nd).2,
      here,st.later,st.len,?_,?_,?_,ord.2,st.sorted,?_⟩
    · simp only [List.map_cons,List.toFinset_cons,st.value]
    · exact List.nodup_cons.mpr ⟨fun t => fresh (st.value ▸ List.mem_toFinset.mpr t),st.unique⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact gx.symm
      · exact st.labels y hy
    · simpa only [List.length_cons,Nat.succ_add,Nat.add_succ] using st.order
    · simpa only [List.length_cons,Nat.succ_add,Nat.add_succ] using st.last
    · exact ord.1
    · intro w hw
      obtain ⟨i,hi,eq,e,_⟩ := cc w hw
      exact ⟨i,hi,eq,e⟩
  · obtain ⟨i,hi,eq,e⟩ := st.candidates x xq
    rw [dfs,ite_eq_right (by simp : (x::L).length ≠ 0)] at test
    have h := List.all_eq_true.mp test i hi
    simp only [eq,e,List.length_map] at h
    rw [ite_eq_right (show ¬tailMiss P x - cur.length > b from Nat.not_lt.mpr afford),
      ite_eq_left fit] at h
    change (if after < d then true else
      if enough out (Q.card-1) ((x::L).length-1) (after-d) then
        dfs env fuel k ((x::L).length-1) (Q.card-1) after (key x+1)
          (pack x :: cur.map pack) ((x,k)::xs) out mm else true) = true at h
    rw [ite_eq_right dc,show Q.card-1 = D.card by omega,
      show (x::L).length-1 = L.length by simp,ite_eq_left en] at h
    exact h

end Packing43.Run
#print axioms Packing43.Run.takeOne
