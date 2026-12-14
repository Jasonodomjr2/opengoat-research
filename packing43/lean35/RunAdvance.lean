import RunState
import RunExtraProof

/- Jasonodomjr2 with ChatGPT. Moving from a completed label class to
   the next one preserves the schedule and the mask invariant. -/
namespace Packing43.Run
open Finset Seeds Sparse

theorem advance {U P Q X : Finset T} {g : T → Fin 6} {env : Env}
    {k b lo : Nat} {cur L : List T} {R : List (List T)}
    {xs : List Pair} {cand : List Item} {m : Masks} {fuel : Nat}
    (st : State U P Q X g env k b lo cur [] (L :: R) xs cand m)
    (test : dfs env (fuel+1) k 0 Q.card b lo (cur.map pack) xs cand m = true) :
    State U P Q X g env (k+1) b 0 [] L R xs cand (adv m) ∧
      dfs env fuel (k+1) L.length Q.card b 0 [] xs cand (adv m) = true := by
  have len := st.len
  rw [List.length_cons] at len
  have nextLen : R.length + (k+1) = 5 := by omega
  have same := st.rest
  have nd := st.nodup
  simp only [List.flatten_cons,List.nil_append] at same nd
  have count : Q.card = L.length + R.flatten.length := by
    rw [← same,List.toFinset_card_of_nodup nd,List.length_append]
  have order := st.order
  rw [List.length_nil,Nat.add_zero,List.map_cons,List.pairwise_cons] at order
  have last := st.last
  simp only [List.map_cons,List.getLast?_cons_cons] at last
  have here := st.later
  rw [Tagged] at here

  constructor
  · refine ⟨st.lab,st.part,st.perm,st.extras,st.dis,st.sep,st.priceBound,st.ex,st.small,
      st.four,st.pool,st.cache,advOK st.masks,st.value,st.unique,st.labels,
      fun v hv => (st.past v hv).trans (Nat.le_succ k),?_,List.nodup_nil,
      by simpa only [List.flatten_cons] using same,
      by simpa only [List.flatten_cons] using nd,
      here.1,here.2,nextLen,?_,?_,fun _ _ => Nat.zero_le _,?_,?_,st.candidates⟩
    · ext w
      simp only [List.toFinset_nil,notMem_empty,mem_filter,false_iff,not_and]
      exact fun hw => Nat.ne_of_lt (Nat.lt_succ_of_le (st.past w hw))
    · simpa only [List.length_nil,Nat.zero_add] using order.2
    · simpa only [List.length_nil,Nat.zero_add] using last
    · exact st.sorted L List.mem_cons_self
    · exact fun l hl => st.sorted l (List.mem_cons_of_mem _ hl)
  have le : L.length ≤ cur.length := order.1 _ List.mem_cons_self
  have bound : L.length ≤ cap env.ex (k+1) cur.length := by
    unfold cap
    split
    · next h => exact le_min (lastCap nextLen order.2 last h.1 h.2) le
    exact le
  have inRange : L.length ∈ List.range (min Q.card (cap env.ex (k+1) cur.length) + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (le_min (by omega) bound))
  have pos : possible env.ex (k+1) L.length Q.card = true := by
    rw [possible,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,decide_eq_true_eq]
    exact sizes nextLen order.2 last count
  rw [dfs,ite_eq_left rfl,ite_eq_right (show k ≠ 5 by omega),List.length_map] at test
  have branch := List.all_eq_true.mp test L.length inRange
  rwa [ite_eq_left pos] at branch

end Packing43.Run
#print axioms Packing43.Run.advance
