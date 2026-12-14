import RunState
import RunInit
import RunStart
import RunExtraProof

/- Jasonodomjr2 with ChatGPT. A sparse counterexample selects one of
   the tested sizes, one of the tested first groups, and a valid initial
   state. This closes the reduction assuming the recursive invariant. -/
namespace Packing43.Run
namespace Opening
open Finset Seeds Sparse
variable {U : Finset T} {g : T → Fin 6} {E : List T}
    (he : E ∈ stage53) (r : Root U g 1) (sub : E.toFinset ⊆ group U g 1)

def pool (E : List T) : List T := extras.filter (compatible E)
def pending (U : Finset T) := U.filter fun w => ¬ Function.Injective w
def main (U : Finset T) := U.filter Function.Injective

include sub in
theorem selected (w : T) (hw : w ∈ E) : w ∈ U ∧ Function.Injective w ∧ g w = 1 := by
  obtain ⟨m,c⟩ := mem_filter.mp (sub (List.mem_toFinset.mpr hw))
  exact ⟨(mem_filter.mp m).1,(mem_filter.mp m).2,c⟩

include sub he in
theorem initialRows :
    Extra.Rows (E.map fun w => (w,1)) E.toFinset g := by
  have mapEq : (E.map fun w => ((w,1) : Pair)).map Prod.fst = E := by
    simp [Function.comp_def]
  refine ⟨by rw [mapEq]; exact (seedShape he).2,by rw [mapEq],?_⟩
  intro x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  exact congrArg Fin.val (selected sub w hw).2.2.symm

theorem partition (U : Finset T) :
    (main U).card + (pending U).card = U.card := card_filter_add_card_filter_not _

include r in
theorem casesRoot :
    let n := (pending U).card
    let p := (main U).card
    ∃ b, price U g ≤ 2 * b ∧ n ≤ 4 ∧ (0 < n → FourCase U g) ∧
      ((n = 0 ∧ p = 15 ∧ b = 6) ∨ (n = 0 ∧ p = 16 ∧ b = 8) ∨
        (n ∈ [1,2,3,4] ∧ p = 15 - n ∧ b = 6)) := by
  intro n p
  have t : p + n = U.card := partition U
  rcases r.problem with ⟨all,cases⟩ | f
  · have c : p = U.card := by unfold p main; rw [filter_true_of_mem all]
    rcases cases with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨6,b,by omega,fun h => by omega,.inl ⟨by omega,by omega,rfl⟩⟩
    · exact ⟨8,b,by omega,fun h => by omega,.inr (.inl ⟨by omega,by omega,rfl⟩)⟩
  · have small := f.1
    have large : 11 ≤ p := f.2.1
    refine ⟨6,f.2.2.2.2.1,by omega,fun _ => f,?_⟩
    by_cases hn : n = 0
    · exact .inl ⟨hn,by omega,rfl⟩
    exact .inr (.inr ⟨by simp; omega,by omega,rfl⟩)

def env (E : List T) (n : Nat) : Env :=
  ⟨pool E,cacheMasks (pool E),n⟩

def focus (E : List T) := E.foldl (fun a v => add a ((cacheMasks (pool E)).lookup v)) (init (pool E))

theorem getRoot (ok : check E = true) {n p b : Nat}
    (ph : (n = 0 ∧ p = 15 ∧ b = 6) ∨ (n = 0 ∧ p = 16 ∧ b = 8) ∨
        (n ∈ [1,2,3,4] ∧ p = 15 - n ∧ b = 6)) :
    root E (env E n) p b (initial E) (focus E) = true := by
  rw [check] at ok
  simp only [Bool.and_eq_true,List.all_eq_true] at ok
  rcases ph with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨n4,rfl,rfl⟩
  · exact ok.1.1
  · exact ok.1.2
  · exact ok.2 n n4

theorem getDfs {n p b : Nat} (h : root E (env E n) p b (initial E) (focus E) = true)
    (L : List T) (R : List (List T))
    (len : R.length = 4)
    (mono : ((E.length + L.length) :: R.map List.length).Pairwise (· ≥ ·))
    (last : 0 < n → (R.map List.length).getLast? = some 1 ∨ (R.map List.length).getLast? = some 0)
    (count : p = E.length + L.length + R.flatten.length)
    (e3 : E.length = 3)
    (cap : E.length + L.length ≤ 6) :
    dfs (env E n) 24 1 L.length (p-3) b 0 (E.map pack) (E.map fun w => (w,1))
      (initial E) (focus E) = true := by
  have sm : 0 < n → ((E.length + L.length) :: R.map List.length).getLast? = some 1 ∨
      ((E.length + L.length) :: R.map List.length).getLast? = some 0 := by
    cases R with
    | nil => simp at len
    | cons a r => simpa only [List.map_cons,List.getLast?_cons_cons] using last
  have t := sizes (n:=n) (k:=1) (by omega) mono sm count
  rw [root,List.all_eq_true] at h
  have c : L.length ∈ List.range 4 := List.mem_range.mpr (by omega)
  have pos : possible (env E n).ex 1 (L.length+3) p = true := by
    change possible n 1 (L.length+3) p = true
    rw [possible,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      decide_eq_true_eq,decide_eq_true_eq,show L.length+3 = E.length+L.length by omega]
    exact t
  have q := h _ c
  rw [ite_eq_left pos] at q
  exact q

include r sub he in
theorem counts {L : List T} {R : List (List T)}
    (nd : (L :: R).flatten.Nodup)
    (eq : (L :: R).flatten.toFinset = main U \ E.toFinset)
    (cls : ∀ w ∈ L, (g w).val = 1) :
    (main U).card = E.length + L.length + R.flatten.length ∧ E.length + L.length ≤ 6 := by
  have inE : E.toFinset ⊆ main U := sub.trans (filter_subset _ _)
  have tot := card_sdiff_add_card_eq_card inE
  rw [← eq,List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup (seedShape he).2,
    List.flatten_cons,List.length_append] at tot
  refine ⟨by omega,?_⟩
  rw [List.flatten_cons] at nd eq
  have left : L.toFinset ⊆ main U \ E.toFinset := by
    rw [← eq,List.toFinset_append]
    exact subset_union_left
  have split : Disjoint E.toFinset L.toFinset :=
    disjoint_left.mpr fun _ hw h => (mem_sdiff.mp (left h)).2 hw
  have groupL : L.toFinset ⊆ group U g 1 := by
    intro w hw
    exact mem_filter.mpr ⟨(mem_sdiff.mp (left hw)).1,Fin.ext (cls w (List.mem_toFinset.mp hw))⟩
  have bound := (card_le_card (union_subset sub groupL)).trans (prune r).groupCap
  rw [card_union_of_disjoint split,List.toFinset_card_of_nodup (seedShape he).2,
    List.toFinset_card_of_nodup (List.nodup_append.mp nd).1] at bound
  exact bound

include r sub he in
theorem initialState {L : List T} {R : List (List T)} {b : Nat}
    (nd : (L :: R).flatten.Nodup)
    (eq : (L :: R).flatten.toFinset = main U \ E.toFinset)
    (len : R.length = 4)
    (cls : ∀ w ∈ L, (g w).val = 1) (later : Tagged g 2 R)
    (mono : ((E.length + L.length) :: R.map List.length).Pairwise (· ≥ ·))
    (inc : L.Pairwise fun w v => key w < key v) (sorted : Sorted R)
    (last : FourCase U g → (R.map List.length).getLast? = some 1 ∨
      (R.map List.length).getLast? = some 0)
    (cheap : price U g ≤ 2 * b)
    (small : (pending U).card ≤ 4)
    (case4 : 0 < (pending U).card → FourCase U g) :
    State U E.toFinset (main U \ E.toFinset) (pending U) g
      (env E (pending U).card) 1 b 0 E L R (E.map fun w => (w,1)) (initial E) (focus E) := by
  have perm : E.toFinset ∪ (main U \ E.toFinset) = main U :=
    union_sdiff_of_subset (sub.trans (filter_subset _ _))
  have dis : Disjoint (main U) (pending U) := by
    exact disjoint_left.mpr fun _ h m => (mem_filter.mp m).2 (mem_filter.mp h).2
  have part : U = E.toFinset ∪ ((main U \ E.toFinset) ∪ pending U) := by
    rw [← union_assoc,perm]
    exact (filter_union_filter_not_eq _ _).symm
  have sep : Disjoint E.toFinset ((main U \ E.toFinset) ∪ pending U) := by
    refine disjoint_left.mpr ?_
    intro w wm wn
    rcases mem_union.mp wn with h | h
    · exact (mem_sdiff.mp h).2 wm
    · exact disjoint_left.mp dis ((filter_subset _ _) (sub wm)) h
  have ix := initMask r sub
  have rows := initialRows he sub
  have zero := zeroPrice r sub
  have e1 (w : T) (hw : w ∈ E.toFinset) : (g w).val = 1 :=
    congrArg Fin.val (mem_filter.mp (sub hw)).2
  refine ⟨r.labeled,part,perm,rfl,sep,dis.mono_left sdiff_subset,?_,rfl,small,case4,
    ix.1,rfl,ix.2,rows.exactRows,rows.nodup,rows.labels,fun w hw => (e1 w hw).le,?_,
    (seedShape he).2,eq,nd,cls,later,by omega,mono,?_,fun _ _ => Nat.zero_le _,inc,sorted,
    initCand r sub (seedShape he).2⟩
  · rw [zero,zero_add]
    exact cheap
  · exact (filter_true_of_mem e1).symm
  · intro pos
    have u := last (case4 pos)
    cases R with
    | nil => simp at len
    | cons a R => simpa only [List.map_cons,List.getLast?_cons_cons] using u

end Opening

open Finset Seeds Sparse Opening in
theorem close (s : Sound) (ok : ∀ E ∈ stage53, check E = true) : Sparse.CheckMinimal := by
  intro E he U g z r _ sub m
  obtain ⟨labels,rows,extra,ord⟩ := orderRoot key key_inj he r sub
  obtain ⟨G,L,R,rt,es,_,nd,eq,len,cls,later,mono,inc,sorted,last⟩ :=
    start he r sub m ord
  obtain ⟨b,cheap,small,case4,phase⟩ := casesRoot rt
  have state := initialState he rt es nd eq len cls later mono inc sorted last cheap small case4
  obtain ⟨size,cap⟩ := counts he rt es nd eq cls
  have done := getDfs (getRoot (ok E he) phase) L R len mono
    (fun pos => last (case4 pos)) size (seedShape he).1 cap
  apply s (fuel := 24) state
  rw [card_sdiff_of_subset (show E.toFinset ⊆ main U from es.trans (filter_subset _ _)),
    List.toFinset_card_of_nodup (seedShape he).2,(seedShape he).1]
  exact done

end Packing43.Run
#print axioms Packing43.Run.close
