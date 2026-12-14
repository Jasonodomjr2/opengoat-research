import SparseDominance

/- Jasonodomjr2 with ChatGPT. Ordering choices in the sparse search.
   Any injective numbering of tails suffices. Ties between classes other
   than the first are resolved by the least permutation number. -/
namespace Packing43.Sparse
open Finset Seeds

private def seedTest : List Tail → Bool
  | [a,b,c] => (a 0 != b 0) && (a 0 != c 0) && (b 0 != c 0)
  | _ => false

private theorem seedTests : stage53.toList.all seedTest = true := by decide +kernel

theorem seedShape {E : List Tail} (he : E ∈ stage53) : E.length = 3 ∧ E.Nodup := by
  have t := List.all_eq_true.mp seedTests E (Array.mem_def.mp he)
  match E with
  | [a,b,c] =>
    simp only [seedTest,Bool.and_eq_true,bne_iff_ne] at t
    have ab : a ≠ b := fun eq => t.1.1 (congrFun eq 0)
    have ac : a ≠ c := fun eq => t.1.2 (congrFun eq 0)
    have bc : b ≠ c := fun eq => t.2 (congrFun eq 0)
    simp [ab,ac,bc]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp [seedTest] at t

private theorem arrange {α : Type} [DecidableEq α] (S : Finset α) (size key : α → ℕ) :
    ∃ L : List α, L.toFinset = S ∧ L.Nodup ∧
      L.Pairwise (fun a b => size b ≤ size a ∧ (size a = size b → key a ≤ key b)) := by
  let cmp := fun a b => decide (size b ≤ size a ∧ (size a = size b → key a ≤ key b))
  have trans (a b c : α) : cmp a b = true → cmp b c = true → cmp a c = true := by
    simp only [cmp,decide_eq_true_eq]
    omega
  have total (a b : α) : (cmp a b || cmp b a) = true := by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    omega
  have perm := List.mergeSort_perm S.toList cmp
  refine ⟨_,?_,perm.nodup_iff.mpr S.nodup_toList,?_⟩
  · ext v
    rw [List.mem_toFinset,perm.mem_iff,mem_toList]
  · exact (List.pairwise_mergeSort trans total _).imp (fun h => of_decide_eq_true h)

variable (code : Tail → ℕ) (inj : Function.Injective code)

def least (S : Finset Tail) : ℕ :=
  if h : (S.image code).Nonempty then (S.image code).min' h else 0

structure Ordered (S : Finset Tail) (L : List Tail) : Prop where
  enumerates : L.toFinset = S
  distinct : L.Nodup
  increasing : L.Pairwise fun a b => code a < code b

include inj in
theorem orderTails (S : Finset Tail) : ∃ L, Ordered code S L := by
  obtain ⟨L,eq,nd,p⟩ := arrange S (fun _ => 0) code
  refine ⟨L,eq,nd,?_⟩
  have n : L.Pairwise (fun x y => x ≠ y) := nd
  exact (p.and n).imp (fun h => lt_of_le_of_ne (h.1.2 rfl) (fun e => h.2 (inj e)))

theorem leastHead {S : Finset Tail} {a : Tail} {L : List Tail}
    (o : Ordered code S (a :: L)) : least code S = code a := by
  have m : code a ∈ S.image code := mem_image.mpr ⟨a,
    by rw [← o.enumerates,List.mem_toFinset]; exact List.mem_cons_self,rfl⟩
  have ne : (S.image code).Nonempty := ⟨code a,m⟩
  unfold least
  rw [dite_eq_left ne]
  apply le_antisymm (min'_le _ _ m)
  obtain ⟨b,hb,e⟩ := mem_image.mp (min'_mem (S.image code) ne)
  rw [← e]
  rw [← o.enumerates,List.mem_toFinset,List.mem_cons] at hb
  rcases hb with rfl|hb
  · exact le_rfl
  · exact ((List.pairwise_cons.mp o.increasing).1 b hb).le

variable {U : Finset Tail} {g : Tail → Fin 6} {z : Fin 6} {E : List Tail}

structure Schedule (U : Finset Tail) (g : Tail → Fin 6) (z : Fin 6) (E : List Tail)
    (labels : List (Fin 6)) (rows : Fin 6 → List Tail) (extra : List Tail) : Prop where
  all : (z :: labels).toFinset = univ.erase 0
  distinct : (z :: labels).Nodup
  decreasing : (z :: labels).Pairwise (fun a b => (group U g b).card ≤ (group U g a).card)
  ties : labels.Pairwise (fun a b => (group U g a).card = (group U g b).card →
    least code (group U g a) ≤ least code (group U g b))
  seed : ∃ L, rows z = E ++ L ∧ Ordered code (group U g z \ E.toFinset) L
  others : ∀ v ∈ labels, Ordered code (group U g v) (rows v)
  complete : ∀ v, (rows v).toFinset = group U g v ∧ (rows v).Nodup
  extras : Ordered code (U.filter fun w => ¬Function.Injective w) extra

include inj in
theorem orderRoot (he : E ∈ stage53) (r : Root U g z) (sub : E.toFinset ⊆ group U g z) :
    ∃ labels rows extra, Schedule code U g z E labels rows extra := by
  let P := univ.erase (0 : Fin 6)
  have zp : z ∈ P := mem_erase.mpr ⟨r.nz,mem_univ _⟩
  obtain ⟨labels,eq,nd,sorted⟩ := arrange (P.erase z)
    (fun v => (group U g v).card) (fun v => least code (group U g v))
  have ne (v : Fin 6) (h : v ∈ labels) : v ≠ z ∧ v ∈ P := by
    have m := List.mem_toFinset.mpr h
    rw [eq] at m
    exact mem_erase.mp m
  choose pick ordered using (fun v => orderTails code inj (group U g v))
  obtain ⟨L,hL⟩ := orderTails code inj (group U g z \ E.toFinset)
  obtain ⟨extra,hExtra⟩ := orderTails code inj (U.filter fun w => ¬ Function.Injective w)
  let rows := fun v => if v = z then E ++ L else pick v
  refine ⟨labels,rows,extra,?_,?_,?_,?_,⟨L,by simp [rows],hL⟩,?_,?_,hExtra⟩
  · rw [List.toFinset_cons,eq,insert_erase zp]
  · exact List.nodup_cons.mpr ⟨fun h => (ne z h).1 rfl,nd⟩
  · refine List.pairwise_cons.mpr ⟨?_,sorted.imp (fun h => h.1)⟩
    intro v hv
    exact r.maximal v (mem_erase.mp (ne v hv).2).1
  · exact sorted.imp (fun h => h.2)
  · intro v hv
    rw [show rows v = pick v from ite_eq_right (ne v hv).1]
    exact ordered v
  · intro v
    by_cases vz : v = z
    · subst v
      rw [show rows z = E ++ L from ite_eq_left rfl,List.toFinset_append,hL.enumerates,
        union_sdiff_of_subset sub]
      refine ⟨rfl,List.nodup_append.mpr ⟨(seedShape he).2,hL.distinct,?_⟩⟩
      intro a ha b hb ab
      have m := List.mem_toFinset.mpr hb
      rw [hL.enumerates] at m
      exact (mem_sdiff.mp m).2 (ab ▸ List.mem_toFinset.mpr ha)
    · rw [show rows v = pick v from ite_eq_right vz]
      exact ⟨(ordered v).enumerates,(ordered v).distinct⟩

def CheckOrdered : Prop :=
  ∀ E ∈ stage53, ∀ U g z, Root U g z → Pruned U g z →
    E.toFinset ⊆ group U g z → Minimal E U g z →
    ∀ labels rows extra, Schedule code U g z E labels rows extra → False

include inj in
theorem minimalOfOrdered (test : CheckOrdered code) : CheckMinimal := by
  intro E he U g z r p sub m
  obtain ⟨labels,rows,extra,ord⟩ := orderRoot code inj he r sub
  exact test E he U g z r p sub m labels rows extra ord

include inj in
theorem sufficientOrdered (test : CheckOrdered code) : M5A ∧ M5B ∧ FifteenSearch :=
  sufficientMinimal (minimalOfOrdered code inj test)

end Packing43.Sparse
#print axioms Packing43.Sparse.sufficientOrdered
