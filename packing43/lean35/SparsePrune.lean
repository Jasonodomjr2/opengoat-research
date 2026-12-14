import SparseCases

/- Jasonodomjr2 with ChatGPT. Necessary conditions at the root of
   the permutation search. The label z has the most permutations. -/
namespace Packing43.Sparse
open Finset Seeds

def group (U : Finset Tail) (g : Tail → Fin 6) (z : Fin 6) :=
  (U.filter Function.Injective).filter fun w => g w = z

structure Root (U : Finset Tail) (g : Tail → Fin 6) (z : Fin 6) : Prop where
  labeled : Labeled U g
  problem : FiveCase U g ∨ FourCase U g
  nz : z ≠ 0
  maximal : ∀ v, v ≠ 0 → (group U g v).card ≤ (group U g z).card
  three : 3 ≤ (group U g z).card

/-- Consequences of the omitted row. Extras all meet at α, and the
    exceptional first symbol v is available to at most one row. -/
def Restrictions (U : Finset Tail) (g : Tail → Fin 6) : Prop :=
  ∃ α v : Fin 6, v ≠ 0 ∧ (U.filter fun w => g w = v).card ≤ 1 ∧
    (∀ w ∈ U, ¬Function.Injective w → zeroes w = 2 ∧ w α = 0 ∧ g w ≠ v) ∧
    (∀ w ∈ U, ¬Function.Injective w → ∀ u ∈ U, ¬Function.Injective u → w ≠ u → g w ≠ g u)

structure Pruned (U : Finset Tail) (g : Tail → Fin 6) (z : Fin 6) : Prop where
  cap : ∀ v, (U.filter fun w => g w = v).card ≤ 6
  groupCap : (group U g z).card ≤ 6
  limit : (U.filter Function.Injective).card ≤ 5 * (group U g z).card
  four : FourCase U g → Restrictions U g ∧
    (U.filter Function.Injective).card ≤ 4 * (group U g z).card + 1

variable {U : Finset Tail} {g : Tail → Fin 6} {z : Fin 6}

theorem disjointTails (l : Labeled U g)
    {w u : Tail} (hw : w ∈ U) (hu : u ∈ U) (ne : w ≠ u) (eq : g w = g u) :
    overlap w u = 0 := by
  have t := l.sparse w hw u hu ne
  rw [score,ite_eq_left eq] at t
  omega

theorem sameAt (l : Labeled U g)
    {w u : Tail} (hw : w ∈ U) (hu : u ∈ U) (eq : g w = g u)
    (i : Fin 6) (same : w i = u i) : w = u := by
  by_contra ne
  exact card_ne_zero.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,same⟩⟩
    (disjointTails l hw hu ne eq)

theorem capacity (l : Labeled U g) (v : Fin 6) : (U.filter fun w => g w = v).card ≤ 6 := by
  let W := U.filter fun w => g w = v
  have inj : Set.InjOn (fun w : Tail => w 0) W := by
    intro w hw u hu e
    obtain ⟨hw,hv⟩ := mem_filter.mp hw
    obtain ⟨hu,hv'⟩ := mem_filter.mp hu
    exact sameAt l hw hu (hv.trans hv'.symm) 0 e
  change W.card ≤ _
  rw [← card_image_of_injOn inj]
  exact (card_le_univ _).trans (Fintype.card_fin 6).le

theorem restrict (l : Labeled U g) (q : FourCase U g) : Restrictions U g := by
  obtain ⟨_,_,good,⟨α,v,vn,cell⟩,_⟩ := q
  have split (w : Tail) : zeroes w =
      ((univ.erase α).filter fun j => w j = 0).card + (if w α = 0 then 1 else 0) := by
    unfold zeroes
    rw [card_filter,← sum_erase_add _ _ (mem_univ α),card_filter]
  have extra (w : Tail) (hw : w ∈ U) (no : ¬Function.Injective w) :
      zeroes w = 2 ∧ w α = 0 ∧ g w ≠ v := by
    have t := cell w hw
    have u := split w
    have r := zeroesTwo (good w hw) no
    split_ifs at t u <;> omega
  have entry (w : Tail) (hw : w ∈ U) (eq : g w = v) : w α = 0 := by
    have t := cell w hw
    have u := split w
    have r := zeroesPos (good w hw)
    rw [ite_eq_left eq] at t
    split at u <;> omega
  refine ⟨α,v,vn,?_,extra,?_⟩
  · apply card_le_one.mpr
    intro w hw u hu
    obtain ⟨wm,we⟩ := mem_filter.mp hw
    obtain ⟨um,ue⟩ := mem_filter.mp hu
    exact sameAt l wm um (we.trans ue.symm) α ((entry w wm we).trans (entry u um ue).symm)
  · intro w hw nw u hu nu ne eq
    exact ne (sameAt l hw hu eq α ((extra w hw nw).2.1.trans (extra u hu nu).2.1.symm))

theorem groupSmall (U : Finset Tail) (g : Tail → Fin 6) (v : Fin 6) :
    (group U g v).card ≤ (U.filter fun w => g w = v).card :=
  card_le_card (filter_subset_filter _ (filter_subset _ _))

theorem fiber (l : Labeled U g) : (U.filter Function.Injective).card =
    ∑ v ∈ univ.erase (0 : Fin 6), (group U g v).card := by
  apply card_eq_sum_card_fiberwise (f := g)
  intro w hw
  exact mem_erase.mpr ⟨l.labels w (mem_filter.mp hw).1, mem_univ _⟩

theorem maximalBound (l : Labeled U g)
    (maximal : ∀ v, v ≠ 0 → (group U g v).card ≤ (group U g z).card) :
    (U.filter Function.Injective).card ≤ 5 * (group U g z).card := by
  have t := sum_le_sum (s := univ.erase (0 : Fin 6))
    (fun v hv => maximal v (mem_erase.mp hv).1)
  rw [← fiber l, sum_const,card_erase_of_mem (mem_univ _),card_fin,nsmul_eq_mul,Nat.cast_id] at t
  exact t

theorem chooseRoot (l : Labeled U g) (q : FiveCase U g ∨ FourCase U g) :
    ∃ z, Root U g z := by
  have ne : (univ.erase (0 : Fin 6)).Nonempty := ⟨1,by decide⟩
  obtain ⟨z,hz,mx⟩ := exists_max_image _ (fun v => (group U g v).card) ne
  have maximal (v : Fin 6) (n : v ≠ 0) : (group U g v).card ≤ (group U g z).card :=
    mx v (mem_erase.mpr ⟨n,mem_univ _⟩)
  refine ⟨z,l,q,(mem_erase.mp hz).1,maximal,?_⟩
  have t := maximalBound l maximal
  rcases q with ⟨good,c⟩ | ⟨_,c,_⟩
  · rw [filter_true_of_mem good] at t
    omega
  · omega

theorem prune (r : Root U g z) : Pruned U g z := by
  refine ⟨capacity r.labeled,(groupSmall U g z).trans (capacity r.labeled z),
    maximalBound r.labeled r.maximal,?_⟩
  intro q
  have restr := restrict r.labeled q
  refine ⟨restr,?_⟩
  obtain ⟨α,v,vn,small,_⟩ := restr
  let P := univ.erase (0 : Fin 6)
  have vP : v ∈ P := mem_erase.mpr ⟨vn,mem_univ _⟩
  have t := sum_le_sum (s := P.erase v) (fun u hu =>
    r.maximal u (mem_erase.mp (mem_erase.mp hu).2).1)
  have count : (P.erase v).card = 4 := by
    rw [card_erase_of_mem vP]
    unfold P
    rw [card_erase_of_mem (mem_univ _),card_fin]
  rw [sum_const,count,nsmul_eq_mul,Nat.cast_id] at t
  rw [fiber r.labeled,← sum_erase_add _ _ vP]
  exact Nat.add_le_add t ((groupSmall U g v).trans small)

end Packing43.Sparse
