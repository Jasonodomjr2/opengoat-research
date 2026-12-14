import RunBasics
import RunSearch

/- Jasonodomjr2 with ChatGPT.
   When a new permutation is fixed, every permutation of a potential
   completion survives the candidate update. The full price counts the
   misses of the tails. The discounted price grants a possible saving
   to a row still eligible for the current label. -/
namespace Packing43.Run
open Finset Seeds Sparse

theorem fits_ok {cur : List T} {lo : Nat} {x : T} (lb : lo ≤ key x)
    (sep : ∀ y ∈ cur, overlap x y = 0) : fits (cur.map pack) lo (pack x) = true := by
  rw [fits,Bool.and_eq_true]
  refine ⟨decide_eq_true lb,List.all_eq_true.mpr ?_⟩
  intro y hy
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
  have none (j : Fin 6) : x j ≠ w j := fun e =>
    (card_ne_zero.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩) (sep w hw)
  simp only [apart,pack,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨⟨⟨none 0,none 1⟩,none 2⟩,none 3⟩,none 4⟩,none 5⟩

private theorem tailMiss_insert {P : Finset T} {w x : T} (fresh : x ∉ P) :
    tailMiss P w + (if overlap w x = 0 then 1 else 0) = tailMiss (insert x P) w := by
  unfold tailMiss
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun t => fresh (mem_filter.mp t).1)]
  · rw [add_zero]

theorem step_ok {P Q L : Finset T} {g : T → Fin 6} {cur : List T} {x : T}
    {cand : List Item} {b : Nat}
    (lab : Labeled (insert x P ∪ Q) g)
    (dis : Disjoint (insert x P) Q)
    (fresh : x ∉ P)
    (candOK : ∀ w ∈ Q, ∃ i ∈ cand, i.row = pack w ∧ i.full = tailMiss P w)
    (same : ∀ w ∈ L, labelSet (insert x P) g w = insert x cur.toFinset)
    (diff : ∀ w ∈ Q, w ∉ L → labelSet (insert x P) g w = ∅)
    (nd : (x::cur).Nodup)
    (ord : ∀ w ∈ L, key x < key w)
    (cheap : (∑ w ∈ Q, misses (insert x P) g w) ≤ b) :
    ∀ w ∈ Q, ∃ i ∈ cand.filterMap (step (pack x) (cur.map pack) cur.length L.card b),
      i.row = pack w ∧ i.full = tailMiss (insert x P) w ∧
      i.low ≤ misses (insert x P) g w ∧ (w ∈ L → i.here = true) := by
  intro w hw
  obtain ⟨i,hi,iw,ic⟩ := candOK w hw
  have freshW : w ∉ insert x P := disjoint_left.mp dis.symm hw
  have sub : insert w (insert x P) ⊆ insert x P ∪ Q :=
    insert_subset (mem_union_right _ hw) subset_union_left
  have labW : Labeled (insert w (insert x P)) g :=
    ⟨fun _ h => lab.labels _ (sub h),fun _ h _ k => lab.sparse _ (sub h) _ (sub k)⟩
  have disc := discountExact labW freshW
  have bound := (single_le_sum (f:=misses (insert x P) g)
    (fun _ _ => Nat.zero_le _) hw).trans cheap
  have xP : x ∈ insert x P := mem_insert_self _ _
  have hitBound : overlap w x ≤ 1 := by
    have h := lab.sparse _ (mem_union_right _ hw) _ (mem_union_left _ xP)
      (fun e => freshW (e.symm ▸ xP))
    unfold score at h
    omega
  let can : Bool := decide (L.card > 0) && overlap w x == 0 &&
    fits (cur.map pack) (key x + 1) (pack w)
  have allow (wl : w ∈ L) : can = true := by
    have sep (v : T) (hv : v ∈ insert x cur.toFinset) : overlap w v = 0 := by
      rw [←same w wl] at hv
      obtain ⟨vp,eq⟩ := mem_filter.mp hv
      exact disjointTails lab (mem_union_right _ hw) (mem_union_left _ vp)
        (fun e => freshW (e.symm ▸ vp)) eq
    simp only [can,Bool.and_eq_true]
    refine ⟨⟨decide_eq_true
      (card_pos.mpr ⟨w,wl⟩),beq_iff_eq.mpr (sep x (mem_insert_self _ _))⟩,?_⟩
    exact fits_ok (ord w wl) fun y hy => sep y (mem_insert_of_mem (List.mem_toFinset.mpr hy))
  let full := tailMiss (insert x P) w
  let low := if can then full - (cur.length + 1) else full
  have lower : low ≤ misses (insert x P) g w := by
    unfold low full
    by_cases wl : w ∈ L
    · have ne : x ∉ cur.toFinset := fun h =>
        (List.nodup_cons.mp nd).1 (List.mem_toFinset.mp h)
      rw [same w wl,card_insert_of_notMem ne,
        List.toFinset_card_of_nodup (List.nodup_cons.mp nd).2] at disc
      rw [ite_eq_left (allow wl)]
      omega
    · rw [diff w hw wl,card_empty] at disc
      split <;> omega
  refine ⟨⟨pack w,full,low,can⟩,List.mem_filterMap.mpr ⟨i,hi,?_⟩,rfl,rfl,lower,allow⟩
  have eq : hit (pack w) (pack x) = overlap w x := agr_eq w x
  simp only [step,iw,ic,eq,ite_eq_right (show ¬overlap w x > 1 by omega),tailMiss_insert fresh]
  exact ite_eq_left (lower.trans bound)

end Packing43.Run
#print axioms Packing43.Run.step_ok
