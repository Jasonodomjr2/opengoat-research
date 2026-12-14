import PurePlan
import Terminal24Proof

/- Jasonodomjr2 with ChatGPT. Two derangements sharing a center
   force a missed pair whenever the endpoints agree in a coordinate.
   The certificate reserves both orientations of both edges to prevent
   counting a miss twice, even across paths with different centers. -/
namespace Packing43.Sparse.Packing
open Finset Seeds

variable {T : Finset Tail} {g : Tail → Fin 6} {L : List Tail}

private def positions (L : List Tail) (w v : Tail) :=
  (L.idxOf w)*16 + L.idxOf v

private def available (T : Finset Tail) (g : Tail → Fin 6)
    (L : List Tail) (used : ℕ) :=
  (T ×ˢ T).filter fun e =>
    score g e.1 e.2 = 0 ∧ used.testBit (positions L e.1 e.2) = false

private theorem available_zero (T : Finset Tail) (g : Tail → Fin 6)
    (L : List Tail) : (available T g L 0).card = price T g := by
  simp only [available,Nat.zero_testBit,and_true,card_filter,sum_product,price,misses]

private theorem reserve {w v : Tail} (hw : w ∈ T) (hv : v ∈ T) (ne : w ≠ v)
    (hit : score g w v = 0) {used bits : ℕ} (clean : used &&& bits = 0)
    (fwd : bits.testBit (positions L w v) = true)
    (rev : bits.testBit (positions L v w) = true) :
    (available T g L (used ||| bits)).card + 2 ≤ (available T g L used).card := by
  let A := available T g L (used ||| bits)
  let B := available T g L used
  have unused (i : ℕ) (h : bits.testBit i = true) : used.testBit i = false := by
    have e := congrArg (fun m => Nat.testBit m i) clean
    simpa only [Nat.testBit_and,h,Bool.and_true,Nat.zero_testBit] using e
  have sub : A ⊆ B := by
    intro e he
    obtain ⟨m,p,h⟩ := mem_filter.mp he
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at h
    exact mem_filter.mpr ⟨m,p,h.1⟩
  have a : (w,v) ∈ B :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hw,hv⟩,hit,unused _ fwd⟩
  have b : (v,w) ∈ B :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hv,hw⟩,(symmetricScore g v w).trans hit,unused _ rev⟩
  have out₁ : (v,w) ∉ A := by
    simp [A,available,Nat.testBit_or,rev]
  have out₂ : (w,v) ∉ insert (v,w) A := by
    simp [A,available,Nat.testBit_or,fwd,ne]
  have both := card_le_card (insert_subset a (insert_subset b sub))
  rw [card_insert_of_notMem out₂,card_insert_of_notMem out₁] at both
  exact both

private theorem item_eq (i : ℕ) (hi : i < L.length) : item L i = L[i] := by
  rw [item,List.getD_eq_getElem?_getD,List.getD_getElem?,dite_eq_left hi]

private theorem reserve_slots (nd : L.Nodup) (sub : L.toFinset ⊆ T)
    (i j k : ℕ) (hi : i < L.length) (hj : j < L.length)
    (hit : score g (item L i) (item L j) = 0)
    {used : ℕ} (clean : used &&& slots i j k = 0) :
    (available T g L (used ||| slots i j k)).card + 2 ≤ (available T g L used).card := by
  rw [item_eq i hi,item_eq j hj] at hit
  have ne : L[i] ≠ L[j] := by
    intro h
    rw [score,h,ite_eq_left rfl] at hit
    omega
  have one (a b : ℕ) : (arc a b).testBit (a*16+b) = true := by
    rw [arc,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true rfl]
  refine reserve (sub (List.mem_toFinset.mpr (List.getElem_mem hi)))
    (sub (List.mem_toFinset.mpr (List.getElem_mem hj))) ne hit clean ?_ ?_
  · simp only [positions,nd.idxOf_getElem i hi,nd.idxOf_getElem j hj,
      slots,Nat.testBit_or,one,Bool.true_or]
  · simp only [positions,nd.idxOf_getElem i hi,nd.idxOf_getElem j hj,
      slots,Nat.testBit_or,one,Bool.or_true,Bool.true_or]

private theorem reserve_path (lab : Labeled T g) (nd : L.Nodup) (sub : L.toFinset ⊆ T)
    (i j k : ℕ) (hi : i < L.length) (hj : j < L.length) (hk : k < L.length) (ne : j ≠ k)
    {used : ℕ} (clean : used &&& slots i j k = 0)
    (ij : noAgreement (item L i) (item L j) = true)
    (ik : noAgreement (item L i) (item L k) = true)
    (jk : noAgreement (item L j) (item L k) = false) :
    (available T g L (used ||| slots i j k)).card + 2 ≤ (available T g L used).card := by
  have diff : item L j ≠ item L k := by
    rw [item_eq j hj,item_eq k hk]
    exact fun e => ne (nd.getElem_inj_iff.mp e)
  have distinct : g (item L j) ≠ g (item L k) := by
    intro eq
    have mj : item L j ∈ T := sub (List.mem_toFinset.mpr (by rw [item_eq j hj];exact List.getElem_mem _))
    have mk : item L k ∈ T := sub (List.mem_toFinset.mpr (by rw [item_eq k hk];exact List.getElem_mem _))
    have lim := lab.sparse _ mj _ mk diff
    rw [score,ite_eq_left eq] at lim
    have h := (noAgreement_iff (item L j) (item L k)).mpr (by omega)
    simp [jk] at h
  by_cases e : g (item L i) = g (item L j)
  · have ne' : g (item L i) ≠ g (item L k) := fun h => distinct (e.symm.trans h)
    have swap : slots i j k = slots i k j := by rw [slots,slots,Nat.or_comm]
    rw [swap] at clean ⊢
    apply reserve_slots nd sub i k j hi hk _ clean
    rw [score,ite_eq_right ne',(noAgreement_iff _ _).mp ik]
  apply reserve_slots nd sub i j k hi hj _ clean
  rw [score,ite_eq_right e,(noAgreement_iff _ _).mp ij]

private theorem wedge_bound (lab : Labeled T g) (nd : L.Nodup) (sub : L.toFinset ⊆ T)
    (q x used : ℕ) (ok : wedges L q x used = true) :
    2*q ≤ (available T g L used).card := by
  induction q generalizing x used with
  | zero => simp
  | succ q ih =>
    simp only [wedges,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq,
      Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hi,hj⟩,hk⟩,ne⟩,clean⟩,ij⟩,ik⟩,jk⟩,rest⟩ := ok
    have inc := reserve_path lab nd sub _ _ _ hi hj hk ne clean ij ik jk
    have step := ih _ _ rest
    omega

theorem wedges_ok (lab : Labeled T g) (nd : L.Nodup) (sub : L.toFinset ⊆ T)
    (q x : ℕ) (ok : wedges L q x 0 = true) : 2*q ≤ price T g := by
  rw [← available_zero T g L]
  exact wedge_bound lab nd sub q x 0 ok

end Packing43.Sparse.Packing
#print axioms Packing43.Sparse.Packing.wedges_ok

