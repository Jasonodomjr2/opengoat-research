import CompactReduction
import PEqualNP.Outside.L_lib_7447
import PEqualNP.Outside.L_lib_7483

namespace OpenGoat.PinTemplates
open PEqualNP.UniformTemplate OpenGoat.CompactColoring

/-- No three vertices in the graph are pairwise adjacent. -/
def TriangleFree (n m : Nat) : Prop :=
  ∀ a b c : Fin n, adj m a b = true → adj m a c = true → adj m b c = true → False

section
open PEqualNP.Outside.L_lib_7447_aux

private def Quiet (n m : Nat) (s : St) : Prop := s.D = false ∧
  ∀ x y, x < n → y < n →
    (s.S x y = true → x = y ∧ nb n m s.p x = true) ∧ s.O x y = false

private theorem step_quiet {n m : Nat} (hf : TriangleFree n m) {s : St}
    (inv : Quiet n m s) : Quiet n m (stepA n m s) := by
  obtain ⟨hd,h⟩ := inv
  have tri {a b : Nat} (ha : a < n) (hb : b < n) (pa : nb n m s.p a = true)
      (pb : nb n m s.p b = true) (ab : adj m a b = true) : False := by
    simp only [nb,Bool.and_eq_true,decide_eq_true_eq] at pa pb
    exact hf ⟨s.p,pa.1⟩ ⟨a,ha⟩ ⟨b,hb⟩ ((adj_swap m s.p a).trans pa.2)
      ((adj_swap m s.p b).trans pb.2) ab
  have noO (x y) (hx : x < n) (hy : y < n) : O1 n m s.p s.S s.O x y = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    simp only [O1,Bool.or_eq_true,Bool.and_eq_true,oz,List.any_eq_true,List.mem_range] at bad
    rcases bad with ((ho | ⟨⟨px,py⟩,xy⟩) | ⟨py,v,hv,sv,vy⟩)
    · simp [(h x y hx hy).2] at ho
    · exact tri hx hy px py xy
    · obtain ⟨rfl,px⟩ := (h x v hx hv).1 sv
      exact tri hx hy px py vy
  have onlyS (x y) (hx : x < n) (hy : y < n) (hs : S1 n m s.p s.S s.O x y = true) :
      x = y ∧ nb n m s.p x = true := by
    simp only [S1,Bool.or_eq_true,Bool.and_eq_true,oz,List.any_eq_true,List.mem_range,beq_iff_eq] at hs
    rcases hs with (hs|⟨px,xy⟩)|⟨_,v,hv,ho,_⟩
    · exact (h x y hx hy).1 hs
    · exact ⟨xy,px⟩
    · simp [(h x v hx hv).2] at ho
  constructor
  · change (s.D || dd n m s.p s.S s.O) = false
    rw [hd,Bool.false_or,dd,List.any_eq_false]
    intro x hx
    simp [noO x x (List.mem_range.mp hx) (List.mem_range.mp hx)]
  · intro x y hx hy
    cases hc : chg n m s.p s.S s.O
    · simp [stepA,hc]
    · simpa [stepA,hc] using And.intro (onlyS x y hx hy) (noO x y hx hy)

/-- The actual 57-rule code accepts every nonempty triangle-free graph. -/
theorem onePin_accepts {n m} (hn : 0 < n) (hf : TriangleFree n m) : answer n 3 m T = true := by
  have allq (j : Nat) : Quiet n m ((stepA n m)^[j] st0) := by
    induction j with
    | zero => exact ⟨rfl,by simp [st0]⟩
    | succ j ih => rw [Function.iterate_succ_apply']; exact step_quiet hf ih
  rw [answer_eq n m hn,(allq _).1]; rfl
end

section
open PEqualNP.Outside.L_lib_7483

private def SparseState (n m : Nat) (s : List Nat) : Prop :=
  (∃ P : Fin n → Prop, ∀ x y z, Holds s 23 x y z ↔ P x) ∧
  (∀ x y z : Fin n, Holds s 46 x y z → x = y) ∧
  (∀ x y z : Fin n, Holds s 52 x y z → adj m x y = true)

private theorem sparse_step {n m : Nat} (hf : TriangleFree n m) {s : List Nat}
    (hs : SparseState n m s) : SparseState n m (PEqualNP.UniformTemplate.round n 3 m template s) := by
  obtain ⟨⟨P,hP⟩,equal,distinct⟩ := hs
  obtain ⟨S,hS,unique⟩ := seed_step (m := m) P hP
  have eq9 {x y z : Fin n} (h : Mark m s 9 x y z) : x = y := by
    rw [row9,row2,row4] at h
    exact h.elim (equal x y z) id
  have ne10 {x y z : Fin n} (h : Mark m s 10 x y z) : adj m x y = true := by
    rw [row10,row3,row8] at h
    exact h.elim (distinct x y z) id
  have near {x y z : Fin n} (h : Mark m s 25 x y z) : ∃ u, S u ∧ adj m u y = true := by
    simp only [row25,row24,hS] at h
    obtain ⟨u,hu,he⟩ := h
    exact ⟨u,hu,ne10 he⟩
  have near27 {x y z : Fin n} (h : Mark m s 27 x y z) : ∃ u, S u ∧ adj m u x = true := by
    simp only [row27,row26,row4] at h
    obtain ⟨_,rfl,h⟩ := h
    exact near h
  have near29 {x y z : Fin n} (h : Mark m s 29 x y z) : ∃ u, S u ∧ adj m u z = true := by
    simp only [row29,row28,row6] at h
    obtain ⟨_,rfl,h⟩ := h
    exact near h
  have eq31 {x y z : Fin n} (h : Mark m s 31 x y z) : x = z := by
    simp only [row31,row30,row6] at h
    obtain ⟨_,rfl,h⟩ := h; exact eq9 h
  have eq33 {x y z : Fin n} (h : Mark m s 33 x y z) : z = y := by
    simp only [row33,row32,row5] at h
    obtain ⟨_,rfl,h⟩ := h; exact eq9 h
  have ne35 {x y z : Fin n} (h : Mark m s 35 x y z) : adj m x z = true := by
    simp only [row35,row34,row6] at h
    obtain ⟨_,rfl,h⟩ := h; exact ne10 h
  have ne37 {x y z : Fin n} (h : Mark m s 37 x y z) : adj m z y = true := by
    simp only [row37,row36,row5] at h
    obtain ⟨_,rfl,h⟩ := h; exact ne10 h
  refine ⟨⟨S,hS⟩, ?_, ?_⟩
  · intro x y z h
    simp only [row46,row45,row39,row38,row44,row43,row42,row41,row40] at h
    rcases h with h | ⟨v,hx,hy⟩ | ⟨⟨hx,_⟩,v,hv,hxv,_⟩
    · exact eq9 h
    · exact (eq31 hx).trans (eq33 hy)
    · obtain ⟨a,ha,ax⟩ := near27 hx
      obtain ⟨b,hb,bv⟩ := near29 hv
      obtain rfl := unique a b ha hb
      exact (hf a x v ax bv (ne35 hxv)).elim
  · intro x y z h
    simp only [row52,row51,row48,row47,row50,row49] at h
    rcases h with h | ⟨v,hx,hy⟩ | ⟨v,hx,hy⟩
    · exact ne10 h
    · exact (eq31 hx) ▸ ne37 hy
    · exact (eq33 hy) ▸ ne35 hx

set_option maxHeartbeats 1500000 in
private theorem full_of_sparse {n m : Nat} (hn : 0 < n) {s : List Nat}
    (hs : SparseState n m (PEqualNP.UniformTemplate.round n 3 m template s)) :
    getRel (PEqualNP.UniformTemplate.round n 3 m template s) 54 = 2^(n^3)-1 := by
  let o := PEqualNP.UniformTemplate.round n 3 m template s
  have emptyConflict : getRel o 53 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro t; simp only [Nat.zero_testBit]
    by_cases ht : t < n^3
    · obtain ⟨x,y,z,rfl⟩ := pack_surj hn ht
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨hxy,hne⟩ := row53.mp (show Mark m s 53 x y z from h)
      have hd : adj m x y = true := hs.2.2 x y z hne
      rw [row4.mp hxy] at hd
      simp [adj] at hd
    · rw [show getRel o 53 = getRel o 4 &&& getRel o 52 from
          row_eq n m s 53 (.and 4 52) rfl rfl (by decide),
          Nat.testBit_and, show getRel o 4 = _ from row_eq n m s 4 (.eq 1 2) rfl rfl (by decide)]
      simp [evalRule,testBit_maskOf,ht]
  change getRel o 54 = _
  rw [show getRel o 54 = (2^(n^3)-1) ^^^ getRel o 53 from
    row_eq n m s 54 (.not 53) rfl rfl (by decide), emptyConflict,Nat.xor_zero]

set_option maxHeartbeats 1600000 in
/-- The actual 54-rule code also accepts every nonempty triangle-free graph. -/
theorem secondPin_accepts {n m} (hn : 0 < n) (hf : TriangleFree n m) :
    answer n 3 m template = true := by
  have last (j : Nat) (s : List Nat) (hs : SparseState n m s) :
      getRel (iter n 3 m template (j+1) s) 54 = 2^(n^3)-1 := by
    induction j generalizing s with
    | zero =>
      rw [iter,iter]
      exact full_of_sparse (m := m) (s := s) hn (sparse_step hf hs)
    | succ j ih => rw [iter]; exact ih _ (sparse_step hf hs)
  let initial : List Nat := template.map fun _ => 0
  have clear (i : Nat) : getRel initial i = 0 := by
    simp only [getRel, initial, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases template[i-1]? <;> rfl
  have ini : SparseState n m initial := by
    refine ⟨⟨fun _ => False,?_⟩,?_,?_⟩ <;> simp [Holds,clear]
  unfold answer
  rw [show template.length = 54 from rfl,beq_iff_eq]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (show 0 < 54*n^3 by positivity))
  rw [hj]; exact last j _ ini
end

end OpenGoat.PinTemplates
