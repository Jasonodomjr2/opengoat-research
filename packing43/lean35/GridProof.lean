import GridCheck
import GridBandProof
import GridPaintProof

/- Jasonodomjr2 with ChatGPT. For each binary branch, the chosen row
   either belongs to the unknown completion or may be discarded. The
   mask records a superset of remaining rows, sufficient for every
   terminal bound. -/
namespace Packing43.Mixed
open Finset

private theorem eraseBit_ok (m : ℕ) (v w : TRow) (hv : allowed v) (hw : allowed w)
    (ne : v ≠ w) (hit : m.testBit (idNum w) = true) :
    (eraseBit m v).testBit (idNum w) = true := by
  have neq : idNum v ≠ idNum w := fun e => ne (idNum_inj hv hw e)
  rw [eraseBit, Nat.testBit_and, Nat.testBit_xor, usable_ok w hw, hit,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_false neq]
  rfl

private theorem candidates_ok {D : Finset TRow} {T : Finset TRow} (h : GridSeed D T)
    (w : TRow) (hw : w ∈ T) (E : List TRow) (sub : E.toFinset ⊆ D) :
    (candidates E).testBit (idNum w) = true := by
  have aw := h.good w (mem_union_right _ hw)
  induction E with
  | nil => exact usable_ok w aw
  | cons v vs ih =>
    rw [List.toFinset_cons,insert_subset_iff] at sub
    rw [candidates,Nat.testBit_and,Bool.and_eq_true,adj_ok v w
       (h.good v (mem_union_left _ sub.1)) aw]
    exact ⟨h.sparse v (mem_union_left _ sub.1) w (mem_union_right _ hw)
      (by rintro rfl; exact disjoint_left.mp h.separate sub.1 hw),ih sub.2⟩

variable {D : List TRow} {T : Finset TRow}

theorem audit_sound (h : GridSeed D.toFinset T) (hn : D.Nodup)
    (p : Plan) (s : Finset TRow) (sub : s ⊆ T)
    (m n : ℕ) (L : List TRow) (past : L.toFinset ⊆ T)
    (count : s.card = n) (hm : ∀ w ∈ s, m.testBit (idNum w) = true)
    (test : audit D p m n L = true) : False := by
  induction p generalizing s m n L with
  | few =>
    have sz := h.count
    have sm := card_le_card sub
    have bd := gridThin_ok h sub 18 m (by omega) hm
    rw [audit,decide_eq_true_eq] at test
    omega
  | cap t =>
    have bd := cap_ok h sub m hm D rfl hn t
    have bound : (∑ w ∈ s, min (gridMiss D.toFinset w) t) ≤ 3 :=
      le_trans (sum_le_sum fun _ _ => min_le_left _ _) ((sum_le_sum_of_subset sub).trans h.cut)
    rw [count] at bd
    rw [audit,decide_eq_true_eq] at test
    omega
  | band k q data =>
    have bd := bandLimit_ok h sub m hm D rfl hn k q data
    have bound : (∑ w ∈ s, gridMiss D.toFinset w) ≤ 3 :=
      (sum_le_sum_of_subset sub).trans h.cut
    rw [count] at bd
    rw [audit,decide_eq_true_eq] at test
    omega
  | paint order =>
    exact paintTest_ok h past order test
  | split v yes no iy ino =>
    rw [audit,Bool.and_eq_true] at test
    by_cases hv : v.row ∈ s
    · refine iy (s.erase v.row) ((erase_subset _ _).trans sub) (m &&& adj v.row) (n-1)
        (v.row :: L) ?_ ?_ ?_ test.1
      · rw [List.toFinset_cons,insert_subset_iff]
        exact ⟨sub hv,past⟩
      · rw [card_erase_of_mem hv,count]
      · intro w hw
        obtain ⟨ne,hw⟩ := mem_erase.mp hw
        rw [Nat.testBit_and,Bool.and_eq_true,adj_ok v.row w v.good
          (h.good w (mem_union_right _ (sub hw)))]
        exact ⟨hm w hw,h.sparse v.row (mem_union_right _ (sub hv))
          w (mem_union_right _ (sub hw)) ne.symm⟩
    · refine ino s sub (eraseBit m v.row) n L past count ?_ test.2
      intro w hw
      exact eraseBit_ok m v.row w v.good (h.good w (mem_union_right _ (sub hw)))
        (by rintro e; exact hv (e.symm ▸ hw)) (hm w hw)

theorem exclude (h : GridSeed D.toFinset T) (p : Plan) (test : verify D p = true) : False := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at test
  have nd : D.Nodup := List.Nodup.of_map idNum test.1
  have size := h.count
  have eq := List.toFinset_card_of_nodup nd
  refine audit_sound h nd p T (Subset.refl _) (candidates D) _ []
    (by simp) (by omega) ?_ test.2
  exact fun w hw => candidates_ok h w hw D (Subset.refl _)

theorem rejectBlocked {a : Array (List TRow)} (ha : Blocked a.toList) : GridReject a := by
  intro d hd T h
  obtain ⟨p,ok⟩ := ha d (Array.mem_def.mp hd)
  exact exclude h p ok

end Packing43.Mixed
#print axioms Packing43.Mixed.rejectBlocked

