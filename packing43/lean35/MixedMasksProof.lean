import MixedMaskChecks

/- Jasonodomjr2 with ChatGPT. Convert the exhaustive kernel checks
   into pointwise specifications, and verify the mask recurrence. -/
namespace Packing43.Mixed
open Finset Seeds
namespace CheckMask

set_option maxHeartbeats 800000

private theorem mkRowOf (w : TRow) (hw : allowed w) :
    mkRow w.1 (w.2 1) (w.2 2) (w.2 3) (w.2 4) (w.2 5) = w := by
  refine Prod.ext rfl ?_
  funext i
  fin_cases i
  · change (if w.1 = 0 then (⟨(15 - ((w.2 1).val + (w.2 2).val + (w.2 3).val +
      (w.2 4).val + (w.2 5).val)) % 6, by omega⟩ : Fin 6) else 0) = w.2 0
    by_cases h : w.1 = 0
    · rw [ite_eq_left h]
      rw [allowed, ite_eq_left h] at hw
      let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective w.2 ⟨hw, Finite.surjective_of_injective hw⟩
      have total : (∑ j, (w.2 j).val) = ∑ j : Fin 6, j.val := Equiv.sum_comp e Fin.val
      rw [show (univ : Finset (Fin 6)) = {0,1,2,3,4,5} by decide] at total
      simp at total
      apply Fin.ext
      dsimp
      omega
    · rw [ite_eq_right h]
      rw [allowed, ite_eq_right h] at hw
      exact hw.1.symm
  all_goals rfl

private theorem distinctOf (w : TRow) (hw : allowed w) :
    distinct (w.2 1) (w.2 2) (w.2 3) (w.2 4) (w.2 5) = true := by
  have inj : ∀ i j, i ≠ 0 → j ≠ 0 → w.2 i = w.2 j → i = j := by
    unfold allowed at hw
    split at hw
    · exact fun _ _ _ _ eq => hw eq
    · exact hw.2
  have diff (i j : Fin 6) (hi : i ≠ 0) (hj : j ≠ 0) (ne : i ≠ j) :
      w.2 i ≠ w.2 j := fun eq => ne (inj i j hi hj eq)
  simp only [distinct, Bool.and_eq_true, bne_iff_ne]
  repeat' first | exact diff _ _ (by decide) (by decide) (by decide) | constructor

theorem correctness (w : TRow) (hw : allowed w) :
    (idNum w < 2160 ∧ decoded (idNum w) = code w) ∧
    ∀ i, (MCell i).testBit (idNum w) = (chartList w).contains i := by
  have t := checked w.1 (w.2 1)
  simp only [run, List.all_eq_true] at t
  specialize t (w.2 2) (by simp) (w.2 3) (by simp) (w.2 4) (by simp) (w.2 5) (by simp)
  rw [distinctOf w hw, mkRowOf w hw] at t
  have ht : probe w = true := t
  simp only [probe, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ht
  exact ⟨ht.1, fun i => ht.2 i (by simp)⟩

theorem code_inj {u v : TRow} (eq : code u = code v) : u = v := by
  unfold code at eq
  apply Prod.ext
  · apply Fin.ext
    omega
  · funext i
    fin_cases i
    · change u.2 0 = v.2 0
      apply Fin.ext
      omega
    · change u.2 1 = v.2 1
      apply Fin.ext
      omega
    · change u.2 2 = v.2 2
      apply Fin.ext
      omega
    · change u.2 3 = v.2 3
      apply Fin.ext
      omega
    · change u.2 4 = v.2 4
      apply Fin.ext
      omega
    · change u.2 5 = v.2 5
      apply Fin.ext
      omega

end CheckMask

open CheckMask

theorem idNum_inj {u v : TRow} (hu : allowed u) (hv : allowed v)
    (eq : idNum u = idNum v) : u = v :=
  code_inj ((correctness u hu).1.2.symm.trans
    ((congrArg decoded eq).trans (correctness v hv).1.2))

set_option exponentiation.threshold 2200 in
theorem allRows_ok (w : TRow) (hw : allowed w) :
    allRows.testBit (idNum w) = true := by
  rw [allRows, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (correctness w hw).1.1

theorem usable_ok (w : TRow) (hw : allowed w) :
    usable.testBit (idNum w) = true := allRows_ok w hw


theorem idNum_lt (w : TRow) (hw : allowed w) : idNum w < 2160 :=
  (correctness w hw).1.1

theorem chartList_finset (w : TRow) : (chartList w).toFinset = chart w := by
  have ce : coords.toFinset = univ.erase (0 : Fin 6) := by decide
  have cm (f : Fin 6 → Fin 38) :
      (coords.map f).toFinset = (univ.erase (0 : Fin 6)).image f := by
    rw [← ce]
    ext i
    simp
  unfold chartList chart direct transpose
  dsimp only
  split_ifs <;> simp only [List.toFinset_cons,cm]

theorem chartList_nodup (w : TRow) : (chartList w).Nodup := by
  have nd : coords.Nodup := by decide
  have d : (coords.map fun i => loc i (w.2 i)).Nodup :=
    nd.map (fun _ _ h => (loc_inj h).1)
  have t : (coords.map fun j => loc (w.2 j) j).Nodup :=
    nd.map (fun _ _ h => (loc_inj h).2)
  have n36 (i j : Fin 6) : loc i j ≠ 36 := by
    have := loc_small i j
    omega
  have n37 (i j : Fin 6) : loc i j ≠ 37 := by
    have := loc_small i j
    omega
  have init : loc 0 (w.2 0) ∉ coords.map fun i => loc i (w.2 i) := by
    intro h
    obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    have eq := (loc_inj he).1
    exact (show (0 : Fin 6) ∉ coords by decide) (eq ▸ hi)
  unfold chartList
  dsimp only
  split_ifs
  · exact List.nodup_cons.mpr ⟨by simp [n36], List.nodup_cons.mpr ⟨by simp [n37], d⟩⟩
  · exact List.nodup_cons.mpr ⟨init, d⟩
  · exact List.nodup_cons.mpr ⟨by simp [n37], d⟩
  · exact List.nodup_cons.mpr ⟨by simp [n36], t⟩

theorem MCell_ok (i : Fin 38) (w : TRow) (hw : allowed w) :
    (MCell i).testBit (idNum w) = true ↔ i ∈ chart w := by
  rw [(correctness w hw).2, List.contains_iff_mem, ← List.mem_toFinset, chartList_finset]

private theorem compare_ok (L : List (Fin 38)) (nd : L.Nodup) (v : TRow) (hv : allowed v) :
    ((compareMasks L).1.testBit (idNum v) = true ↔ (L.toFinset ∩ chart v).card = 0) ∧
    ((compareMasks L).2.testBit (idNum v) = true ↔ (L.toFinset ∩ chart v).card ≤ 1) := by
  induction L with
  | nil => simp [compareMasks, usable_ok v hv]
  | cons i L ih =>
    obtain ⟨n, nd'⟩ := List.nodup_cons.mp nd
    have nm : i ∉ L.toFinset ∩ chart v := fun h => n (List.mem_toFinset.mp (mem_inter.mp h).1)
    have avoid : (allRows ^^^ MCell i).testBit (idNum v) = true ↔ i ∉ chart v := by
      rw [Nat.testBit_xor, allRows_ok v hv, ← MCell_ok i v hv]
      cases (MCell i).testBit (idNum v) <;> decide
    have ⟨a,b⟩ := ih nd'
    simp only [compareMasks,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,
      Bool.or_eq_true,a,b,avoid,List.toFinset_cons]
    by_cases hi : i ∈ chart v
    · rw [Finset.insert_inter_of_mem hi,card_insert_of_notMem nm]
      simp [hi]
    · rw [Finset.insert_inter_of_notMem hi]
      simp only [hi,not_false_eq_true,and_true,true_and]
      omega

theorem adj_ok (w v : TRow) (_hw : allowed w) (hv : allowed v) :
    (adj w).testBit (idNum v) = true ↔ (chart w ∩ chart v).card ≤ 1 := by
  simpa only [adj,chartList_finset] using (compare_ok (chartList w) (chartList_nodup w) v hv).2

theorem der_ok (w v : TRow) (_hw : allowed w) (hv : allowed v) :
    (der w).testBit (idNum v) = true ↔ (chart w ∩ chart v).card = 0 := by
  simpa only [der,chartList_finset] using (compare_ok (chartList w) (chartList_nodup w) v hv).1

end Packing43.Mixed

#print axioms Packing43.Mixed.idNum_inj
#print axioms Packing43.Mixed.usable_ok
#print axioms Packing43.Mixed.MCell_ok
#print axioms Packing43.Mixed.adj_ok
#print axioms Packing43.Mixed.der_ok

