import GridPaint
import Mathlib.Tactic.FinCases

/- Jasonodomjr2 with ChatGPT. A valid labeling gives a surviving
   path in the paint test, so rejection excludes the seed. -/
namespace Packing43.Mixed
open Finset Seeds

namespace Paint

theorem bits_mem (f : Fin 6 → Fin 38) (n : ℕ)
    (h : (bits f positions).testBit n = true) :
    ∃ z ∈ (univ.erase (0 : Fin 6)).image f, z.val = n := by
  have mem (is : List (Fin 6)) (hi : (bits f is).testBit n = true) :
      ∃ i ∈ is, (f i).val = n := by
    induction is with
    | nil => simp [bits] at hi
    | cons i is ih =>
      rw [bits,Nat.testBit_or,Bool.or_eq_true,bit,Nat.one_shiftLeft,Nat.testBit_two_pow,
        decide_eq_true_eq] at hi
      rcases hi with h|h
      · exact ⟨i,List.mem_cons_self,h⟩
      obtain ⟨j,hj,e⟩ := ih h
      exact ⟨j,List.mem_cons_of_mem i hj,e⟩
  obtain ⟨i,hi,e⟩ := mem _ h
  have eq : positions.toFinset = univ.erase (0 : Fin 6) := by decide
  exact ⟨f i,mem_image_of_mem _ (by rw [←eq]; exact List.mem_toFinset.mpr hi),e⟩

private theorem add_bit (f : Fin 6 → Fin 38) (z : Fin 38) (n : ℕ)
    (h : (bit z ||| bits f positions).testBit n = true) :
    ∃ v ∈ insert z ((univ.erase (0 : Fin 6)).image f), v.val = n := by
  rw [Nat.testBit_or,Bool.or_eq_true,bit,Nat.one_shiftLeft,Nat.testBit_two_pow,
    decide_eq_true_eq] at h
  rcases h with e|h
  · exact ⟨z,mem_insert_self _ _,e⟩
  obtain ⟨v,hv,e⟩ := bits_mem f n h
  exact ⟨v,mem_insert_of_mem hv,e⟩

theorem code_mem (w : TRow) (nr : ¬rareRow w) (n : ℕ)
    (h : (code w).testBit n = true) : ∃ z ∈ chart w, z.val = n := by
  rcases w with ⟨t,w⟩
  fin_cases t <;> simp [code,chart,rareRow] at nr h ⊢
  · rw [ite_eq_right nr]
    exact add_bit (fun i => loc i (w i)) (loc 0 (w 0)) n (by simpa using h)
  · simpa [direct] using add_bit (fun i => loc i (w i)) 37 n (by simpa using h)
  · simpa [transpose] using add_bit (fun i => loc (w i) i) 36 n (by simpa using h)

theorem empty {w v : TRow} (ww : ¬rareRow w) (vv : ¬rareRow v)
    (sep : (chart w ∩ chart v).card = 0) : code w &&& code v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [Bool.and_eq_true] at h
  obtain ⟨a,b⟩ := h
  obtain ⟨x,hx,ex⟩ := code_mem w ww n a
  obtain ⟨y,hy,ey⟩ := code_mem v vv n b
  have xy : x = y := Fin.ext (ex.trans ey.symm)
  exact card_ne_zero.mpr ⟨x,mem_inter.mpr ⟨hx,xy.symm ▸ hy⟩⟩ sep


private theorem check_ok {T : Finset TRow} (g : TRow → Label)
    (valid : ∀ w ∈ T, ∀ v ∈ T, ¬rareRow w → ¬rareRow v → w ≠ v → g w = g v →
      (chart w ∩ chart v).card = 0)
    (L : List TRow) (seen : List (ℕ × Label))
    (rows : ∀ w ∈ L, w ∈ T ∧ ¬rareRow w)
    (prior : ∀ a ∈ seen, ∃ w ∈ T, ¬rareRow w ∧ a = (code w,g w))
    (yes : check (L.map code) seen = true) : False := by
  induction L generalizing seen with
  | nil => contradiction
  | cons w ws ih =>
    rw [List.map_cons,check,List.all_eq_true] at yes
    have all : ∀ t : Label, t ∈ ([0,1,2] : List Label) := by decide
    have h := yes (g w) (all _)
    obtain ⟨hw,nw⟩ := rows w List.mem_cons_self
    rw [Bool.or_eq_true] at h
    rcases h with bad|next
    · obtain ⟨a,ha,clash⟩ := List.any_eq_true.mp bad
      obtain ⟨v,hv,nv,rfl⟩ := prior a ha
      simp only [conflict,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at clash
      have neq : w ≠ v := fun eq => clash.1.2 (congrArg code eq)
      exact clash.2 (empty nw nv (valid w hw v hv nw nv neq clash.1.1))
    refine ih _ (fun v hv => rows v (List.mem_cons_of_mem _ hv)) ?_ next
    intro a ha
    rcases List.mem_cons.mp ha with e|e
    · exact ⟨w,hw,nw,e⟩
    exact prior a e
end Paint

theorem paintTest_ok {D T : Finset TRow} (h : GridSeed D T) {L : List TRow}
    (sub : L.toFinset ⊆ T) (order : List ℕ) (ok : paintTest L order = true) : False := by
  obtain ⟨g,good⟩ := h.paint
  let W := order.map fun i => L.getD i default
  change ((_ && W.all Paint.ordinary) && Paint.check (W.map Paint.code) []) = true at ok
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  refine Paint.check_ok g good W [] ?_ (by simp) ok.2
  intro w hw
  refine ⟨sub (List.mem_toFinset.mpr ?_),?_⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (ok.1.1 i hi)]
    exact List.getElem_mem _
  · have := ok.1.2 w hw
    rintro ⟨a,b⟩
    simp [Paint.ordinary,a,b] at this

end Packing43.Mixed
#print axioms Packing43.Mixed.paintTest_ok
