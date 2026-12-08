import DictionaryCover
import SixProfileLift

/- Bridge the checked dictionary cover to the 32-gate statement on physical inputs. -/
namespace OpenGoatSprint
open DictionaryCover
open PEqualNP.Outside.SixProfileLift
open PEqualNP.Represents
set_option maxRecDepth 65536
set_option maxHeartbeats 900000

private theorem bitsetRead (xs : List Nat) (i : Nat) (hi : i < 64) :
    (bitset xs).getLsbD i = decide (i ∈ xs) := by
  have aux (ys : List Nat) (s : BitVec 64) :
      (ys.foldl (fun t k => t ||| ((1 : BitVec 64) <<< k)) s).getLsbD i =
      (s.getLsbD i || decide (i ∈ ys)) := by
    induction ys generalizing s with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons,ih]
      by_cases h : i=y
      · subst y; simp [hi]
      · by_cases lt : i < y
        · simp [hi,h,lt]
        · have pos : i-y ≠ 0 := by omega
          simp [hi,h,lt,pos]
  simpa [bitset] using aux xs 0

private theorem popCard (s : Finset Nat) (bounded : ∀ i ∈ s, i < 64) :
    (bitset s.toList).cpop.toNat = s.card := by
  let f := bitset s.toList
  have countBelow (n : Nat) (hn : n ≤ 64) : f.cpopNatRec n 0 = (s.filter (· < n)).card := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hl : n < 64 := by omega
      have he := ih (by omega)
      rw [BitVec.cpopNatRec_succ,BitVec.cpopNatRec_eq (acc := 0 + _),he]
      have bit : f.getLsbD n = decide (n ∈ s) := by simp [f,bitsetRead _ _ hl]
      rw [bit]
      by_cases h : n ∈ s
      · have e : s.filter (· < n+1) = insert n (s.filter (· < n)) := by
          ext x; by_cases hx : x=n <;> simp [hx,h] ; omega
        rw [e,Finset.card_insert_of_notMem (by simp)]
        simp [h]
      · have e : s.filter (· < n+1) = s.filter (· < n) := by
          ext x; by_cases hx : x=n <;> simp [hx,h] ; omega
        rw [e]
        simp [h]
  have e : s.filter (· < 64) = s := Finset.filter_eq_self.2 bounded
  rw [BitVec.toNat_cpop,countBelow 64 (by decide),e]

private theorem readSubset {x y : BitVec 64} (h : x &&& ~~~y = 0)
    {i : Nat} (hi : i<64) (hx : x.getLsbD i = true) : y.getLsbD i = true := by
  have hj := congrArg (fun v : BitVec 64 => v.getLsbD i) h
  simpa [hi,hx] using hj

private theorem wfZip (ops : List DictionaryCover.Op) (offset : Nat)
    (h : ∀ p ∈ ops.zipIdx offset, p.1.2.1 < 6+p.2 ∧ p.1.2.2 < 6+p.2) :
    Wf (6+offset) ops := by
  induction ops generalizing offset with
  | nil => trivial
  | cons op ops ih =>
    rw [List.zipIdx_cons] at h
    have hh := h (op,offset) (by simp)
    refine ⟨hh.1,hh.2,?_⟩
    apply ih (offset+1)
    intro p hp
    exact h p (List.mem_cons_of_mem _ hp)

private theorem wfAppend (p q : List DictionaryCover.Op) (n : Nat)
    (hp : Wf n p) (hq : Wf (n+p.length) q) : Wf n (p++q) := by
  induction p generalizing n with
  | nil => simpa using hq
  | cons a p ih =>
    refine ⟨hp.1,hp.2.1,ih (n+1) hp.2.2 ?_⟩
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hq

private theorem lenRun (p : List DictionaryCover.Op) (w : List Nat) :
    (run p w).length = w.length + p.length := by
  induction p generalizing w with
  | nil => simp [run]
  | cons a p ih =>
    change (run p (applyOp a w)).length = _
    simp [ih,applyOp,Nat.add_comm,Nat.add_left_comm]

private theorem addMissing (w needs : List Nat)
    (hr : ∀ m ∈ needs, ∃ a ∈ w, ∃ b ∈ w, a ||| b = m) :
    ∃ ps, Wf w.length ps ∧ ps.length = needs.length ∧
      ∀ m ∈ w ++ needs, m ∈ run ps w := by
  induction needs generalizing w with
  | nil => exact ⟨[],trivial,rfl,by simp [run]⟩
  | cons m ns ih =>
    obtain ⟨a,ha,b,hb,hab⟩ := hr m (by simp)
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem ha
    obtain ⟨j,hj,hj'⟩ := List.getElem_of_mem hb
    let op : DictionaryCover.Op := (false,i,j)
    have es : applyOp op w = w ++ [m] := by simp [applyOp,op,List.getD_eq_getElem?_getD,hi,hj,he,hj',hab]
    have h2 : ∀ m' ∈ ns, ∃ a ∈ w++[m], ∃ b ∈ w++[m], a ||| b = m' := by
      intro m' hm'
      obtain ⟨a,ha,b,hb,e⟩ := hr m' (List.mem_cons_of_mem _ hm')
      exact ⟨a,by simp [ha],b,by simp [hb],e⟩
    obtain ⟨ps,hw,hl,hs⟩ := ih (w++[m]) h2
    refine ⟨op::ps,⟨hi,hj,by simpa using hw⟩,by simp [hl],?_⟩
    intro t ht
    change t ∈ run ps (applyOp op w)
    rw [es]
    exact hs t (by simpa [List.mem_append,List.mem_cons,or_assoc] using ht)

private theorem pairFromExtended {m : Nat} {w : List Nat} (nw : m ∉ w)
    (h : m ∈ w ++ w.flatMap (fun a => w.map (fun b => a ||| b))) :
    ∃ a ∈ w, ∃ b ∈ w, a ||| b = m := by
  rcases List.mem_append.mp h with old | pair
  · exact (nw old).elim
  · obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp pair
    exact ⟨a,ha,List.mem_map.mp hb⟩

private theorem supplyAll (M : Fin 8 → Fin 64) : ∃ p, Supplies p M := by
  classical
  let raw := Finset.univ.image (fun j => (M j).val)
  let s := raw.filter (fun m => m ≠ 0 ∧ m ≠ 63)
  let f := bitset s.toList
  have bounded (i) (h : i ∈ s) : i < 64 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    exact (M j).isLt
  have hcard : s.card ≤ 8 := calc
    _ ≤ raw.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_image_le
    _ = 8 := by decide
  have readF (i) (hi : i < 64) : f.getLsbD i = decide (i ∈ s) := by simp [f,bitsetRead _ _ hi]
  have small : f.cpop ≤ 8 := by
    rw [BitVec.le_def,popCard s bounded]; exact hcard
  have proper : f &&& 9223372036854775809 = 0 := by
    have bits : ∀ i : Fin 64, (9223372036854775809 : BitVec 64).getLsbD i.val =
        decide (i.val = 0 ∨ i.val = 63) := by decide
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and,readF i hi,bits ⟨i,hi⟩]
    by_cases h0 : i=0
    · subst i; simp [s]
    by_cases h63 : i=63
    · subst i; simp [s]
    simp [h0,h63]
  obtain ⟨d,hv,ha⟩ := properMaskCover f small proper
  let w := evalCore d.ops
  let ext := w ++ w.flatMap (fun a => w.map (fun b => a ||| b))
  simp only [valid,Bool.and_eq_true,List.all_eq_true,Bool.beq_eq_decide_eq,decide_eq_true_eq] at hv
  have wf : Wf 6 d.ops := by
    apply wfZip d.ops 0
    intro p hp
    simpa using hv.1.1.1 p hp
  have av : d.avail = bitset w := by simpa [w] using hv.1.1.2
  have re : d.reach = bitset ext := by simpa [ext,w] using hv.1.2
  let missing := s.filter (fun m => m ∉ w)
  have memS (m) (hm : m ∈ s) : f.getLsbD m = true := by simp [readF m (bounded m hm),hm]
  have reduce : (f &&& d.avail != 0) = true → missing.card < s.card := by
    intro h
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩
    intro eq
    have both : f &&& d.avail = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases hs : i ∈ s
      · have hm : i∈missing := eq ▸ hs
        have no := (Finset.mem_filter.mp hm).2
        simp [readF i hi,hs,av,bitsetRead _ _ hi,no]
      · simp [readF i hi,hs]
    simp [both] at h
  have miss_le : missing.card ≤ s.card := Finset.card_le_card (Finset.filter_subset _ _)
  have data : d.ops.length + missing.card ≤ 15 ∧
      (∀ m ∈ missing, m ∈ ext) := by
    by_cases mode0 : d.mode=0
    · have cert : f &&& ~~~d.reach = 0 ∧ (f.cpop ≤ 7 ∨ f &&& d.avail ≠ 0) := by
        simpa [accepts,mode0] using ha
      have len : d.ops.length ≤ 8 := by simpa [mode0] using hv.2
      constructor
      · rcases cert.2 with short|hit
        · have hc : s.card ≤ 7 := by
            rw [BitVec.le_def,popCard s bounded] at short; exact short
          omega
        · have lt := reduce (by simpa using hit); omega
      · intro m hm
        have hin := (Finset.mem_filter.mp hm).1
        have val := readSubset cert.1 (bounded m hin) (memS m hin)
        simpa [re,bitsetRead _ _ (bounded m hin)] using val
    · by_cases mode1 : d.mode=1
      · have eq : f &&& ~~~d.reach = 0 := by simpa [accepts,mode0,mode1] using ha
        have len : d.ops.length ≤ 7 := by simpa [mode0,mode1] using hv.2
        refine ⟨by omega,?_⟩
        intro m hm
        have hin := (Finset.mem_filter.mp hm).1
        have val := readSubset eq (bounded m hin) (memS m hin)
        simpa [re,bitsetRead _ _ (bounded m hin)] using val
      · have eq : f &&& ~~~d.avail = 0 := by simpa [accepts,mode0,mode1] using ha
        have len : d.ops.length ≤ 15 := by simpa [mode0,mode1] using hv.2
        have empty : missing = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro m hm
          obtain ⟨hin,notin⟩ := Finset.mem_filter.mp hm
          have val := readSubset eq (bounded m hin) (memS m hin)
          exact notin (by simpa [av,bitsetRead _ _ (bounded m hin)] using val)
        simpa [empty] using len
  have hr : ∀ m ∈ missing.toList, ∃ a ∈ w, ∃ b ∈ w, a ||| b = m := by
    intro m hm
    have hmiss : m ∈ missing := Finset.mem_toList.mp hm
    have hnot : m ∉ w := (Finset.mem_filter.mp hmiss).2
    exact pairFromExtended hnot (data.2 m hmiss)
  have wdef : w = run d.ops initial := rfl
  have wl : w.length = 6+d.ops.length := by rw [wdef,lenRun];rfl
  obtain ⟨ps,wp,lenp,stock⟩ := addMissing w missing.toList hr
  refine ⟨d.ops++ps,wfAppend d.ops ps 6 wf (wl ▸ wp),?_,?_⟩
  · simpa [lenp] using data.1
  · intro j nz nf
    have hin : (M j).val ∈ s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,by simp,rfl⟩,?_,?_⟩
      · intro e; exact nz (Fin.ext e)
      · intro e; exact nf (Fin.ext e)
    have e : run (d.ops ++ ps) initial = run ps w := by simp [run,wdef,List.foldl_append]
    rw [e]
    apply stock
    by_cases old : (M j).val ∈ w
    · simp [old]
    · have m : (M j).val ∈ missing := Finset.mem_filter.mpr ⟨hin,old⟩
      simp [m]

theorem sixProfiles (A : Fin 8 → Fin 8 → Bool)
    (h : (Finset.univ.image A).card ≤ 6 ∨ (Finset.univ.image (fun j i => A i j)).card ≤ 6) :
    RepSizeAtMost A 32 := sixProfileBoundOfSupply supplyAll A h

#print axioms sixProfiles
end OpenGoatSprint
