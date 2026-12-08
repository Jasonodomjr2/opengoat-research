import PEqualNP.Defs.Represents
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/- Adapted from Clb395FiveProfiles.lean by engineerA314 (Apache License 2.0),
commit 883696d9e26c757640458653c678c2da7a5f58e2. Modified for six groups,
arbitrary AND/OR subset programs, and the 32-gate budget. See LICENSE. -/

namespace PEqualNP.Outside.SixProfileLift
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev Mask := Fin 8 → Fin 8 → Bool
def bor (f g : Mask) : Mask := fun i j => f i j || g i j
def band (f g : Mask) : Mask := fun i j => f i j && g i j
def zm : Mask := fun _ _ => false
def row (i : Fin 8) : Mask := fun u _ => decide (i = u)
def col (i : Fin 8) : Mask := fun _ v => decide (i = v)
private def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
private def wires (gs : List Gate) (u v : Fin 8) := gs.foldl step (oneEach u v)
private theorem wlen_aux (gs : List Gate) (s : List Bool) :
    (gs.foldl step s).length = s.length + gs.length := by
  induction gs generalizing s with
  | nil => simp
  | cons g gs ih => simp [ih,step,Nat.add_left_comm,Nat.add_comm]
private theorem wlen (gs : List Gate) (u v : Fin 8) : (wires gs u v).length = 16 + gs.length := by
  simp [wires,wlen_aux,oneEach]

structure Pool where
  gs : List Gate
  ok : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2
def Has (S : Pool) (m : Mask) : Prop :=
  ∃ i, i < 16+S.gs.length ∧ ∀ u v, (wires S.gs u v).getD i false = m u v
structure Ext (S T : Pool) (k : ℕ) : Prop where
  cost : T.gs.length ≤ S.gs.length+k
  keep : ∀ {m}, Has S m → Has T m
private theorem cat {S T U : Pool} {k l : ℕ} (h : Ext S T k) (t : Ext T U l) :
    Ext S U (k+l) := ⟨by have := h.cost; have := t.cost; omega,fun ha => t.keep (h.keep ha)⟩

private theorem empty : ∃ S : Pool, S.gs.length = 0 ∧ (∀ i, Has S (row i)) ∧ (∀ j, Has S (col j)) := by
  let S : Pool := ⟨[],by simp⟩
  refine ⟨S,rfl,?_,?_⟩
  · intro i
    refine ⟨i.val,by have := i.isLt; change _ < 16+0; omega,?_⟩
    intro u v
    fin_cases i <;> rfl
  · intro j
    refine ⟨8+j.val,by have := j.isLt; change _ < 16+0; omega,?_⟩
    intro u v
    fin_cases j <;> rfl

private theorem appendGate (S : Pool) (g : Gate)
    (hg : g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (m : Mask) (h : ∀ u v, g.op.eval (g.inputs.map fun i => (wires S.gs u v).getD i false) = m u v) :
    ∃ T : Pool, Ext S T 1 ∧ Has T m := by
  let T : Pool := ⟨S.gs++[g], by
    intro t ht
    rcases List.mem_append.mp ht with hh | hh
    · exact S.ok _ hh
    · simpa [List.mem_singleton.mp hh] using hg⟩
  have eqw (u v : Fin 8) : wires T.gs u v = wires S.gs u v ++ [m u v] := by
    change ((S.gs++[g]).foldl step (oneEach u v)) = _
    rw [List.foldl_append]
    change wires S.gs u v ++ [_] = _
    rw [← h u v]
    rfl
  refine ⟨T,⟨by simp [T],?_⟩, ?_⟩
  · rintro f ⟨i,hi,hf⟩
    refine ⟨i,by simp [T]; omega,?_⟩
    intro u v
    have hl : i < (wires S.gs u v).length := by simpa [wlen] using hi
    rw [eqw]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append,hl] using hf u v
  · refine ⟨16+S.gs.length,by simp [T],?_⟩
    intro u v
    rw [eqw,← wlen S.gs u v]
    simp [List.getD_eq_getElem?_getD]

private theorem addOr {S : Pool} {f g : Mask} (hf : Has S f) (hg : Has S g) :
    ∃ T : Pool, Ext S T 1 ∧ Has T (bor f g) := by
  obtain ⟨i,_,hi⟩ := hf
  obtain ⟨j,_,hj⟩ := hg
  apply appendGate S ⟨.or,[i,j]⟩ (by simp)
  intro u v
  simp only [List.getD_eq_getElem?_getD] at hi hj
  simp [GateOp.eval,bor,hi,hj]
private theorem addAnd {S : Pool} {f g : Mask} (hf : Has S f) (hg : Has S g) :
    ∃ T : Pool, Ext S T 1 ∧ Has T (band f g) := by
  obtain ⟨i,_,hi⟩ := hf
  obtain ⟨j,_,hj⟩ := hg
  apply appendGate S ⟨.and,[i,j]⟩ (by simp)
  intro u v
  simp only [List.getD_eq_getElem?_getD] at hi hj
  simp [GateOp.eval,band,hi,hj]
private theorem addZero (S : Pool) : ∃ T : Pool, Ext S T 1 ∧ Has T zm :=
  appendGate S ⟨.or,[]⟩ (by simp) zm (by intros; rfl)

def update (f : Fin 6 → Mask) (slot : Fin 6) (g : Mask) (i : Fin 6) : Mask :=
  if i=slot then bor (f i) g else f i
private theorem addGroup {S : Pool} (f : Fin 6 → Mask) (slot : Fin 6) (g : Mask)
    (hf : ∀ i, Has S (f i)) (hg : Has S g) :
    ∃ T : Pool, Ext S T 1 ∧ ∀ i, Has T (update f slot g i) := by
  obtain ⟨T,h,hr⟩ := addOr (hf slot) hg
  refine ⟨T,h,?_⟩
  intro i
  by_cases hi : i=slot
  · subst i; simpa [update] using hr
  · simpa [update,hi] using h.keep (hf i)

def first (i : Fin 6) : Fin 8 := ⟨i.val,by omega⟩
def extras (g : Fin 2 → Fin 6) (i : Fin 8) : Fin 6 :=
  if h : i.val < 6 then ⟨i.val,h⟩ else g ⟨i.val-6,by omega⟩
def tag (f : Fin 8 → Fin 6) (s : ℕ) : Mask := fun u _ => s.testBit (f u).val
private theorem update_eval (f : Fin 6 → Mask) (s i : Fin 6) (π : Fin 8 ≃ Fin 8) (a z v : Fin 8) :
    update f s (row (π a)) i (π z) v = (f i (π z) v || (decide (i=s) && decide (a=z))) := by
  by_cases h : i=s <;> simp [update,h,bor,row]

/-- Two OR gates group the eight physical row wires into six labels. -/
private theorem rows6 (π : Fin 8 ≃ Fin 8) (g : Fin 2 → Fin 6) :
    ∃ S : Pool, S.gs.length ≤ 2 ∧ (∀ i : Fin 6, Has S (tag (fun u => extras g (π.symm u)) (2^i.val))) ∧
      (∀ j, Has S (col j)) := by
  obtain ⟨S,hs,hr,hc⟩ := empty
  let a := fun i => row (π (first i))
  let b := update a (g 0) (row (π 6))
  obtain ⟨T,e1,h1⟩ := addGroup a (g 0) _ (fun i => hr (π (first i))) (hr (π 6))
  obtain ⟨U,e2,h2⟩ := addGroup b (g 1) _ h1 (e1.keep (hr (π 7)))
  refine ⟨U,by have := (cat e1 e2).cost; omega,?_,fun j => e2.keep (e1.keep (hc j))⟩
  intro i
  have eq : update b (g 1) (row (π 7)) i = tag (fun u => extras g (π.symm u)) (2^i.val) := by
    funext u v
    obtain ⟨z,rfl⟩ := π.surjective u
    simp only [b,update_eval,a,row,Equiv.apply_eq_iff_eq,tag,Equiv.symm_apply_apply,Nat.testBit_two_pow]
    fin_cases z <;> fin_cases i <;> simp [first,extras,Fin.ext_iff,eq_comm]
  exact eq ▸ h2 i

private theorem addMask {S : Pool} {f : Fin 8 → Fin 6} {a b : ℕ}
    (ha : Has S (tag f a)) (hb : Has S (tag f b)) :
    ∃ T, Ext S T 1 ∧ Has T (tag f (a ||| b)) := by
  obtain ⟨T,e,h⟩ := addOr ha hb
  have he : bor (tag f a) (tag f b) = tag f (a ||| b) := by
    funext u v
    simp [tag,bor,Nat.testBit_or]
  exact ⟨T,e,he ▸ h⟩

abbrev Op := Bool × Nat × Nat
def applyOp (op : Op) (w : List Nat) : List Nat :=
  let a := w.getD op.2.1 0
  let b := w.getD op.2.2 0
  w ++ [if op.1 then a &&& b else a ||| b]
def run (ops : List Op) (w : List Nat) : List Nat := ops.foldl (fun ws op => applyOp op ws) w
def Wf (n : Nat) : List Op → Prop
  | [] => True
  | op :: ops => op.2.1 < n ∧ op.2.2 < n ∧ Wf (n+1) ops

private theorem realize (ops : List Op) {S : Pool} {f : Fin 8 → Fin 6} (w : List Nat)
    (hw : Wf w.length ops) (stock : ∀ m ∈ w, Has S (tag f m)) :
    ∃ T, Ext S T ops.length ∧ ∀ m ∈ run ops w, Has T (tag f m) := by
  induction ops generalizing S w with
  | nil => exact ⟨S,⟨by simp,fun h => h⟩,stock⟩
  | cons op ops ih =>
    obtain ⟨left,right,rest⟩ := hw
    let a := w.getD op.2.1 0
    let b := w.getD op.2.2 0
    have ha : Has S (tag f a) := stock _ (by simp [a,List.getD_eq_getElem?_getD,left])
    have hb : Has S (tag f b) := stock _ (by simp [b,List.getD_eq_getElem?_getD,right])
    have step : ∃ U, Ext S U 1 ∧ Has U (tag f (if op.1 then a &&& b else a ||| b)) := by
      cases hp : op.1 with
      | false => simpa using addMask ha hb
      | true =>
        obtain ⟨T,e,h⟩ := addAnd ha hb
        have eq : band (tag f a) (tag f b) = tag f (a &&& b) := by
          funext u v; simp [band,tag,Nat.testBit_and]
        exact ⟨T,e,eq ▸ h⟩
    obtain ⟨U,e,h⟩ := step
    have hu : ∀ m ∈ applyOp op w, Has U (tag f m) := by
      intro m hm
      rcases List.mem_append.mp hm with old | new
      · exact e.keep (stock _ old)
      · simpa [List.mem_singleton.mp new,a,b] using h
    have hw' : Wf (applyOp op w).length ops := by simpa [applyOp] using rest
    obtain ⟨T,d,ht⟩ := ih (applyOp op w) hw' hu
    exact ⟨T,by simpa [Nat.add_comm] using cat e d,ht⟩

def initial : List Nat := [1,2,4,8,16,32]
def Supplies (ops : List Op) (M : Fin 8 → Fin 64) : Prop :=
  Wf 6 ops ∧ ops.length ≤ 15 ∧ ∀ j, M j ≠ 0 → M j ≠ 63 → (M j).val ∈ run ops initial
def Ready (S : Pool) (f : Fin 8 → Fin 6) (M : Fin 8 → Fin 64) : Prop :=
  (∀ j, M j ≠ 0 → M j ≠ 63 → Has S (tag f (M j).val)) ∧ ∀ j, Has S (col j)
private theorem ready_ext {S T : Pool} {f : Fin 8 → Fin 6} {M : Fin 8 → Fin 64} {k : ℕ}
    (e : Ext S T k) (h : Ready S f M) : Ready T f M :=
  ⟨fun j a b => e.keep (h.1 j a b),fun j => e.keep (h.2 j)⟩
def term (f : Fin 8 → Fin 6) (M : Fin 8 → Fin 64) (j : Fin 8) := band (tag f (M j).val) (col j)
private theorem buildTerm {S : Pool} {f : Fin 8 → Fin 6} {M : Fin 8 → Fin 64} (ready : Ready S f M)
    (j : Fin 8) : ∃ T, Ext S T 1 ∧ Has T (term f M j) := by
  by_cases z : M j = 0
  · obtain ⟨T,e,h⟩ := addZero S
    have eq : term f M j = zm := by funext u v; simp [term,band,tag,z,zm]
    exact ⟨T,e,eq ▸ h⟩
  by_cases full : M j = 63
  · have hh : ∀ k : Fin 6, (63 : Nat).testBit k.val = true := by decide
    have eq : term f M j = col j := by funext u v; simp [term,band,tag,full,hh]
    exact ⟨S,⟨by omega,fun h => h⟩,eq ▸ ready.2 j⟩
  exact addAnd (ready.1 j z full) (ready.2 j)

def remTerms (f : Fin 8 → Fin 6) (M : Fin 8 → Fin 64) (acc : Mask) : List (Fin 8) → Mask
  | [] => acc
  | j :: js => remTerms f M (bor acc (term f M j)) js
private theorem extendTerms {S : Pool} {f : Fin 8 → Fin 6} (M : Fin 8 → Fin 64)
    (js : List (Fin 8)) (ready : Ready S f M) {acc : Mask} (ha : Has S acc) :
    ∃ T, Ext S T (2 * js.length) ∧ Has T (remTerms f M acc js) := by
  induction js generalizing S acc with
  | nil => exact ⟨S,⟨by simp, fun h => h⟩,ha⟩
  | cons j js ih =>
    obtain ⟨A,ea,ht⟩ := buildTerm ready j
    obtain ⟨B,eb,hb⟩ := addOr (ea.keep ha) ht
    have ab := cat ea eb
    obtain ⟨T,e,fHas⟩ := ih (ready_ext ab ready) hb
    have eq : 1+1+2*js.length = 2*(j::js).length := by simp; omega
    exact ⟨T,eq ▸ cat ab e,fHas⟩

def family (π : Fin 8 ≃ Fin 8) (g : Fin 2 → Fin 6) (M : Fin 8 → Fin 64) : Mask :=
  fun u v => (M v).val.testBit (extras g (π.symm u)).val

theorem family_circuit (π : Fin 8 ≃ Fin 8) (g : Fin 2 → Fin 6) (M : Fin 8 → Fin 64)
    (ops : List Op) (hyp : Supplies ops M) : RepSizeAtMost (family π g M) 32 := by
  let f := fun u => extras g (π.symm u)
  obtain ⟨A,hA,hin,hcol⟩ := rows6 π g
  have hs0 : ∀ m ∈ initial, Has A (tag f m) := by
    intro m hm
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hin 0
    · exact hin 1
    · exact hin 2
    · exact hin 3
    · exact hin 4
    · exact hin 5
  obtain ⟨S,es,hs⟩ := realize ops initial hyp.1 hs0
  have hready : Ready S f M := ⟨fun j a b => hs _ (hyp.2.2 j a b),fun j => es.keep (hcol j)⟩
  obtain ⟨T,et,ht⟩ := buildTerm hready 0
  let js : List (Fin 8) := [1,2,3,4,5,6,7]
  obtain ⟨U,eu,hu⟩ := extendTerms M js (ready_ext et hready) ht
  obtain ⟨out,_,hout⟩ := hu
  refine ⟨⟨U.gs,out⟩,U.ok,?_,?_⟩
  · change U.gs.length ≤ 32
    have e := (cat et eu).cost
    change U.gs.length ≤ S.gs.length + (1+2*7) at e
    have hcost := es.cost
    have hlen := hyp.2.1
    omega
  · intro u v
    change (wires U.gs u v).getD out false = _
    rw [hout u v]
    fin_cases v <;> simp [js,remTerms,term,bor,band,col,tag,family,f]


/-- Pick one representative of each row, augment to exactly six indices,
and use a permutation to move those indices to the front. -/
private theorem representatives (A : Mask) (h : (Finset.univ.image A).card ≤ 6) :
    ∃ π : Fin 8 ≃ Fin 8, ∀ u, ∃ k : Fin 6, A (π (first k)) = A u := by
  classical
  let im := Finset.univ.image A
  have pre (v : ↥im) : ∃ i, A i = v.val := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp v.property
    exact ⟨i,hi⟩
  let pick (v : ↥im) := (pre v).choose
  let chosen := Finset.univ.image pick
  have hchosen : chosen.card ≤ 6 := calc
    _ ≤ Fintype.card ↥im := by simpa [chosen] using (Finset.card_image_le (f:=pick) (s:=Finset.univ))
    _ = im.card := Fintype.card_coe _
    _ ≤ _ := h
  obtain ⟨all,hsub,_,h5⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ chosen) hchosen (show 6 ≤ (Finset.univ : Finset (Fin 8)).card by decide)
  let a : Fin 6 ≃ {i : Fin 8 // i ∈ all} := (Fintype.equivFinOfCardEq (by simpa using h5)).symm
  let b : Fin 2 ≃ {i : Fin 8 // i ∉ all} := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl (fun i : Fin 8 => i ∈ all)]
    simp [h5])).symm
  let e : Fin 6 ⊕ Fin 2 ≃ Fin 8 := (a.sumCongr b).trans (Equiv.sumCompl (fun i => i ∈ all))
  let π : Fin 8 ≃ Fin 8 := finSumFinEquiv.symm.trans e
  have hp (k : Fin 6) : π (first k) = (a k).val := by
    change e (finSumFinEquiv.symm (Fin.castAdd 2 k)) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  refine ⟨π,?_⟩
  intro u
  let v : ↥im := ⟨A u,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hm : pick v ∈ all := hsub (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  let z : ↥all := ⟨pick v,hm⟩
  exact ⟨a.symm z,by rw [hp,a.apply_symm_apply]; exact (pre v).choose_spec⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem mask_exists : ∀ bs : Fin 6 → Bool,
    ∃ m : Fin 64, ∀ i : Fin 6, m.val.testBit i.val = bs i := by decide

theorem smallRows (supply : ∀ M, ∃ ops, Supplies ops M) (A : Mask) (hm : (Finset.univ.image A).card ≤ 6) : RepSizeAtMost A 32 := by
  classical
  obtain ⟨π,hπ⟩ := representatives A hm
  let g (j : Fin 2) := (hπ (π (Fin.natAdd 6 j))).choose
  have hg (j : Fin 2) : A (π (first (g j))) = A (π (Fin.natAdd 6 j)) := (hπ _).choose_spec
  let bs (v : Fin 8) (i : Fin 6) := A (π (first i)) v
  let M (v : Fin 8) := (mask_exists (bs v)).choose
  have hM (v : Fin 8) (i : Fin 6) : (M v).val.testBit i.val = A (π (first i)) v :=
    (mask_exists (bs v)).choose_spec i
  have he : family π g M = A := by
    funext u v
    obtain ⟨z,rfl⟩ := π.surjective u
    simp only [family,Equiv.symm_apply_apply,hM]
    by_cases hz : z.val < 6
    · have hf : first (extras g z) = z := Fin.ext (by simp [first,extras,hz])
      rw [hf]
    · let j : Fin 2 := ⟨z.val-6,by omega⟩
      have hj : Fin.natAdd 6 j = z := Fin.ext (by simp [j]; omega)
      have ha : extras g z = g j := by simp [extras,hz,j]
      rw [ha,hg,hj]
  obtain ⟨ops,hops⟩ := supply M
  exact he ▸ family_circuit π g M ops hops


private def flipWire (i : ℕ) := if i<8 then i+8 else if i<16 then i-8 else i
private def flipGate (g : Gate) : Gate := ⟨g.op,g.inputs.map flipWire⟩
private theorem flip_read (u v : Fin 8) (s : List Bool) (i : ℕ) :
    (oneEach v u ++ s).getD (flipWire i) false = (oneEach u v ++ s).getD i false := by
  by_cases h : i < 16
  · have small (j : Fin 16) :
        (oneEach v u ++ s).getD (flipWire j.val) false = (oneEach u v ++ s).getD j.val false := by
      fin_cases j <;> rfl
    exact small ⟨i,h⟩
  · have h8 : ¬ i<8 := by omega
    have hlen (a b : Fin 8) : (oneEach a b).length = 16 := by simp [oneEach]
    simp [flipWire,h,h8,List.getD_eq_getElem?_getD,List.getElem?_append,hlen]

private theorem flip_run (gs : List Gate) (u v : Fin 8) (s : List Bool) :
    ∃ t, (gs.map flipGate).foldl step (oneEach v u ++ s) = oneEach v u ++ t ∧
      gs.foldl step (oneEach u v ++ s) = oneEach u v ++ t := by
  induction gs generalizing s with
  | nil => exact ⟨s,rfl,rfl⟩
  | cons g gs ih =>
    let z := g.op.eval (g.inputs.map fun i => (oneEach u v ++ s).getD i false)
    have hval : g.op.eval ((g.inputs.map flipWire).map fun i => (oneEach v u ++ s).getD i false) = z := by
      simp only [List.map_map,Function.comp_def,flip_read]
      rfl
    obtain ⟨t,ht,hu⟩ := ih (s++[z])
    refine ⟨t,?_,?_⟩
    · simpa only [List.map_cons,List.foldl_cons,step,flipGate,hval,List.append_assoc] using ht
    · simpa only [List.foldl_cons,step,z,List.append_assoc] using hu

theorem transpose {A : Mask} {k : ℕ} (h : RepSizeAtMost A k) :
    RepSizeAtMost (fun i j => A j i) k := by
  obtain ⟨C,hf,hs,hr⟩ := h
  let D : Circuit := ⟨C.gates.map flipGate,flipWire C.output⟩
  refine ⟨D,?_,by simpa [D,Circuit.size] using hs,?_⟩
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    simpa [flipGate] using hf x hx
  · intro i j
    obtain ⟨t,ht,hu⟩ := flip_run C.gates j i []
    simp only [List.append_nil] at ht hu
    have hh : D.eval (oneEach i j) = C.eval (oneEach j i) := by
      change ((C.gates.map flipGate).foldl step _).getD _ false = (C.gates.foldl step _).getD _ false
      rw [ht,hu,flip_read]
    exact hh.trans (hr j i)

theorem sixProfileBoundOfSupply (supply : ∀ M, ∃ ops, Supplies ops M) (A : Mask)
    (h : (Finset.univ.image A).card ≤ 6 ∨ (Finset.univ.image (fun j i => A i j)).card ≤ 6) :
    RepSizeAtMost A 32 := by
  rcases h with rows | cols
  · exact smallRows supply A rows
  · exact transpose (smallRows supply (fun j i => A i j) cols)

end PEqualNP.Outside.SixProfileLift
