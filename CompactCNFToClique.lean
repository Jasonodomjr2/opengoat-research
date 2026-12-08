import CompactCliqueToVertexCover
import PEqualNP.Defs.Search

/-!
Reduce a CNF formula to the unary-threshold, triangular-mask CLIQUE language.
One vertex per literal occurrence and one additional universal vertex. Part zero is
reserved for the universal vertex. Repeated literals and empty clauses are allowed.
For m clauses and r literal occurrences the construction emits r+1 vertices,
requests m+1 vertices, and writes exactly (r+1).choose 2 edge bits.

The entry points are CompactCNFClique.clique_npHard and
CompactCNFClique.vertexCover_npHard. They use the word-machine model in
PEqualNP.Outside.L_lib_25639 (open-goat/pequalnp-proofs, revision
4db4bf951404b36631eab8311508cfb712268273) and CompactCliqueToVertexCover.lean
(Jasonodomjr2/opengoat-research, revision 5cc474a35b8c55fd705d719f4e0b1dc7649c2292).
With Lean 4.36.0 in the upstream lean directory, place both contribution files
there and run the following after installing the pinned mathlib dependencies.

    lake build PEqualNP.Outside.L_lib_25639
    lake env lean -o CompactCliqueToVertexCover.olean CompactCliqueToVertexCover.lean
    lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" lean CompactCNFToClique.lean'
-/
namespace CompactCNFClique

open PEqualNP.Search
open CompactCliqueCover

abbrev Node := Nat × Literal

def anchor : Node := (0, (0, true))

def nodes (f : CNF) : List Node :=
  anchor :: (List.range f.length).flatMap (fun q =>
    (f.getD q []).map (fun l => (q+1, l)))

def adjacent (a b : Node) : Bool :=
  !decide (a.1 = b.1) && (decide (a.1 = 0) || decide (b.1 = 0) ||
    !decide (a.2.1 = b.2.1) || decide (a.2.2 = b.2.2))

def mask (v : Nat) (e : Nat → Nat → Bool) : List Bool :=
  (List.range v).flatMap (fun j => (List.range j).map (fun i => e i j))

def graphBits (f : CNF) := mask (nodes f).length (fun i j =>
  adjacent ((nodes f).getD i anchor) ((nodes f).getD j anchor))

def graphWord (f : CNF) := encode (f.length+1) (graphBits f)

private theorem mask_succ (v : Nat) (e : Nat → Nat → Bool) :
    mask (v+1) e = mask v e ++ (List.range v).map (fun i => e i v) := by
  simp [mask,List.range_succ]

theorem mask_length (v : Nat) (e : Nat → Nat → Bool) : (mask v e).length = slots v := by
  induction v with
  | zero => rfl
  | succ v ih => simp [mask_succ,ih,slots,Nat.choose_succ_succ,Nat.add_comm]

theorem mask_edge (e : Nat → Nat → Bool) {v i j : Nat} (hij : i < j) (hj : j < v) :
    edge (mask v e) i j = e i j := by
  simp only [edge, ← Nat.choose_two_right, List.getD_eq_getElem?_getD]
  induction v with
  | zero => omega
  | succ v ih =>
    rw [mask_succ]
    by_cases h : j = v
    · subst j
      rw [List.getElem?_append_right (by simp [mask_length,slots])]
      simp [mask_length,slots,hij]
    · have hjv : j+1 ≤ v := by omega
      have hmono := Nat.choose_le_choose 2 hjv
      have hlt : j.choose 2 + i < (mask v e).length := by
        rw [mask_length]
        simp only [Nat.choose_succ_succ,Nat.choose_one_right] at hmono
        change j.choose 2+i < v.choose 2
        change j + j.choose 2 ≤ v.choose 2 at hmono
        omega
      rw [List.getElem?_append_left hlt]
      exact ih (by omega)

private abbrev Vertex (f : CNF) := Fin (nodes f).length
private abbrev Part (f : CNF) := Fin (f.length+1)
private def node {f : CNF} (i : Vertex f) := (nodes f)[i.val]

private theorem mem_nodes {f : CNF} {a : Node} :
    a ∈ nodes f ↔ a = anchor ∨ ∃ q < f.length, ∃ l ∈ f.getD q [], (q+1,l) = a := by
  simp [nodes]

private theorem group_lt {f : CNF} (i : Vertex f) : (node i).1 < f.length+1 := by
  obtain h | ⟨q,hq,l,_,h⟩ := mem_nodes.mp (List.getElem_mem (l := nodes f) i.isLt)
  · change ((nodes f)[i.val]).1 < _
    rw [h]; simp [anchor]
  · change ((nodes f)[i.val]).1 < _
    rw [←h]; simp; omega

private def group {f : CNF} (i : Vertex f) : Part f := ⟨(node i).1,group_lt i⟩

private theorem has_vertex {f : CNF} {a : Node} (h : a ∈ nodes f) :
    ∃ i : Vertex f, node i = a := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i,hi⟩,he⟩

private theorem adjacent_spec (a b : Node) : adjacent a b = true ↔
    a.1 ≠ b.1 ∧ (a.1 = 0 ∨ b.1 = 0 ∨ a.2.1 ≠ b.2.1 ∨ a.2.2 = b.2.2) := by
  simp [adjacent,or_assoc]

private theorem adjacent_comm (a b : Node) : adjacent a b = true ↔ adjacent b a = true := by
  rw [adjacent_spec,adjacent_spec]; grind

private theorem graph_edge {f : CNF} {i j : Vertex f} (h : i < j) :
    edge (graphBits f) i j = adjacent (node i) (node j) := by
  unfold graphBits
  rw [mask_edge _ h j.isLt]
  simp [node,i.isLt,j.isLt]

private theorem sat_iff (f : CNF) : Satisfiable f ↔
    ∃ σ : Assignment, ∀ c ∈ f, ∃ l ∈ c, σ l.1 = l.2 := by
  simp [Satisfiable,CNF.eval,Clause.eval,Literal.eval,List.all_eq_true,List.any_eq_true]

/-- Choose one true occurrence in each clause and add the universal vertex. -/
private theorem complete {f : CNF} (hs : Satisfiable f) :
    Clique (nodes f).length (f.length+1) (graphBits f) := by
  classical
  obtain ⟨σ,hσ⟩ := (sat_iff f).mp hs
  have pick (p : Part f) : ∃ i : Vertex f, group i = p ∧
      ((node i).1 = 0 ∨ σ (node i).2.1 = (node i).2.2) := by
    cases hp : p.val with
    | zero =>
      obtain ⟨i,hi⟩ := has_vertex (f := f) (a := anchor) (mem_nodes.mpr (Or.inl rfl))
      exact ⟨i,Fin.ext (by simpa [group,hi,anchor] using hp.symm),Or.inl (by simp [hi,anchor])⟩
    | succ q =>
      have hq : q < f.length := by omega
      have hc : f.getD q [] ∈ f := by rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem _
      obtain ⟨l,hl,he⟩ := hσ _ hc
      obtain ⟨i,hi⟩ := has_vertex (f := f) (mem_nodes.mpr (Or.inr ⟨q,hq,l,hl,rfl⟩))
      exact ⟨i,Fin.ext (by simpa [group,hi] using hp.symm),Or.inr (by simpa [hi] using he)⟩
  choose sel part good using pick
  have inj : Function.Injective sel := by intro p q h; rw [←part p,←part q,h]
  refine ⟨Finset.univ.image sel,by simp [Finset.card_image_of_injective _ inj],?_⟩
  intro i hi j hj hij
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hj
  rw [graph_edge hij,adjacent_spec]
  have hd : (node (sel p)).1 ≠ (node (sel q)).1 := by
    intro h
    have h' : group (sel p) = group (sel q) := Fin.ext h
    rw [part,part] at h'
    subst q; exact (lt_irrefl _ hij)
  refine ⟨hd,?_⟩
  have h₁ := good p
  have h₂ := good q
  grind

private theorem sound {f : CNF} (h : Clique (nodes f).length (f.length+1) (graphBits f)) :
    Satisfiable f := by
  classical
  obtain ⟨S,hcard,hedge⟩ := h
  have compatible {i j : Vertex f} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
      adjacent (node i) (node j) = true := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa only [←graph_edge h] using hedge i hi j hj h
    · exact (adjacent_comm _ _).mpr (by simpa only [←graph_edge h] using hedge j hj i hi h)
  -- Each edge crosses two different parts. A clique of the requested size meets every part.
  have ginj : Set.InjOn (group (f := f)) ↑S := by
    intro i hi j hj he
    by_contra hn
    exact ((adjacent_spec _ _).mp (compatible hi hj hn)).1 (congrArg Fin.val he)
  have hall : S.image group = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_image_of_injOn ginj,hcard]; simp)
  -- Assign true precisely to variables selected with positive polarity outside the anchor.
  let σ : Assignment := fun v => decide (∃ i ∈ S, (node i).1 ≠ 0 ∧ (node i).2 = (v,true))
  apply (sat_iff f).mpr
  refine ⟨σ,?_⟩
  intro c hc
  obtain ⟨q,hq,hc'⟩ := List.mem_iff_getElem.mp hc
  let p : Part f := ⟨q+1,by omega⟩
  obtain ⟨i,hi,hp⟩ := Finset.mem_image.mp (show p ∈ S.image group by rw [hall]; simp)
  have hg : (node i).1 = q+1 := congrArg Fin.val hp
  have hn : (node i).1 ≠ 0 := by omega
  have hm : node i ∈ nodes f := List.getElem_mem i.isLt
  obtain ha | ⟨r,hr,l,hl,he⟩ := mem_nodes.mp hm
  · simp [ha,anchor] at hn
  have hrq : r = q := by have ht := congrArg Prod.fst he; simp at ht; omega
  subst r
  have hv : (node i).2 = l := (congrArg Prod.snd he).symm
  rw [List.getD_eq_getElem _ _ hq,hc'] at hl
  refine ⟨l,hl,?_⟩
  cases hb : l.2 with
  | true =>
    apply decide_eq_true
    exact ⟨i,hi,hn,by rw [hv]; exact Prod.ext rfl hb⟩
  | false =>
    apply decide_eq_false
    rintro ⟨j,hj,hj0,hje⟩
    have ne : i ≠ j := by intro hij; subst j; rw [hv] at hje; simpa [hb] using congrArg Prod.snd hje
    have both := ((adjacent_spec _ _).mp (compatible hi hj ne)).2
    simp [hn,hj0,hv,hje,hb] at both

theorem graphWord_correct (f : CNF) :
    Satisfiable f ↔ Language Clique (graphWord f) := by
  have len : (graphBits f).length = slots (nodes f).length := mask_length _ _
  constructor
  · intro hs; exact ⟨_,_,_,rfl,len,complete hs⟩
  · rintro ⟨k,b,v,he,hlen,hcl⟩
    have hparse := congrArg split he
    simp only [graphWord,split_encode,Option.some.injEq,Prod.mk.injEq] at hparse
    obtain ⟨rfl,rfl⟩ := hparse
    have vp : 0 < v := by
      obtain ⟨S,hS,_⟩ := hcl
      have h := S.card_le_univ
      rw [hS,Fintype.card_fin] at h
      omega
    have hn : 0 < (nodes f).length := by simp [nodes]
    have hv := (vertices_spec _ v).mpr ⟨vp,hlen.symm⟩
    have hw := (vertices_spec _ (nodes f).length).mpr ⟨hn,len.symm⟩
    rw [hv] at hw
    cases Option.some.inj hw
    exact sound hcl

end CompactCNFClique

namespace CompactCNFClique

open PEqualNP.Search CompactCliqueCover
open PEqualNP.Outside.L_lib_25639
open Words

private noncomputable def nodeBits (a : Node) := pairB (un a.1) (litBits a.2)

private theorem nodes_time {α : Type} {e : α → List Bool} {f : α → CNF}
    (hf : Cnf e f) : L e nodeBits (fun x => nodes (f x)) := by
  apply lCons (wK (nodeBits anchor))
  apply lJoinRange (lLen hf)
  let g : Nat × α → Clause := fun y => (f y.2).getD y.1 []
  have hg : Cl (extended e) g := lGet (l := fun y : Nat × α => f y.2) (v := encList litBits) (wLift hf) wIndex []
  apply lMap (v := litBits) (f := fun y l => (y.1+1,l)) hg (0,false)
  intro i hi
  exact wPair (nAdd (wLift (wIndex (e := e))) (nK 1)) hi

private theorem adjacency_time {α : Type} {e : α → List Bool} {a b : α → Node}
    (ha : W e (fun x => nodeBits (a x))) (hb : W e (fun x => nodeBits (b x))) :
    B e (fun x => adjacent (a x) (b x)) := by
  have partTime {u : α → Node} (hu : W e (fun x => nodeBits (u x))) : N e (fun x => (u x).1) :=
    wEq (wFst hu) (fun _ => congrArg Prod.fst (unpairB_pairB _ _))
  have litTime {u : α → Node} (hu : W e (fun x => nodeBits (u x))) :
      W e (fun x => litBits (u x).2) :=
    wEq (wSnd hu) (fun _ => congrArg Prod.snd (unpairB_pairB _ _))
  have ga := partTime ha
  have gb := partTime hb
  have la := litTime ha
  have lb := litTime hb
  exact bAnd (bNot (nEq ga gb)) (bOr (bOr (bOr (nEq ga (nK 0)) (nEq gb (nK 0)))
    (bNot (sameVar (litV la) (litV lb)))) (bSame (litB la) (litB lb)))

theorem graphWord_time {α : Type} {e : α → List Bool} {f : α → CNF} (hf : Cnf e f) :
    W e (fun x => graphWord (f x)) := by
  have hn := nodes_time hf
  apply wApp (nAdd (lLen hf) (nK 1))
  apply wApp (wK [false])
  apply wRange (lLen hn)
  apply bMap (wIndex (e := e))
  have hl : L (extended (extended e)) nodeBits (fun y => nodes (f y.2.2)) := wLift (wLift hn)
  exact adjacency_time (lGet hl wIndex anchor) (lGet hl (wLift wIndex) anchor)

/-- The graph language includes the ambiguous empty mask and requires an exact-size clique. -/
theorem clique_npHard : PEqualNP.Library.NPHard {x | Language Clique x} := by
  intro L hL
  obtain ⟨c,p,q,hs⟩ := Cook.np_formula hL
  refine ⟨fun x => graphWord (Cook.formula c p q x),
    realize (graphWord_time (formulaTime c p q)),?_⟩
  intro x
  exact (hs x).trans (graphWord_correct _)

/-- The same source hardness supplies the lower bound for exact-size compact VERTEX COVER. -/
theorem vertexCover_npHard : PEqualNP.Library.NPHard {x | Language Cover x} := by
  intro L hL
  obtain ⟨f,hf,ef⟩ := clique_npHard L hL
  obtain ⟨g,hg,eg⟩ := clique_to_vertexCover
  exact ⟨fun x => g (f x),Machines.cpt_comp hf hg,fun x => (ef x).trans (eg (f x))⟩

-- Empty conjunction, one empty clause, opposing units, and duplicate literals.
example : graphWord [] = encode 1 [] := by decide
example : graphWord [[]] = encode 2 [] := by decide
example : graphWord [[(0,true)],[(0,false)]] = encode 3 [true,true,false] := by decide
example : graphWord [[(0,true),(0,true)]] = encode 2 [true,true,false] := by decide

end CompactCNFClique
