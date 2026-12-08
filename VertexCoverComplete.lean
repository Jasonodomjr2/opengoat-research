import PEqualNP.Outside.L_lib_25639
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic

/-!
# Exact-size VERTEX COVER on the compact edge code

OpenGoat public task 8d68d6238176. The final theorem
`CompactVertexCover.vertexCover_public_statement` spells out the public statement in full.
`CompactVertexCover.vertexCover_mem_NP` gives membership, and
`CompactVertexCover.verify_polytime` verifies an input and a certificate using the
project's tagged pair encoding. Witness length is at most the input length.

The earlier CLIQUE reduction and hardness proofs are included under a local namespace.
They come from Jasonodomjr2/opengoat-research, commits
5cc474a35b8c55fd705d719f4e0b1dc7649c2292 and bda7bd81510b6ae7e50067640c84421aed22638e.
This file builds on OpenGoat and mathlib alone. It was checked with Lean 4.36.0 against
open-goat/pequalnp-proofs revision 4db4bf951404b36631eab8311508cfb712268273.

In that checkout's lean directory, with the pinned dependencies installed, run

    lake build PEqualNP.Outside.L_lib_25639
    lake env lean VertexCoverComplete.lean

The comparison is against the public desk specification. A separate replay with the
hub-issued task file is pending.
-/

namespace CompactVertexCover.Dependencies

namespace CompactCliqueCover

abbrev Word := List Bool

def encode (k : Nat) (bits : Word) : Word :=
  List.replicate k true ++ false :: bits

def split : Word → Option (Nat × Word)
  | [] => none
  | false :: bits => some (0, bits)
  | true :: xs => (split xs).map fun (k, bits) => (k + 1, bits)

theorem split_encode (k : Nat) (bits : Word) : split (encode k bits) = some (k, bits) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (split (encode k bits)).map _ = _
    rw [ih]
    rfl

theorem encode_of_split {x : Word} {k : Nat} {bits : Word}
    (h : split x = some (k, bits)) : x = encode k bits := by
  induction x generalizing k bits with
  | nil => simp [split] at h
  | cons b xs ih =>
    cases b with
    | false =>
      simp only [split, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | true =>
      cases hs : split xs with
      | none => simp [split, hs] at h
      | some pair =>
        obtain ⟨j, ys⟩ := pair
        simp only [split, hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [ih hs]
        rfl

abbrev slots (v : Nat) := v.choose 2

private theorem slots_succ (v : Nat) : slots (v + 1) = slots v + v := by
  simpa [slots, Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ v 1

private theorem slots_strict {v w : Nat} (hv : 0 < v) (hvw : v < w) :
    slots v < slots w := by
  have h := Nat.choose_le_choose 2 (show v + 1 ≤ w by omega)
  change slots (v + 1) ≤ slots w at h
  rw [slots_succ] at h
  omega

private theorem vertex_bound (v : Nat) : v ≤ slots v + 1 := by
  induction v with
  | zero => omega
  | succ v _ => rw [slots_succ]; omega

/-- Find a positive vertex count by adding successive row lengths. At most
`fuel + 1` comparisons are made. Only the empty mask has two possible sizes. -/
def scanRows : Nat → Nat → Nat → Nat → Option Nat
  | 0, v, edges, target => if edges = target then some v else none
  | fuel + 1, v, edges, target =>
    if edges = target then some v else scanRows fuel (v + 1) (edges + v) target

private theorem scanRows_spec (fuel v m w : Nat) (hv : 0 < v) :
    scanRows fuel v (slots v) m = some w ↔ v ≤ w ∧ w ≤ v + fuel ∧ slots w = m := by
  induction fuel generalizing v with
  | zero =>
    by_cases h : slots v = m
    · simp [scanRows, h]
      constructor
      · rintro rfl; simp [h]
      · rintro ⟨a,b,_⟩; omega
    · simp [scanRows, h]
      intro a b
      have : v = w := by omega
      simpa [this] using h
  | succ fuel ih =>
    by_cases h : slots v = m
    · simp only [scanRows, ite_eq_left h, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨le_rfl, by omega, h⟩
      · rintro ⟨a,_,hw⟩
        by_contra hn
        have := slots_strict hv (show v < w by omega)
        omega
    · rw [scanRows, ite_eq_right h, ← slots_succ, ih (v+1) (by omega)]
      constructor
      · rintro ⟨a,b,c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a,b,c⟩
        have hne : v ≠ w := by rintro rfl; exact h c
        exact ⟨by omega, by omega, c⟩

def vertices (m : Nat) : Option Nat := scanRows m 1 0 m

theorem vertices_spec (m v : Nat) :
    vertices m = some v ↔ 0 < v ∧ slots v = m := by
  rw [vertices, show (0 : Nat) = slots 1 by decide, scanRows_spec _ _ _ _ (by decide)]
  have := vertex_bound v
  have : slots 1 = 0 := rfl
  omega

def edge (bits : Word) (i j : Nat) : Bool :=
  bits.getD (j * (j - 1) / 2 + i) false

def Clique (v k : Nat) (bits : Word) : Prop :=
  ∃ S : Finset (Fin v), S.card = k ∧
    ∀ i ∈ S, ∀ j ∈ S, i < j → edge bits i j = true

def Cover (v k : Nat) (bits : Word) : Prop :=
  ∃ S : Finset (Fin v), S.card = k ∧
    ∀ i j : Fin v, i < j → edge bits i j = true → i ∈ S ∨ j ∈ S

private theorem complement_edge {bits : Word} {v : Nat} (len : bits.length = slots v)
    (i j : Fin v) (ij : i < j) : edge (bits.map Bool.not) i j = !(edge bits i j) := by
  have hm := Nat.choose_le_choose 2 (show (j : Nat) + 1 ≤ v by omega)
  change slots ((j : Nat) + 1) ≤ slots v at hm
  rw [slots_succ] at hm
  have h := show (i : Nat) < j from ij
  have hidx : j.val * (j.val - 1) / 2 + i.val < bits.length := by
    rw [← Nat.choose_two_right, len]; change slots j + i < slots v; omega
  simp [edge, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]

theorem clique_iff_cover_complement {v k : Nat} {bits : Word}
    (len : bits.length = slots v) (hk : k ≤ v) :
    Clique v k bits ↔ Cover v (v - k) (bits.map Bool.not) := by
  classical
  constructor
  · rintro ⟨S, hS, hc⟩
    refine ⟨Sᶜ, by rw [Finset.card_compl, Fintype.card_fin, hS], ?_⟩
    intro i j ij he
    by_contra! h
    simp only [Finset.mem_compl, not_not] at h
    rw [complement_edge len i j ij, hc i h.1 j h.2 ij] at he
    contradiction
  · rintro ⟨S, hS, hc⟩
    refine ⟨Sᶜ, by rw [Finset.card_compl, Fintype.card_fin, hS]; omega, ?_⟩
    intro i hi j hj ij
    simp only [Finset.mem_compl] at hi hj
    cases e : edge bits i j with
    | true => rfl
    | false =>
      have he : edge (bits.map Bool.not) i j = true := by rw [complement_edge len i j ij, e]; rfl
      exact False.elim ((hc i j ij he).elim hi hj)

/-- Language as described at the desk, including the ambiguous zero-edge code. -/
def Language (P : Nat → Nat → Word → Prop) (x : Word) : Prop :=
  ∃ k bits v, x = encode k bits ∧ bits.length = slots v ∧ P v k bits

private theorem canonical {P : Nat → Nat → Word → Prop}
    (emptyLift : ∀ k, P 0 k [] → P 1 k []) (x : Word) :
    Language P x ↔ ∃ k bits v, split x = some (k, bits) ∧
      vertices bits.length = some v ∧ P v k bits := by
  constructor
  · rintro ⟨k, bits, v, rfl, hlen, hp⟩
    cases v with
    | zero =>
      have : bits = [] := List.length_eq_zero_iff.mp (by simpa [slots] using hlen)
      subst bits
      exact ⟨k, [], 1, split_encode _ _, by decide, emptyLift k hp⟩
    | succ v =>
      exact ⟨k, bits, v+1, split_encode _ _, (vertices_spec _ _).2 ⟨by omega, hlen.symm⟩, hp⟩
  · rintro ⟨k, bits, v, hx, hv, hp⟩
    exact ⟨k, bits, v, encode_of_split hx, ((vertices_spec _ _).1 hv).2.symm, hp⟩

private theorem clique_empty (k : Nat) (hp : Clique 0 k []) : Clique 1 k [] := by
  obtain ⟨S, hs, _⟩ := hp
  have hk := S.card_le_univ
  simp [hs] at hk
  subst k
  exact ⟨∅, by simp_all, by simp⟩

private theorem cover_empty (k : Nat) (hp : Cover 0 k []) : Cover 1 k [] := by
  obtain ⟨S, hs, _⟩ := hp
  have hk := S.card_le_univ
  simp [hs] at hk
  subst k
  exact ⟨∅, by simp_all, by simp [edge]⟩

/-- A malformed graph or an oversize requested clique is sent to the
empty word, which has no delimiter and is outside the target language. -/
def reduce (x : Word) : Word :=
  match split x with
  | none => []
  | some (k, bits) =>
    match vertices bits.length with
    | none => []
    | some v => if k ≤ v then encode (v - k) (bits.map Bool.not) else []

private theorem language_iff_at {P : Nat → Nat → Word → Prop}
    (h0 : ∀ k, P 0 k [] → P 1 k []) {x : Word} {k v : Nat} {bits : Word}
    (hx : split x = some (k, bits)) (hv : vertices bits.length = some v) :
    Language P x ↔ P v k bits := by
  rw [canonical h0]
  simp [hx, hv]

theorem reduce_correct (x : Word) : Language Clique x ↔ Language Cover (reduce x) := by
  have hbad : ¬ Language Cover [] := by rw [canonical cover_empty]; simp [split]
  cases hx : split x with
  | none =>
    simp [reduce, hx, hbad, canonical clique_empty]
  | some z =>
    obtain ⟨k, bits⟩ := z
    cases hv : vertices bits.length with
    | none =>
      simp [reduce, hx, hv, hbad, canonical clique_empty]
    | some v =>
      have hlen := ((vertices_spec _ _).1 hv).2.symm
      rw [language_iff_at clique_empty hx hv]
      by_cases hk : k ≤ v
      · simp only [reduce, hx, hv, ite_eq_left hk]
        rw [language_iff_at cover_empty (split_encode _ _)
          (show vertices (bits.map Bool.not).length = some v by simpa using hv)]
        exact clique_iff_cover_complement hlen hk
      · simp only [reduce, hx, hv, ite_eq_right hk, iff_false, hbad]
        rintro ⟨S, hs, _⟩
        exact hk (by simpa [hs] using S.card_le_univ)

theorem reduce_length (x : Word) : (reduce x).length ≤ 2 * x.length := by
  cases hx : split x with
  | none => simp [reduce, hx]
  | some pair =>
    obtain ⟨k, bits⟩ := pair
    cases hv : vertices bits.length with
    | none => simp [reduce, hx, hv]
    | some v =>
      have hlen := ((vertices_spec _ _).1 hv).2
      have hvbound := vertex_bound v
      have hxlen := congrArg List.length (encode_of_split hx)
      simp [encode] at hxlen
      by_cases hk : k ≤ v
      · simp [reduce, hx, hv, hk, encode]; omega
      · simp [reduce, hx, hv, hk]

end CompactCliqueCover

namespace CompactCliqueCover

def parameter (x : Word) := (x.takeWhile id).length
def payload (x : Word) := (x.dropWhile id).tail

theorem split_parts (x : Word) :
    split x = if parameter x < x.length then some (parameter x, payload x) else none := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => simp [split, parameter, payload]
    | true =>
      simp only [split, ih, parameter, payload, List.takeWhile_cons, List.dropWhile_cons,
        id_eq, ↓reduceIte, List.length_cons, Nat.add_lt_add_iff_right]
      by_cases h : (xs.takeWhile id).length < xs.length <;> simp [h]

def searchForm (x : Word) : Word :=
  if parameter x < x.length then
    (List.range ((payload x).length + 1)).flatMap fun i =>
      if slots (i + 1) = (payload x).length ∧ parameter x ≤ i + 1 then
        encode (i + 1 - parameter x) ((payload x).map Bool.not)
      else []
  else []

private theorem flatAt (l : List Nat) (hn : l.Nodup) (j : Nat) (out : Nat → Word) :
    (l.flatMap fun i => if i = j then out i else []) = if j ∈ l then out j else [] := by
  induction l with
  | nil => simp
  | cons a s ih =>
    have ⟨ha, hs⟩ := List.nodup_cons.mp hn
    by_cases h : a = j
    · subst j; simp [ih hs, ha]
    · simp [ih hs, h, Ne.symm h]

theorem searchForm_eq (x : Word) : searchForm x = reduce x := by
  rw [searchForm, reduce, split_parts]
  by_cases hx : parameter x < x.length
  · simp only [hx, ↓reduceIte]
    cases hv : vertices (payload x).length with
    | none =>
      have hempty (i : Nat) : slots (i+1) ≠ (payload x).length := by
        intro h
        have := (vertices_spec _ (i+1)).2 ⟨by omega, h⟩
        simp [hv] at this
      simp [hempty]
    | some v =>
      have ⟨hvpos, hvm⟩ := (vertices_spec _ _).1 hv
      have bound : v ≤ (payload x).length+1 := by
        simpa [hvm] using vertex_bound v
      have hiff (i : Nat) : slots (i+1) = (payload x).length ↔ i = v-1 := by
        constructor
        · intro h
          have hz := (vertices_spec _ (i+1)).2 ⟨by omega, h⟩
          rw [hv, Option.some.injEq] at hz; omega
        · intro h
          have : i+1 = v := by omega
          simpa [this] using hvm
      by_cases hk : parameter x ≤ v
      · have hcond (i : Nat) :
            (slots (i+1) = (payload x).length ∧ parameter x ≤ i+1) ↔ i = v-1 := by
          rw [hiff]; omega
        simp only [hcond]
        rw [flatAt _ List.nodup_range]
        have hmem : v-1 ∈ List.range ((payload x).length + 1) := List.mem_range.mpr (by omega)
        simp [hmem, hk, show v-1+1=v by omega]
      · have hcond (i : Nat) :
            ¬(slots (i+1) = (payload x).length ∧ parameter x ≤ i+1) := by rw [hiff]; omega
        simp [hcond, hk]
  · simp [hx]

end CompactCliqueCover

namespace CompactCliqueCover

open PEqualNP.Outside.L_lib_25639
open Words

private theorem twice_slots (i : Nat) : 2 * slots (i+1) = (i+1)*i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h : slots (i+1+1) = (i+1) + slots (i+1) := by
      simpa only [slots, Nat.choose_one_right] using Nat.choose_succ_succ (i+1) 1
    rw [h, Nat.mul_add, ih]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

private theorem parameter_time : N id parameter :=
  wLen (wOne (e := id) wId cpt_hd)

private theorem payload_time : W id payload :=
  wOne (e := id) wId cpt_dropN

private theorem flip_time : Table.WordTime (fun bits : Word => bits.map Bool.not) := by
  apply Machines.filterMap_polyTime _ _ _ (fun b : Bool => some (!b))
  intro x
  induction x with
  | nil => rfl
  | cons b xs ih => simp_all

/-- OpenGoat's finite multitape model can compute the conversion in polynomial time. -/
theorem reduce_polytime : PEqualNP.Library.ComputableInPolyTime id id reduce := by
  suffices h : W id searchForm by
    obtain ⟨g,hg,he⟩ := h
    exact cptE hg (fun x => (he x).trans (searchForm_eq x))
  have hlen : N id (fun x => (payload x).length) := wLen payload_time
  have valid := nLt parameter_time (wLen (e := id) wId)
  have rangeBound := nAdd hlen (nK 1)
  let enc := extended (id : Word → Word)
  have ix : N enc (fun y => y.1) := wIndex
  have v : N enc (fun y => y.1 + 1) := nAdd ix (nK 1)
  have k : N enc (fun y => parameter y.2) := wLift parameter_time
  have edgeLen : N enc (fun y => (payload y.2).length) := wLift hlen
  have lenOK := nEq (nMul v ix) (nMul (nK 2) edgeLen)
  have sizeOK := nLe k v
  have ok := bAnd lenOK sizeOK
  have flipped := wLift (wOne payload_time flip_time)
  have output := wApp (nSub v k) (wApp (wK [false]) flipped)
  have per := wIf ok output (wK [])
  have block : W enc (fun y =>
      if slots (y.1 + 1) = (payload y.2).length ∧ parameter y.2 ≤ y.1 + 1 then
        encode (y.1 + 1 - parameter y.2) ((payload y.2).map Bool.not)
      else []) := by
    apply wEq per
    intro y
    have he : ((y.1+1)*y.1 = 2*(payload y.2).length) ↔
        slots (y.1+1) = (payload y.2).length := by rw [← twice_slots]; omega
    simp [he, encode, Words.un]
  have scan := wRange (f := fun i x =>
    if slots (i+1) = (payload x).length ∧ parameter x ≤ i+1 then
      encode (i+1-parameter x) ((payload x).map Bool.not) else []) rangeBound block
  apply wEq (wIf valid scan (wK []))
  intro x
  simp [searchForm]

/-- Polynomial-time many-one reduction, formulated in the project's own definition. -/
theorem clique_to_vertexCover : PEqualNP.Library.PolyTimeReducible
    {x | Language Clique x} {x | Language Cover x} :=
  ⟨reduce, reduce_polytime, reduce_correct⟩

end CompactCliqueCover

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

end CompactCNFClique

end CompactVertexCover.Dependencies

namespace CompactVertexCover

open Dependencies
open Dependencies.CompactCliqueCover
open PEqualNP.Library
open PEqualNP.Outside.L_lib_25639

def weight (w : Word) : Nat := (w.filter id).length

def edgesCovered (bits w : Word) : Bool :=
  (List.range w.length).all fun j => (List.range j).all fun i =>
    !edge bits i j || w.getD i false || w.getD j false

/-- Check the entire input, the witness size, the exact number of selected vertices,
and each unordered pair. The input must have a delimiter and exactly the stated mask. -/
def verify (x w : Word) : Bool :=
  decide (x = encode (weight w) (payload x)) &&
    decide ((payload x).length = slots w.length) && edgesCovered (payload x) w

private theorem payload_encode (k : Nat) (bits : Word) : payload (encode k bits) = bits := by
  have h := split_parts (encode k bits)
  rw [split_encode] at h
  split at h
  · exact (congrArg Prod.snd (Option.some.inj h)).symm
  · contradiction

private theorem edges_spec (bits w : Word) : edgesCovered bits w = true ↔
    ∀ j < w.length, ∀ i < j, edge bits i j = true → w.getD i false = true ∨ w.getD j false = true := by
  simp only [edgesCovered,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro h j hj i hi e
    have t := h j hj i hi
    simp [e] at t
    exact t
  · intro h j hj i hi
    cases e : edge bits i j with
    | false => exact Or.inl (Or.inl rfl)
    | true => rcases h j hj i hi e with h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inr h

private theorem weight_ofFn {v : Nat} (f : Fin v → Bool) :
    weight (List.ofFn f) = (Finset.univ.filter (fun i => f i = true)).card := by
  have h := (List.nodup_finRange v).card_eq_countP (P := fun i => f i = true)
  simpa [weight,List.ofFn_eq_map,← List.countP_eq_length_filter,List.countP_map,Function.comp_def] using h.symm

private theorem witness_weight (w : Word) :
    (Finset.univ.filter (fun i : Fin w.length => w.getD i.val false = true)).card = weight w := by
  rw [←weight_ofFn]
  congr 1
  exact List.ext_getElem (by simp) (by intro i h h'; simp)

private theorem vertices_fit (v : Nat) : v ≤ slots v + 1 := by
  induction v with
  | zero => decide
  | succ v ih =>
    have e : slots (v+1) = slots v + v := by
      simpa [slots,Nat.add_comm] using Nat.choose_succ_succ v 1
    rw [e]
    omega

theorem certificate_correct (x : Word) : Language Cover x ↔
    ∃ w : Word, w.length ≤ x.length ∧ verify x w = true := by
  classical
  constructor
  · rintro ⟨k,b,v,rfl,hlen,S,hk,hc⟩
    let f : Fin v → Bool := fun i => decide (i ∈ S)
    let w := List.ofFn f
    have len : w.length = v := List.length_ofFn
    have count : weight w = k := by simpa [w,weight_ofFn,f] using hk
    refine ⟨w,?_,?_⟩
    · have hv := vertices_fit v
      simp only [encode,List.length_append,List.length_replicate,List.length_cons,len,hlen]
      omega
    · simp only [verify,payload_encode,count,len,hlen,decide_true,Bool.true_and]
      apply (edges_spec b w).mpr
      intro j hj i hi he
      have hj' : j < v := by omega
      have hi' : i < v := by omega
      have h := hc ⟨i,hi'⟩ ⟨j,hj'⟩ hi he
      simpa [w,f,List.getD_eq_getElem _ _ (show i < w.length by omega),
        List.getD_eq_getElem _ _ hj,hi',hj'] using h
  · rintro ⟨w,_,hw⟩
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hw
    obtain ⟨⟨hx,hlen⟩,hedges⟩ := hw
    refine ⟨weight w,payload x,w.length,hx,hlen,Finset.univ.filter (fun i : Fin w.length =>
      w.getD i.val false = true),witness_weight w,?_⟩
    intro i j hij he
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using
      (edges_spec _ _).mp hedges j j.isLt i hij he

end CompactVertexCover

namespace CompactVertexCover

open Dependencies
open Dependencies.CompactCliqueCover
open PEqualNP.Library
open PEqualNP.Outside.L_lib_25639
open Words

private theorem weight_time {α : Type} {e : α → List Bool} {w : α → List Bool} (hw : W e w) :
    N e (fun x => weight (w x)) := by
  have h : Table.WordTime (List.filter id) := by
    apply Machines.filterMap_polyTime _ _ _ (fun b : Bool => if b then some true else none)
    intro x
    induction x with
    | nil => rfl
    | cons b xs ih => cases b <;> simp_all
  exact wLen (wOne hw h)

private theorem slots_time {α : Type} {e : α → List Bool} {n : α → Nat} (hn : N e n) :
    N e (fun x => slots (n x)) := by
  simpa only [slots,Nat.choose_two_right] using nDiv (nMul hn (nSub hn (nK 1))) (nK 2)

private theorem edges_time {α : Type} {e : α → List Bool} {b w : α → List Bool}
    (hb : W e b) (hw : W e w) : B e (fun x => edgesCovered (b x) (w x)) := by
  apply wForall (wLen hw)
  apply wForall (wIndex (e := e))
  let e' := extended (extended e)
  have i : N e' Prod.fst := wIndex
  have j : N e' (fun y => y.2.1) := wLift wIndex
  have bits : W e' (fun y => b y.2.2) := wLift (wLift hb)
  have wit : W e' (fun y => w y.2.2) := wLift (wLift hw)
  have idx := nAdd (nDiv (nMul j (nSub j (nK 1))) (nK 2)) i
  exact bOr (bOr (bNot (bGet bits idx)) (bGet wit i)) (bGet wit j)

private noncomputable def pairWord (p : CompactCliqueCover.Word × CompactCliqueCover.Word) :=
  pairB p.1 p.2

private theorem pairWord_time : ComputableInPolyTime encodePair id pairWord := by
  have h := Machines.cpt_comp (Machines.cpt_first (cpt_pairB2 Machines.cpt_id (cpt_const [])))
    Machines.cpt_append
  have he : (fun p : List Bool × List Bool => pairB p.1 [] ++ p.2) = pairWord := by
    funext p; simp [pairWord,Table.pairBits]
  exact he ▸ h

/-- A polynomial-time verifier on the project's tagged (input, witness) encoding. -/
theorem verify_polytime : ComputableInPolyTime encodePair Computability.encodeBool
    (fun p : List Bool × List Bool => verify p.1 p.2) := by
  have x : W pairWord Prod.fst := wEq (wFst wId) (fun p => congrArg Prod.fst (unpairB_pairB p.1 p.2))
  have w : W pairWord Prod.snd := wEq (wSnd wId) (fun p => congrArg Prod.snd (unpairB_pairB p.1 p.2))
  have b : W pairWord (fun p => payload p.1) := wOne x cpt_dropN
  have header := wApp (weight_time w) (wApp (wK [false]) b)
  have hv : B pairWord (fun p => verify p.1 p.2) := bAnd
    (bAnd (wSame x header) (nEq (wLen b) (slots_time (wLen w)))) (edges_time b w)
  obtain ⟨g,hg,eg⟩ := hv
  obtain ⟨machine⟩ := Machines.cpt_comp pairWord_time hg
  refine ⟨⟨machine.toTM2ComputableAux,machine.time,?_⟩⟩
  intro p
  have eq : g (pairWord p) = [verify p.1 p.2] := eg p
  have run := machine.outputsFun p
  change Turing.TM2OutputsInTime machine.tm _
    (some ((g (pairWord p)).map machine.outputAlphabet.invFun)) _ at run
  rw [eq] at run
  exact run

theorem vertexCover_mem_NP : {x | Language Cover x} ∈ NP := by
  refine ⟨{p | verify p.1 p.2 = true},Polynomial.X,
    ⟨fun p => verify p.1 p.2,fun _ => Iff.rfl,verify_polytime⟩,?_⟩
  intro x
  change Language Cover x ↔ ∃ w : List Bool,
    w.length ≤ (Polynomial.X : Polynomial Nat).eval x.length ∧ verify x w = true
  rw [Polynomial.eval_X]
  exact certificate_correct x

theorem vertexCover_npComplete : NPComplete {x | Language Cover x} :=
  ⟨vertexCover_mem_NP,CompactCNFClique.vertexCover_npHard⟩

-- The zero-edge mask has both a zero-vertex and a one-vertex interpretation.
example : verify [false] [] = true := by decide
example : verify [true,false] [true] = true := by decide
example : verify [true,true,false] [true] = false := by decide
-- On a two-vertex graph with one edge, either single endpoint suffices.
example : verify [true,false,true] [false,true] = true := by decide
example : verify [false,true] [false,false] = false := by decide
-- A missing delimiter and a nontriangular edge count both fail.
example : verify [true,true] [true,true] = false := by decide
example : verify [false,false,false] [false,false] = false := by decide

/-- Full public statement of task 8d68d6238176, spelling out the raw word layout,
the exact cardinality, and the location of every unordered pair in the edge mask. -/
theorem vertexCover_public_statement : NPComplete
    {x : List Bool | ∃ (v k : Nat) (bits : List Bool),
      x = List.replicate k true ++ false :: bits ∧ bits.length = v * (v-1) / 2 ∧
      ∃ S : Finset (Fin v), S.card = k ∧ ∀ i j : Fin v, i < j →
        bits.getD (j.val * (j.val-1) / 2 + i.val) false = true → i ∈ S ∨ j ∈ S} := by
  refine (congrArg NPComplete ?_).mpr vertexCover_npComplete
  ext x
  simp only [CompactCliqueCover.Language,Cover,edge,encode,slots,Nat.choose_two_right]
  constructor
  · rintro ⟨v,k,b,h⟩; exact ⟨k,b,v,h⟩
  · rintro ⟨k,b,v,h⟩; exact ⟨v,k,b,h⟩

end CompactVertexCover
