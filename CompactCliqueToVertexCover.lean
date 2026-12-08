import PEqualNP.Outside.L_lib_25639
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic

/-!
CLIQUE to exact-size VERTEX COVER on the public compact graph format.
A word is a unary parameter, a zero delimiter, and a triangular edge mask.
The source and target specifications quantify over all graph sizes, including zero.
This file supplies the reduction component of OpenGoat task 8d68d6238176.
The theorem to import is CompactCliqueCover.clique_to_vertexCover.

Based on the public task description and the upstream polynomial-time word calculus in
PEqualNP.Outside.L_lib_25639, at open-goat/pequalnp-proofs revision
4db4bf951404b36631eab8311508cfb712268273, using Lean 4.36.0.
From that checkout's lean directory, build PEqualNP.Outside.L_lib_25639 with Lake,
then run lake env lean on this file. The graph equivalence is the standard reduction.
-/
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

namespace CompactCliqueCover

-- The same empty mask can encode either zero or one vertex.
example : reduce (encode 0 []) = encode 1 [] := by decide
example : reduce (encode 1 []) = encode 0 [] := by decide
-- Two vertices and three requested clique members: preserve the no answer.
example : reduce (encode 3 [false]) = [] := by decide
-- Missing delimiter and nontriangular mask lengths.
example : reduce [true,true] = [] := by decide
example : reduce (encode 0 [false,true]) = [] := by decide
-- On three vertices, pair (0,2) is the middle edge bit.
example : reduce (encode 2 [false,true,false]) = encode 1 [true,false,true] := by decide

end CompactCliqueCover
