import CompactColoring

namespace OpenGoat.CompactColoring
open PEqualNP.Library PEqualNP.UniformTemplate

/-- Independent language definition, by assignments of three colors to vertices. -/
def graphLanguage : Language Bool := {x | false ∈ x ∧ (edges x).length = slots (count x) ∧
  ∃ f : Nat → Fin 3, ∀ j < count x, ∀ i < j,
    (edges x).getD (slots j + i) false = true → f i ≠ f j}

def paintBits (c : Fin 3) : Bool × Bool := (decide (c = 2), decide (c = 1))
private def readColor (p : Bool × Bool) : Fin 3 := if p.1 then 2 else if p.2 then 1 else 0

private theorem paint_read (p : Bool × Bool) (h : p ≠ (true,true)) :
    paintBits (readColor p) = p := by revert p; decide
private theorem read_paint (c : Fin 3) : readColor (paintBits c) = c := by revert c; decide
private theorem paint_legal (c : Fin 3) : paintBits c ≠ (true,true) := by revert c; decide

def writeWitness (f : Nat → Fin 3) (n : Nat) : Word :=
  (List.range (2*n)).map (fun k => if k % 2 = 0 then (paintBits (f (k/2))).1
    else (paintBits (f (k/2))).2)

theorem read_witness (f : Nat → Fin 3) {n i : Nat} (hi : i < n) :
    color (writeWitness f n) i = paintBits (f i) := by
  have h0 : 2*i < 2*n := by omega
  have h1 : 2*i+1 < 2*n := by omega
  simp [color, writeWitness, List.getD_eq_getElem?_getD, h0, h1,
    show (2*i+1)/2 = i by omega, show (2*i)/2 = i by omega,
    show (2*i+1)%2 = 1 by omega, show (2*i)%2 = 0 by omega]

theorem witness_iff (x : Word) : x ∈ graphLanguage ↔ ∃ w, Accepts x w := by
  constructor
  · rintro ⟨hd, he, f, hf⟩
    refine ⟨writeWitness f (count x), ⟨hd,he,by simp [writeWitness]⟩, ?_, ?_⟩
    · intro i hi
      rw [read_witness f hi]
      exact paint_legal _
    · intro j hj i hi edge h
      rw [read_witness f hj, read_witness f (hi.trans hj)] at h
      exact hf j hj i hi edge (by simpa only [read_paint] using congrArg readColor h)
  · rintro ⟨w, ⟨hd,he,_⟩, hp, hedge⟩
    refine ⟨hd, he, fun i => readColor (color w i), ?_⟩
    intro j hj i hi e same
    exact hedge j hj i hi e (by
      simpa only [paint_read _ (hp i (hi.trans hj)), paint_read _ (hp j hj)] using
        congrArg paintBits same)

theorem graph_in_NP : graphLanguage ∈ NP := by
  refine ⟨{p | Accepts p.1 p.2}, Polynomial.C 2 * Polynomial.X, verifier_in_polytime, ?_⟩
  intro x
  rw [witness_iff]
  constructor
  · rintro ⟨w,h⟩
    refine ⟨w,?_,h⟩
    have hn : count x ≤ x.length := PEqualNP.Outside.L_lib_25473_aux.T.Lib.Universal.hd_length x
    simpa [h.1.2.2] using Nat.mul_le_mul_left 2 hn
  · rintro ⟨w,_,h⟩; exact ⟨w,h⟩

def header (n : Nat) (e : Word) : Word := List.replicate n true ++ false :: e

@[simp] theorem count_header (n : Nat) (e : Word) : count (header n e) = n := by
  simp [count, header]
@[simp] theorem edges_header (n : Nat) (e : Word) : edges (header n e) = e := by
  simp [edges, header]

def graphWord (n m : Nat) : Word := header n ((List.range (slots n)).map m.testBit)

theorem slots_next (j : Nat) : slots (j+1) = slots j + j := by
  simpa only [slots, ← Nat.choose_two_right, Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ j 1

private theorem bit_bound {i j n : Nat} (hi : i < j) (hj : j < n) : slots j+i < slots n := by
  have h : slots (j+1) ≤ slots n := by
    simpa only [slots, ← Nat.choose_two_right] using Nat.choose_le_choose 2 (show j+1 ≤ n by omega)
  rw [slots_next] at h
  omega

theorem adj_ordered {i j : Nat} (m : Nat) (h : i < j) :
    adj m i j = m.testBit (slots j + i) := by
  simp [adj, pairIdx, slots, min_eq_left h.le, max_eq_right h.le, h.ne]

theorem adj_swap (m u v : Nat) : adj m u v = adj m v u := by
  simp only [adj, pairIdx, min_comm u v, max_comm u v, show (u != v) = (v != u) from bne_comm]

/-- Agreement with the project's exhaustive graph specification for every mask. -/
theorem canonical_iff (n m : Nat) : graphWord n m ∈ graphLanguage ↔ threeCol n m = true := by
  have bit (j i : Nat) (hj : j < n) (hi : i < j) :
      (edges (graphWord n m)).getD (slots j+i) false = adj m i j := by
    simp [graphWord, List.getD_eq_getElem?_getD, bit_bound hi hj, adj_ordered m hi]
  constructor
  · rintro ⟨_,_,f,hf⟩
    apply PEqualNP.Outside.L_lib_25473_aux.C.encode_col (fun i => (f i).val)
        (fun i _ => (f i).isLt)
    intro u hu v hv e heq
    have prop (i j : Nat) (hi : i < j) (hj : j < n) (a : adj m i j = true) : f i ≠ f j := by
      apply hf j (by simpa [graphWord] using hj) i hi
      exact (bit j i hj hi).trans a
    rcases lt_trichotomy u v with h | rfl | h
    · exact prop _ _ h hv e (Fin.ext heq)
    · simp [adj] at e
    · exact prop _ _ h hu ((adj_swap m v u).trans e) (Fin.ext heq.symm)
  · intro h
    obtain ⟨f,hf,hproper⟩ := PEqualNP.Outside.L_lib_25473_aux.C.decode_col h
    refine ⟨by simp [graphWord,header],by simp [graphWord],
      fun i => ⟨f i % 3, Nat.mod_lt _ (by decide)⟩,?_⟩
    intro j hj i hi e heq
    simp only [graphWord, count_header] at hj
    apply hproper i (hi.trans hj) j hj ((bit j i hj hi).symm.trans e)
    have v := congrArg Fin.val heq
    simpa only [Nat.mod_eq_of_lt (hf i (hi.trans hj)), Nat.mod_eq_of_lt (hf j hj)] using v

/-- A bounded canonical mask for any payload, with its low bit first. -/
private def number : Word → Nat
  | [] => 0
  | b :: bs => Nat.bit b (number bs)

private theorem number_bit : ∀ (bs : Word) (i : Nat), (number bs).testBit i = bs.getD i false
  | [], i => by simp [number]
  | b :: bs, 0 => by simp [number]
  | b :: bs, i+1 => by simpa only [number, Nat.testBit_succ, Nat.bit_div_two, List.getD_cons_succ]
                           using number_bit bs i

private theorem number_lt (bs : Word) : number bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => simpa only [number, List.length_cons, Nat.bit_lt_two_pow_succ_iff] using ih

private theorem header_recover (x : Word) (h : false ∈ x) : header (count x) (edges x) = x := by
  induction x with
  | nil => simp at h
  | cons b x ih =>
    cases b with
    | false => simp [header, count, edges]
    | true =>
      simp only [List.mem_cons, Bool.false_eq_true, false_or] at h
      simpa [header, count, edges, List.replicate_succ] using congrArg (true :: ·) (ih h)

private theorem mask_recover (x : Word) (hd : false ∈ x) (len : (edges x).length = slots (count x)) :
    ∃ m < 2 ^ slots (count x), graphWord (count x) m = x := by
  let bs := edges x
  refine ⟨number bs, ?_, ?_⟩
  · simpa only [bs, len] using number_lt bs
  · unfold graphWord
    rw [← len]
    have z : (List.range bs.length).map (number bs).testBit = bs := by
      apply List.ext_getElem
      · simp
      · intro i h₁ h₂
        simp [number_bit, List.getElem?_eq_getElem h₂]
    exact (congrArg (header (count x)) z).trans (header_recover x hd)

/-- Complete language characterization, including malformed inputs and bounded masks. -/
theorem encoded_language (x : Word) : x ∈ graphLanguage ↔
    ∃ n m, m < 2 ^ slots n ∧ x = graphWord n m ∧ threeCol n m = true := by
  constructor
  · intro hx
    have hd := hx.1
    have len := hx.2.1
    obtain ⟨m,hm,he⟩ := mask_recover x hd len
    exact ⟨count x,m,hm,he.symm,(canonical_iff _ _).mp (he.symm ▸ hx)⟩
  · rintro ⟨n,m,_,rfl,h⟩; exact (canonical_iff n m).mpr h

open PEqualNP.UniformTemplate in
/-- Direct interface stated with a bounded adjacency mask and the original
witness. This equality preserves the certificate byte for byte. -/
theorem mask_verifier : DecidableInPolyTime encodePair {p : Word × Word |
    ∃ n m, m < 2^slots n ∧ p.1 = graphWord n m ∧ p.2.length = 2*n ∧ Palette p.2 n ∧
      ∀ j < n, ∀ i < j, adj m i j = true → color p.2 i ≠ color p.2 j} := by
  convert verifier_in_polytime using 1
  ext ⟨x,w⟩
  constructor
  · rintro ⟨n,m,_,rfl,hw,hp,he⟩
    refine ⟨⟨by simp [graphWord,header],by simp [graphWord],by simpa [graphWord] using hw⟩,
      by simpa [graphWord] using hp, ?_⟩
    intro j hj i hi h
    simp only [graphWord,count_header] at hj
    apply he j hj i hi
    simpa [graphWord, List.getD_eq_getElem?_getD, bit_bound hi hj, adj_ordered m hi] using h
  · rintro ⟨⟨hd,len,hw⟩,hp,he⟩
    obtain ⟨m,hm,hx⟩ := mask_recover x hd len
    refine ⟨count x,m,hm,hx.symm,hw,hp,?_⟩
    intro j hj i hi h
    apply he j hj i hi
    have eqBits : (edges (graphWord (count x) m)).getD (slots j+i) false = adj m i j := by
      simp [graphWord,List.getD_eq_getElem?_getD,bit_bound hi hj,adj_ordered m hi]
    rw [hx] at eqBits
    exact eqBits.trans h

def positiveLanguage : Language Bool := {x | 0 < count x ∧ x ∈ graphLanguage}

theorem positive_in_NP : positiveLanguage ∈ NP := by
  refine ⟨{p | 0 < count p.1 ∧ Accepts p.1 p.2}, Polynomial.C 2 * Polynomial.X,
     positive_verifier_in_polytime, ?_⟩
  intro x
  change (0 < count x ∧ x ∈ graphLanguage) ↔ _
  rw [witness_iff]
  constructor
  · rintro ⟨hn,w,h⟩
    refine ⟨w,?_,hn,h⟩
    have hb : count x ≤ x.length := PEqualNP.Outside.L_lib_25473_aux.T.Lib.Universal.hd_length x
    simpa [h.1.2.2] using Nat.mul_le_mul_left 2 hb
  · rintro ⟨w,_,hn,h⟩; exact ⟨hn,w,h⟩

end OpenGoat.CompactColoring
