import PEqualNP.Outside.L_lib_25639
import PEqualNP.Outside.L_lib_25473

/-! A polynomial-time verifier for the compact graph and interleaved witness. -/
namespace OpenGoat.CompactColoring
open PEqualNP.Library
open PEqualNP.Outside.L_lib_25639.Words
abbrev Word := List Bool

def slots (j : Nat) := j * (j - 1) / 2
def count (x : Word) := (x.takeWhile id).length
def edges (x : Word) := (x.dropWhile id).tail
def color (w : Word) (i : Nat) : Bool × Bool :=
  (w.getD (2*i) false, w.getD (2*i+1) false)

def Format (x w : Word) : Prop :=
  false ∈ x ∧ (edges x).length = slots (count x) ∧ w.length = 2 * count x

def Palette (w : Word) (n : Nat) : Prop := ∀ i < n, color w i ≠ (true, true)

def Proper (e w : Word) (n : Nat) : Prop :=
  ∀ j < n, ∀ i < j, e.getD (slots j + i) false = true → color w i ≠ color w j

def Accepts (x w : Word) : Prop :=
  Format x w ∧ Palette w (count x) ∧ Proper (edges x) w (count x)

def formatB (x w : Word) :=
  decide (count x < x.length) && decide ((edges x).length = slots (count x)) &&
    decide (w.length = 2 * count x)
def paletteB (w : Word) (n : Nat) := (List.range n).all (fun i =>
  !((color w i).1 && (color w i).2))
def properB (e w : Word) (n : Nat) := (List.range n).all (fun j => (List.range j).all (fun i =>
  !e.getD (slots j + i) false || !((color w i).1 == (color w j).1 &&
                                     (color w i).2 == (color w j).2)))
def check (x w : Word) := formatB x w && (paletteB w (count x) && properB (edges x) w (count x))

private theorem delimiter (x : Word) : count x < x.length ↔ false ∈ x := by
  induction x with
  | nil => simp [count]
  | cons b x ih => cases b <;> simp_all [count]

theorem check_spec (x w : Word) : check x w = true ↔ Accepts x w := by
  have p (a b : Bool) : (!(a && b)) = true ↔ (a,b) ≠ (true,true) := by
    cases a <;> cases b <;> decide
  have e (v a b c d : Bool) :
      (!v || !((a == c) && (b == d))) = true ↔ (v = true → (a,b) ≠ (c,d)) := by
    cases v <;> cases a <;> cases b <;> cases c <;> cases d <;> decide
  simp only [check, Accepts, Format, Palette, Proper, formatB, paletteB, properB,
    color, Bool.and_eq_true, decide_eq_true_eq, delimiter, List.all_eq_true, List.mem_range, p, e,
    and_assoc]

open PEqualNP.Outside.L_lib_25639 in
private theorem slotsTime {α : Type} {d : α → Word} {n : α → Nat} (h : N d n) :
    N d (fun a => slots (n a)) := nDiv (nMul h (nSub h (nK 1))) (nK 2)

private theorem bitTimes {α : Type} {d : α → Word} {w : α → Word} {i : α → Nat}
    (hw : W d w) (hi : N d i) :
    B d (fun a => (color (w a) (i a)).1) ∧ B d (fun a => (color (w a) (i a)).2) :=
  ⟨bGet hw (nMul (nK 2) hi), bGet hw (nAdd (nMul (nK 2) hi) (nK 1))⟩

private theorem equalBits {α : Type} {d : α → Word} {f g : α → Bool} (hf : B d f) (hg : B d g) :
    B d (fun a => f a == g a) := by
  apply wEq (wIf hf hg (bNot hg))
  intro x; cases h : f x <;> cases h' : g x <;> simp [h,h']

/-- A verifier over two word-valued inputs, compiled using the checked bounded loops in L-lib-25639. -/
theorem check_time {α : Type} {d : α → Word} {x w : α → Word} (hx : W d x) (hw : W d w) :
    B d (fun a => check (x a) (w a)) := by
  have hn : N d (fun a => count (x a)) := wLen (wOne hx cpt_hd)
  have he : W d (fun a => edges (x a)) := wOne hx cpt_dropN
  have hfmt : B d (fun a => formatB (x a) (w a)) :=
    bAnd (bAnd (nLt hn (wLen hx)) (nEq (wLen he) (slotsTime hn))) (nEq (wLen hw) (nMul (nK 2) hn))
  have pair := bitTimes (wLift hw) (wIndex (e := d))
  have hp : B d (fun a => paletteB (w a) (count (x a))) :=
    wForall (f := fun i a => !((color (w a) i).1 && (color (w a) i).2)) hn
      (bNot (bAnd pair.1 pair.2))
  apply bAnd hfmt (bAnd hp ?_)
  apply wForall (n := fun a => count (x a)) (f := fun j a =>
    (List.range j).all fun i => !(edges (x a)).getD (slots j+i) false ||
      !((color (w a) i).1 == (color (w a) j).1 && (color (w a) i).2 == (color (w a) j).2)) hn
  apply wForall (n := Prod.fst) (f := fun i y => !(edges (x y.2)).getD (slots y.1+i) false ||
    !((color (w y.2) i).1 == (color (w y.2) y.1).1 &&
      (color (w y.2) i).2 == (color (w y.2) y.1).2)) wIndex
  have I := wIndex (e := extended d)
  have J := wLift (wIndex (e := d))
  have wi := bitTimes (wLift (wLift hw)) I
  have wj := bitTimes (wLift (wLift hw)) J
  exact bOr (bNot (bGet (wLift (wLift he)) (nAdd (slotsTime J) I)))
    (bNot (bAnd (equalBits wi.1 wj.1) (equalBits wi.2 wj.2)))

/-- Move a word-calculus verifier onto the tagged pair alphabet used by Library.NP. -/
theorem pair_decider (f : Word → Word → Bool)
    (ht : ∀ {α : Type} {d : α → Word} {x w : α → Word}, W d x → W d w → B d (fun a => f (x a) (w a))) :
    DecidableInPolyTime encodePair {p : Word × Word | f p.1 p.2 = true} := by
  let pack (p : Word × Word) := PEqualNP.Outside.L_lib_25473_aux.T.Lib.Universal.pairB p.1 p.2
  have hx : W pack Prod.fst := ⟨_, cpt_unpairB1, fun p => by
    exact congrArg Prod.fst (unpairB_pairB p.1 p.2)⟩
  have hw : W pack Prod.snd := ⟨_, cpt_unpairB2, fun p => by
    exact congrArg Prod.snd (unpairB_pairB p.1 p.2)⟩
  obtain ⟨g,hg,h⟩ := ht hx hw
  refine ⟨fun p => f p.1 p.2, fun _ => Iff.rfl, ?_⟩
  have hpack : ComputableInPolyTime encodePair id pack :=
    PEqualNP.Outside.L_lib_25473_aux.T.Lib.Universal.cpt_pairB
  have hraw := PEqualNP.Outside.L_lib_25639.Machines.cpt_comp hpack hg
  obtain ⟨machine⟩ := hraw
  refine ⟨{ machine with outputsFun := ?_ }⟩
  intro p
  have ho := machine.outputsFun p
  change Turing.TM2OutputsInTime _ _ (some ((g (pack p)).map machine.outputAlphabet.invFun)) _ at ho
  rw [h p] at ho
  exact ho

theorem verifier_in_polytime : DecidableInPolyTime encodePair
    {p : Word × Word | Accepts p.1 p.2} := by
  have h := pair_decider check check_time
  convert h using 1
  exact Set.ext (fun p => (check_spec p.1 p.2).symm)

theorem positive_verifier_in_polytime : DecidableInPolyTime encodePair
    {p : Word × Word | 0 < count p.1 ∧ Accepts p.1 p.2} := by
  have h := pair_decider (fun x w => decide (0 < count x) && check x w) (by
    intro α d x w hx hw
    exact bAnd (nLt (nK 0) (wLen (wOne hx cpt_hd))) (check_time hx hw))
  convert h using 1
  ext p
  simp only [Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq, check_spec]

end OpenGoat.CompactColoring
