import Engine41
import Tables41
/-
  Chart41: the concrete table of the 4x4 two-pencil chart (1944 full rows), the branching rule and
  the five-pencil test.  (Jasonodomjr2 / Claude.)
-/
namespace C41

/-- Leaf of the radix tree at index `w` (`bit` is the weight of the top index bit). -/
def Tr.get : Tr → Nat → Nat → Tr
  | .node l r, bit, w =>
    bif Nat.beq (Nat.land w bit) 0 then l.get (Nat.div bit 2) w else r.get (Nat.div bit 2) w
  | t, _, _ => t

def rowOf (w : Nat) : Nat × Nat :=
  match TAB.get 1024 w with
  | .leaf a0 a1 _ => (a0, a1)
  | .node _ _ => (0, 0)

def tab : Tab := ⟨rowOf⟩

/-- Index of the highest set bit of a number below `2^2048` (binary search; used only as a branching rule). -/
def hbitAux : List Nat → Nat → Nat → Nat
  | [], _, w => w
  | k :: ks, c, w =>
    bif Nat.ble (Nat.pow 2 (Nat.add w k)) c then force (Nat.add w k) fun w' => hbitAux ks c w'
    else hbitAux ks c w

def hbit (c : Nat) : Nat := hbitAux [1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1] c 0

/-- Rows meeting every row of the list exactly once. -/
def baseOf : List Nat → Nat → Nat
  | [], b => b
  | r :: rs, b => force (Nat.land b (rowOf r).2) fun b' => baseOf rs b'

/-- Five-pencil test for one third class: no fourth and fifth class of four rows plus one further row. -/
def t5 (rows : List Nat) : Bool :=
  force (baseOf rows FULL) fun b => refute tab hbit 100000 b 4 b [4, 1]

/-- The same with the classes `sizes` after the third class. -/
def pureTest (rows : List Nat) (n : Nat) (sizes : List Nat) : Bool :=
  force (baseOf rows FULL) fun b => refute tab hbit 100000 b n b sizes

end C41
