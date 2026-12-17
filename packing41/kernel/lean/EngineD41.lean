import Engine41
import Chart41
import TableCheck41
import ExtTables41
/-
  EngineD41: the deleted-block check over the extended catalogue.
  (Research direction: Jasonodomjr2.  Written by Claude, an AI system.)

  A *row* is a triple `(pm, h1, h2)`: its point mask and the masks of the partial rows (indices of the
  extended catalogue) meeting it at least once / at least twice.  A configuration is a list of classes,
  each a list of rows.  `place core slots classes budget = true` is meant to say: it is impossible to
  add, for every entry `k` of `slots` in turn, a partial row `T` to class `k` which is disjoint from the
  rows of class `k`, meets every other row (grid blocks included) at most once and is disjoint from at
  least one row of the original configuration `core` outside class `k`, such that the total number of
  disjoint pairs (deleted block, row of `core` or grid block) is at most `budget`.

  For one slot the candidates are computed for all partial rows at once (bit-parallel), with threshold
  counters for the number of rows missed.  Soundness only uses that no admissible `T` is lost.
-/
namespace C41
noncomputable section

abbrev Row3 := Nat × Nat × Nat

def Tx.get : Tx → Nat → Nat → Tx
  | .node l r, bit, w =>
    bif Nat.beq (Nat.land w bit) 0 then l.get (Nat.div bit 2) w else r.get (Nat.div bit 2) w
  | t, _, _ => t

/-- Point mask of the partial row with index `t`. -/
def extPts (t : Nat) : Nat :=
  match XTAB.get 16384 t with
  | .leaf p => p
  | .node _ _ => 0

/-- Partial rows meeting the point set `pm` at least once (`h1`) and at least twice (`h2`). -/
def incAux : List (Nat × Nat) → Nat → Nat → Nat → Nat × Nat
  | [], _, h1, h2 => (h1, h2)
  | (b, p) :: l, pm, h1, h2 =>
    bif Nat.beq (Nat.land pm b) 0 then incAux l pm h1 h2
    else force (Nat.lor h2 (Nat.land h1 p)) fun h2' => force (Nat.lor h1 p) fun h1' => incAux l pm h1' h2'

/-- The row of a point mask. -/
def row3 (pm : Nat) : Row3 := (pm, (incAux XPTL pm 0 0).1, (incAux XPTL pm 0 0).2)

/-- The row of a point mask, handed to the continuation with all three components evaluated. -/
def rowK {β : Type} (pm : Nat) (k : Row3 → β) : β :=
  match incAux XPTL pm 0 0 with
  | (h1, h2) => force pm fun pm' => force h1 fun a => force h2 fun b => k (pm', a, b)

/-- Candidates disjoint from the rows of the own class. -/
def ownFold : List Row3 → Nat → Nat
  | [], ok => ok
  | (_, h1, _) :: l, ok => force (Nat.xor ok (Nat.land ok h1)) fun ok' => ownFold l ok'

/-- Threshold counters: entry `j` collects the partial rows missing at least `j+1` of the rows seen. -/
def cntUpd (miss : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | prev, c :: cs => force (Nat.lor c (Nat.land prev miss)) fun c' => c' :: cntUpd miss c cs

/-- Candidates meeting none of the rows twice. -/
def okFold : List Row3 → Nat → Nat
  | [], ok => ok
  | (_, _, h2) :: l, ok => force (Nat.xor ok (Nat.land ok h2)) fun ok' => okFold l ok'

/-- Counters after all rows of the list: how many of them a partial row misses. -/
def cntFold : List Row3 → List Nat → List Nat
  | [], cs => cs
  | (_, h1, _) :: l, cs =>
    force (Nat.xor XFULL (Nat.land XFULL h1)) fun miss => cntFold l (cntUpd miss XFULL cs)

def lastOr : Nat → List Nat → Nat
  | a, [] => a
  | _, c :: cs => lastOr c cs

/-- Candidates missing at least one row and not more than allowed (the last counter). -/
def finalCand (ok : Nat) : List Nat → Nat
  | [] => 0
  | c1 :: cs => force (Nat.land ok c1) fun a => Nat.xor a (Nat.land a (lastOr c1 cs))

/-- Number of rows of the list disjoint from the point mask `pm` (added to `n`). -/
def missCount (pm : Nat) : List Row3 → Nat → Nat
  | [], n => n
  | (q, _, _) :: l, n =>
    bif Nat.beq (Nat.land pm q) 0 then missCount pm l (Nat.succ n) else missCount pm l n

def ownOf : List (List Row3) → Nat → List Row3
  | [], _ => []
  | c :: _, 0 => c
  | _ :: l, k+1 => ownOf l k

/-- All rows outside class `k`, followed by the grid rows (`i` is the index of the first class of the list). -/
def othersOf : List (List Row3) → Nat → Nat → List Row3
  | [], _, _ => GRIDR
  | c :: l, i, k => bif Nat.beq i k then othersOf l (Nat.succ i) k else c ++ othersOf l (Nat.succ i) k

def addTo : List (List Row3) → Nat → Row3 → List (List Row3)
  | [], 0, r => [[r]]
  | [], k+1, r => [] :: addTo [] k r
  | c :: l, 0, r => (r :: c) :: l
  | c :: l, k+1, r => c :: addTo l k r

def hbitX (c : Nat) : Nat := hbitAux [16384, 8192, 4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1] c 0

/-- Loop over the candidates of one slot: `true` iff the continuation refutes every one of them. -/
def candLoop (K : Nat → Nat → Bool) (others : List Row3) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, cand =>
    match cand with
    | 0 => true
    | c+1 =>
      force (hbitX (c+1)) fun t =>
      force (Nat.xor (c+1) (Nat.land (c+1) (Nat.pow 2 t))) fun cand' =>
      force (extPts t) fun pm =>
        K pm (missCount pm others 0) && candLoop K others fuel cand'

/-- `true` iff the deleted blocks of the slots cannot be placed.  `core` is the configuration before
    any deleted block was added; a deleted block must be disjoint from at least one row of `core` outside
    its class (grid rows included), and the number of such disjoint pairs is at most `budget` in total. -/
def place (core : List (List Row3)) : List Nat → List (List Row3) → Nat → Bool
  | [], _, _ => false
  | k :: slots, classes, budget =>
    match Nat.sub budget slots.length with
    | 0 => true
    | here+1 =>
      force (okFold (othersOf classes 0 k) (ownFold (ownOf classes k) XFULL)) fun ok =>
      force (finalCand ok (cntFold (othersOf core 0 k) (List.replicate (here+2) 0))) fun cand =>
        candLoop (fun pm nm => rowK pm fun r => place core slots (addTo classes k r) (Nat.sub budget nm))
          (othersOf core 0 k) 30000 cand

/-- Slots of a role: class `i` receives `cap − size` deleted blocks; `none` if a class exceeds its cap. -/
def slotsOf : List Nat → List (List Row3) → Nat → Option (List Nat)
  | [], _, _ => some []
  | cap :: caps, [], i =>
    match slotsOf caps [] (Nat.succ i) with
    | none => none
    | some s => some (List.replicate cap i ++ s)
  | cap :: caps, c :: l, i =>
    bif Nat.ble c.length cap then
      match slotsOf caps l (Nat.succ i) with
      | none => none
      | some s => some (List.replicate (Nat.sub cap c.length) i ++ s)
    else none

def roleCheck (classes : List (List Row3)) (caps : List Nat) : Bool :=
  match slotsOf caps classes 0 with
  | none => true
  | some slots => place classes slots classes 5

/-- The ten ways to distribute the caps 4,4,4,3,3 over five classes. -/
def ROLES : List (List Nat) :=
  [[4,4,4,3,3], [4,4,3,4,3], [4,4,3,3,4], [4,3,4,4,3], [4,3,4,3,4], [4,3,3,4,4],
   [3,4,4,4,3], [3,4,4,3,4], [3,4,3,4,4], [3,3,4,4,4]]

/-- Rows of a class of catalogue rows, in continuation-passing style. -/
def classK {β : Type} : List Nat → List Row3 → (List Row3 → β) → β
  | [], acc, k => k acc
  | r :: rs, acc, k => rowK (ptsOf r) fun x => classK rs (x :: acc) k

def classesK {β : Type} : List (List Nat) → List (List Row3) → (List (List Row3) → β) → β
  | [], acc, k => k acc
  | c :: cs, acc, k => classK c [] fun x => classesK cs (x :: acc) k

/-- Fill up to five classes with empty ones. -/
def pad5 : List (List Row3) → List (List Row3)
  | [a] => [a, [], [], [], []]
  | [a, b] => [a, b, [], [], []]
  | [a, b, c] => [a, b, c, [], []]
  | [a, b, c, d] => [a, b, c, d, []]
  | l => l

/-- The deleted-block check of a core, given as a path (classes of catalogue rows, the third class last).
    The classes are numbered in the order in which they were chosen (third class first). -/
def delCheck (path : List (List Nat)) : Bool :=
  classesK path [] fun classes => ROLES.all fun caps => roleCheck (pad5 classes) caps

end
end C41
