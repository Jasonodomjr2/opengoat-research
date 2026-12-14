import RunCore

/- Jasonodomjr2 with ChatGPT.
   Complete the ordinary rows by tails with a repeated zero.
   Each candidate records a row, a label, and its cost against the
   permutations. The omitted row forces all extras to meet at one
   zero and to have distinct labels. -/
namespace Packing43.Run
namespace Extra

abbrev Entry := Pair × Nat
abbrev Fact := Nat × Nat

@[inline] def fact (w : T) (x : Pair) : Fact := (agr w x.1, x.2)

/-- Stop on the first incompatible permutation. For each surviving tail
    we compute the counts just once and reuse them across labels. -/
def scan (w : T) : List Pair → Option (List Fact)
  | [] => some []
  | x :: xs =>
    let a := agr w x.1
    if a > 1 then none
    else (scan w xs).map fun rest => (a,x.2) :: rest

@[inline] def together (d : Nat) (r : Fact) : Nat :=
  r.1 + if d = r.2 then 1 else 0

@[inline] def oneCost (rs : List Fact) (d : Nat) : Nat :=
  (rs.filter fun r => together d r == 0).length

def marks : List Nat := [1,2,3,4,5]

def choices (xs : List Pair) (b : Nat) (w : T) : List Entry :=
  match scan w xs with
  | none => []
  | some rs => marks.filterMap fun d =>
      if rs.all (fun r => decide (together d r ≤ 1)) then
        let k := oneCost rs d
        if k ≤ b then some ((w,d),k) else none
      else none

@[inline] def rowCost (xs : List Pair) (x : Pair) : Nat :=
  oneCost (xs.map (fact x.1)) x.2

/-- Beyond five missed pairs every row can miss at most one other row. -/
def smallCost (xs : List Pair) : Bool :=
  let costs := xs.map (rowCost xs)
  decide (costs.sum ≤ 12) && (decide (costs.sum ≤ 10) || costs.all (fun c => decide (c ≤ 1)))

/-- Check the possible positions and first symbols of the omitted row. -/
def hole (xs : List Pair) : Bool :=
  vals.any fun a => marks.any fun v => xs.all fun x =>
    let other := (vals.filter fun j => j != a && x.1 j == 0).length
    decide ((if x.2 = v then 1 else 0) + other ≤ 1)

/-- Extras are visited in increasing label order. The price does not
    change after a choice because all the extra tails agree once. -/
@[inline] def next (c : Entry) (b : Nat) (d : Entry) : Bool :=
  decide (c.1.2 < d.1.2) && decide (d.2 ≤ b) && agr c.1.1 d.1.1 == 1

def search (xs : List Pair) (pool : List Entry) (n b : Nat) : Bool :=
  match n with
  | 0 => !(hole xs && smallCost xs)
  | n+1 =>
    decide (pool.length ≤ n) || pool.all fun c =>
      if c.2 ≤ b then
        let left := b - c.2
        search (c.1 :: xs) (pool.filter (next c left)) n left
      else true

end Extra

def finish (xs : List Pair) (pool : List T) (n b : Nat) : Bool :=
  Extra.search xs (pool.flatMap (Extra.choices xs b)) n b

end Packing43.Run
