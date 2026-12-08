import OrderedColorCount
import Std.Tactic

/- Independent list-based DSATUR replay. The CLI runs the full 33,867-graph
   corpus. The small worked examples are also checked by Lean's kernel. -/
namespace Replay
abbrev Graph := Nat → Nat → Bool
abbrev Assign := List (Nat × Nat)
def degree (g : Graph) (vs : List Nat) (v : Nat) := (vs.filter (g v)).length

def shrink (g : Graph) (mode : Nat) : Nat → List Nat → List Nat
  | 0, vs => vs
  | fuel+1, vs => Id.run do
    if mode = 0 then return vs
    if let some v := vs.find? (fun v => degree g vs v ≤ 2) then
      return shrink g mode fuel (vs.erase v)
    if mode = 1 then return vs
    let dominated v := vs.any fun u => v != u && !g v u &&
      vs.all (fun w => !g v w || g u w)
    if let some v := vs.find? dominated then return shrink g mode fuel (vs.erase v)
    return vs

def blocked (g : Graph) (asgn : Assign) (v k : Nat) :=
  asgn.any fun (w,c) => c == k && g w v

def run (g : Graph) (core : List Nat) : Nat → List Nat → Assign → Nat → Bool × Nat
  | 0, todo, _, _ => (todo.isEmpty, 1)
  | fuel+1, todo, asgn, used => Id.run do
    let first :: rest := todo | return (true,1)
    let key v := (([0,1,2].filter (blocked g asgn v)).length, degree g core v)
    let v := rest.foldl (fun best w =>
      let (s,d) := key best
      let (t,e) := key w
      if t > s || (t == s && e > d) then w else best) first
    let mut visits := 1
    for k in List.range (min (used+1) 3) do
      unless blocked g asgn v k do
        let (ok,count) := run g core fuel (todo.erase v) ((v,k) :: asgn) (max used (k+1))
        visits := visits + count
        if ok then return (true,visits)
    return (false,visits)

def solve (n m mode : Nat) : Bool × Nat :=
  let g := OrderedColorCount.adj m
  let core := shrink g mode n (List.range n)
  run g core core.length core [] 0

def calls (n m : Nat) := ([0,1,2].map fun mode => solve n m mode)

theorem diamond_claw_and_biclique :
    calls 4 62 = [(true,5),(true,1),(true,1)] ∧
    calls 4 56 = [(true,5),(true,1),(true,1)] ∧
    calls 6 7672 = [(true,7),(true,7),(true,1)] := by decide

theorem target_examples :
    1000 * (solve 4 62 1).2 ≤ 999 * (solve 4 62 0).2 ∧
    100 * (solve 6 7672 2).2 ≤ 99 * (solve 6 7672 1).2 := by decide

def corpus : IO Unit := do
  let mut totals := #[0,0,0]
  let mut yes := 0
  let mut graphs := 0
  for i in List.range 6 do
    let n := i+1
    for m in List.range (2^(n*(n-1)/2)) do
      let baseline := solve n m 0
      for mode in List.range 3 do
        let (ok,cnt) := if mode = 0 then baseline else solve n m mode
        if ok != baseline.1 then throw (IO.userError s!"Decision mismatch at {n},{m},{mode}")
        totals := totals.modify mode (· + cnt)
      yes := yes + baseline.1.toNat
      graphs := graphs+1
  IO.println s!"graphs={graphs}, yes={yes}, calls={totals}"
  unless graphs == 33867 && yes == 28586 && totals == #[220429,61869,50214] do
    throw (IO.userError "Corpus totals differ")
end Replay

def main : IO Unit := Replay.corpus
