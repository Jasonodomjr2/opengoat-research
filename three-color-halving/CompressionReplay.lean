import Instance

/-! Finite replay on the archived labeled timeout. Numeric IDs stay fixed;
membership marks the surviving representatives. Contracting redirects edges
and removes duplicates. -/
namespace CompressionReplay

abbrev Rows := Array (List Nat)
structure Graph where
  rows : Rows
  ids : List Nat

def initial : Graph := ⟨HalvingInstance.rows, List.range HalvingInstance.rows.size⟩
def ns (g : Graph) (u : Nat) := g.rows[u]?.getD []

def merge (g : Graph) (u v : Nat) : Graph :=
  let redirect := fun (j : Nat) => if j = v then u else j
  let rows := (List.range g.rows.size).toArray.map fun i =>
    if i = v then []
    else ((if i = u then ns g u ++ ns g v else ns g i).map redirect).eraseDups
  ⟨rows, g.ids.erase v⟩

def induced (g : Graph) (ids : List Nat) : Graph :=
  ⟨g.rows.map (List.filter ids.contains), ids⟩

def diamonds (g : Graph) : List (Nat × Nat × Nat × Nat) := Id.run do
  let mut result := []
  for a in g.ids do
    for b in ns g a do
      if a < b then
        let common := (ns g a).filter (ns g b).contains
        for u in common do
          for v in common do
            if u < v && !(ns g u).contains v then
              result := (a,b,u,v) :: result
  return result.reverse

def one := merge initial 132 437
def two := merge one 360 579

def peelTrace : Bool × List Nat := HalvingInstance.removed.foldl
  (fun s v => (s.1 && s.2.contains v && ((ns two v).filter s.2.contains).length ≤ 2,
               s.2.erase v)) (true, two.ids)

def core := induced two peelTrace.2

def maxHit (g : Graph) := (g.ids.map (fun v => 1 + (ns g v).length)).foldl max 0

def edgeEnds (g : Graph) := (g.ids.map (fun v => (ns g v).length)).sum

def simple (g : Graph) : Bool := decide g.ids.Nodup && g.ids.all fun v =>
  let n := ns g v
  decide n.Nodup && n.all fun u => u != v && g.ids.contains u && (ns g u).contains v

-- Previously published full coloring from commit 301d135f, in the original vertex order.
def witness : Array Nat := #[0,0,1,2,1,0,2,0,0,2,1,1,2,1,2,2,1,1,0,0,2,0,2,1,1,2,2,1,0,1,0,2,2,2,0,2,1,0,2,0,1,1,1,1,1,0,2,0,2,2,2,2,2,0,0,2,1,1,1,0,2,1,2,2,0,0,1,0,0,1,1,0,1,0,2,1,1,0,0,0,2,2,1,0,1,0,0,2,2,1,2,2,2,2,1,1,0,0,2,1,1,0,0,2,1,1,0,0,2,2,1,2,2,0,2,2,1,1,0,0,1,2,0,2,2,1,2,1,2,1,2,1,1,0,0,0,0,2,2,0,1,1,2,0,2,2,2,0,2,0,0,0,0,1,1,1,2,2,1,0,1,2,1,2,0,0,2,1,1,0,1,1,0,0,2,0,0,0,2,1,0,0,1,2,1,1,2,2,2,1,0,1,1,0,0,2,1,0,0,2,0,1,0,0,2,2,1,0,2,1,1,1,2,2,0,0,2,2,2,2,2,0,1,0,1,1,0,2,0,0,1,0,2,0,0,0,1,2,2,1,0,1,0,2,1,2,1,2,0,2,0,0,1,2,2,1,2,1,0,2,1,1,0,1,0,0,0,2,1,0,2,1,1,1,2,1,2,0,2,2,1,1,1,1,1,0,2,1,0,0,1,2,0,2,2,1,1,0,0,1,1,2,1,0,0,1,1,2,0,1,0,1,2,2,0,0,2,0,2,2,0,2,1,0,0,0,2,0,2,2,1,2,0,1,2,0,1,2,2,1,1,0,2,2,0,1,2,1,2,0,0,1,2,1,2,0,1,0,0,1,1,2,2,2,1,0,0,2,0,0,1,2,1,2,0,0,0,0,1,1,2,0,0,0,1,2,2,0,0,1,0,0,0,2,1,0,2,1,0,0,2,2,2,1,1,0,0,0,2,1,1,0,0,1,0,0,1,1,0,0,2,0,1,2,1,1,2,0,0,0,2,0,1,0,1,1,0,1,2,1,2,0,1,0,1,2,0,1,0,1,0,0,2,0,0,2,0,2,2,0,2,0,0,1,2,0,1,1,1,2,0,0,0,1,0,0,1,1,2,1,0,0,0,2,2,2,2,2,0,2,1,0,1,2,0,1,1,0,1,1,2,2,1,2,2,1,0,1,2,2,1,0,2,1,0,2,0,1,1,0,0,2,1,2,0,0,1,2,0,2,1,0,1,2,2,2,1,2,0,0,1,1,2,1,2,1,1,1,1,1,0,1,1,1,1,1,1,0,1,2,1,0,1,1,0,0,0,2,1,1,2,2,0,0,1,2,1,0,0,1,0,2,1,1,1,0,1,1,2,0,1,1,0,0,2,0,0,1,0,0,2,1,2,1,1,0,2,1,2,0,2,2,2,0,2,1,1,0,2,2,0,0,0,1,2,2,1,1,1,0,0,0,0,1,2,0,1,0,2,1]

def agrees (g : Graph) : Bool := g.ids.all fun v =>
  witness[v]! < 3 && (ns g v).all fun u => witness[v]! != witness[u]!

theorem benchmark :
    diamonds initial = [(130,149,132,437),(326,585,360,579)] ∧
    diamonds one = [(326,585,360,579)] ∧ diamonds two = [] ∧
    simple two = true ∧ two.ids.length = 638 ∧ edgeEnds two = 2944 ∧ maxHit two = 14 ∧
    peelTrace.1 = true ∧ simple core = true ∧ core.ids.length = 523 ∧
    edgeEnds core = 2580 ∧ diamonds core = [] ∧
    (core.ids.all fun v => (ns core v).length ≥ 3) = true ∧ maxHit core = 13 ∧
    witness.size = 640 ∧ agrees initial = true ∧ agrees two = true ∧ agrees core = true :=
  by native_decide

#print axioms benchmark
end CompressionReplay
