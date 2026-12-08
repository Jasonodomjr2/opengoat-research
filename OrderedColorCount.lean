/- Independent, standalone check of the count in jascal's L_order_count,
   https://github.com/open-goat/pequalnp-proofs/discussions/214682
   This tests generalization beyond the torus parity pairs. The graph encoding
   and threeCol follow lean/PEqualNP/Defs/UniformTemplate.lean. -/
namespace OrderedColorCount

def dig (n t a : Nat) : Nat := (t / n ^ (a - 1)) % n

def pairIdx (u v : Nat) : Nat :=
  let lo := min u v
  let hi := max u v
  hi * (hi - 1) / 2 + lo

def adj (m u v : Nat) : Bool := u != v && Nat.testBit m (pairIdx u v)

def threeCol (n m : Nat) : Bool :=
  (List.range (3 ^ n)).any fun c =>
    (List.range n).all fun u => (List.range n).all fun v =>
      !(adj m u v && dig 3 c (u + 1) == dig 3 c (v + 1))

def markedCount (n m : Nat) : Nat :=
  let vs := List.range n
  let P u v := adj m u v && vs.all fun z => !(adj m u z && adj m v z)
  let EV u := vs.any fun v => P u v && vs.all fun w => !P u w || w == v
  let big p := vs.any fun q => P p q && decide (q < p)
  let Pi w := vs.any fun p => adj m w p && EV p && big p &&
    vs.all fun q => !(adj m w q && EV q && big q) || q == p
  let mark u := !EV u && vs.any fun v => P u v && !EV v && (Pi u == Pi v)
  (vs.filter mark).length

def accepts (n m : Nat) : Bool := markedCount n m % 16 == 0

-- Every canonical labelled simple graph on zero through three vertices.
theorem minimal_by_vertices :
    ((List.range 4).all fun n =>
      (List.range (2 ^ (n * (n - 1) / 2))).all fun m =>
        accepts n m == threeCol n m) = true := by decide

-- K4 and the empty graph have identical counts and opposite answers.
theorem count_collision :
    markedCount 4 63 = 0 ∧ markedCount 4 0 = 0 ∧
    accepts 4 63 = true ∧ threeCol 4 63 = false ∧ threeCol 4 0 = true := by decide

-- The same path ordered 0-1-2-3 and 2-0-1-3.
theorem path_label_dependence :
    markedCount 4 37 = 0 ∧ markedCount 4 19 = 2 ∧
    accepts 4 37 = true ∧ accepts 4 19 = false ∧
    threeCol 4 37 = true ∧ threeCol 4 19 = true := by decide

def relabel : Nat → Nat
  | 0 => 2
  | 1 => 0
  | 2 => 1
  | n => n

theorem same_path :
    ((List.range 4).map relabel == [2,0,1,3]) = true ∧
    ((List.range 4).all fun u => (List.range 4).all fun v =>
       adj 37 u v == adj 19 (relabel u) (relabel v)) = true := by decide

#print axioms minimal_by_vertices
#print axioms count_collision
#print axioms path_label_dependence
#print axioms same_path
end OrderedColorCount
