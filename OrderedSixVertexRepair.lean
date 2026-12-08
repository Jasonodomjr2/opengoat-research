/-! Six-vertex local checks and greedy extension for the ordered count.
    Standalone; run with Lean 4.36.0: lean OrderedSixVertexRepair.lean
    The definitions through preserves_every_correct_answer reproduce the earlier repair.
    Source of the ordered statistic: OpenGoat discussion 214682, jascal, L_order_count.
    Graph encoding follows PEqualNP/Defs/UniformTemplate.lean. -/
namespace OrderedSixVertexRepair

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

/- A K4 certifies NO. A valid first-fit colouring certifies YES.
   Use the original ordered count only when neither certificate is found. -/
def hasK4 (n m : Nat) : Bool :=
  (List.range n).any fun d => (List.range d).any fun c => adj m c d &&
    (List.range c).any fun b => adj m b c && adj m b d &&
      (List.range b).any fun a => adj m a b && adj m a c && adj m a d

def proper (n m code : Nat) : Bool :=
  (List.range n).all fun u => (List.range n).all fun v =>
    !(adj m u v && dig 3 code (u+1) == dig 3 code (v+1))

def greedyCode (n m : Nat) : Nat :=
  (List.range n).foldl (fun code u =>
    let available := fun k => (List.range u).all fun v =>
      !(adj m u v && dig 3 code (v+1) == k)
    -- If all three colours clash, write zero. The final certificate check
    -- detects that clash. The modulus keeps the candidate in the search space.
    let k := ([0,1,2].find? available).getD 0
    code + k * 3^u) 0 % 3^n

def repaired (n m : Nat) : Bool :=
  !hasK4 n m && (proper n m (greedyCode n m) || accepts n m)

private theorem fits_of_proper {n m c} (hc : c < 3^n) (h : proper n m c = true) :
    threeCol n m = true := by
  exact List.any_eq_true.mpr ⟨c, List.mem_range.mpr hc, h⟩

private theorem different {n m code u v} (h : proper n m code = true)
    (hu : u < n) (hv : v < n) (he : adj m u v = true) :
    dig 3 code (u+1) ≠ dig 3 code (v+1) := by
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h u (List.mem_range.mpr hu)) v (List.mem_range.mpr hv)
  simpa [he] using h'

private theorem k4_impossible {n m} (hk : hasK4 n m = true) : threeCol n m = false := by
  rw [Bool.eq_false_iff]
  intro ht
  obtain ⟨code, _, h⟩ := List.any_eq_true.mp ht
  change proper n m code = true at h
  simp only [hasK4, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hk
  obtain ⟨d, hd, c, hc, hcd, b, hb, ⟨hbc,hbd⟩, a, ha, ⟨⟨hab,hac⟩,had⟩⟩ := hk
  have an : a < n := by omega
  have bn : b < n := by omega
  have cn : c < n := by omega
  have ab := different h an bn hab
  have ac := different h an cn hac
  have ad := different h an hd had
  have bc := different h bn cn hbc
  have bd := different h bn hd hbd
  have cd := different h cn hd hcd
  have bound (v : Nat) : dig 3 code (v+1) < 3 := Nat.mod_lt _ (by decide)
  have := bound a
  have := bound b
  have := bound c
  have := bound d
  omega

/-- Thus either member of every correctly classified torus pair retains its
    answer under every numbering covered by the original theorem. -/
theorem preserves_every_correct_answer (n m : Nat)
    (original : accepts n m = threeCol n m) : repaired n m = threeCol n m := by
  cases hk : hasK4 n m with
  | true => simp [repaired, hk, k4_impossible hk]
  | false =>
    cases hp : proper n m (greedyCode n m) with
    | false => simp [repaired, hk, hp, original]
    | true =>
      have hc : greedyCode n m < 3^n := Nat.mod_lt _ (by exact Nat.pow_pos (by decide))
      simp [repaired, hk, hp, fits_of_proper hc hp]


-- Pack a list of ternary digits, first entry least significant.
def pack : List Nat → Nat
  | [] => 0
  | x :: xs => x + 3 * pack xs

private theorem pack_bound (xs : List Nat) (h : ∀ x ∈ xs, x < 3) :
    pack xs < 3 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [pack, List.length_cons, Nat.pow_succ]
    omega

private theorem digit_pack (xs : List Nat) (h : ∀ x ∈ xs, x < 3) (i : Nat) (hi : i < xs.length) :
    dig 3 (pack xs) (i+1) = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, y < 3 := fun y hy => h y (by simp [hy])
    cases i with
    | zero => simp [dig, pack, Nat.mod_eq_of_lt hx]
    | succ i =>
      have hit : i < xs.length := by simpa using hi
      have step : (x + 3 * pack xs) / 3 = pack xs := by omega
      change ((x + 3 * pack xs) / 3 ^ (i+1)) % 3 = xs[i]
      rw [Nat.pow_succ, Nat.mul_comm (3^i), ← Nat.div_div_eq_div_mul, step]
      exact ih ht i hit

-- Does the induced graph on this ordered list admit a local three-colouring?
def localOK (m : Nat) (vs : List Nat) : Bool :=
  (List.range (3^vs.length)).any fun code =>
    (List.range vs.length).all fun i => (List.range vs.length).all fun j =>
      !(adj m vs[i]! vs[j]! && dig 3 code (i+1) == dig 3 code (j+1))

private theorem restrict_colouring {n m : Nat} (hc : threeCol n m = true)
    (vs : List Nat) (bounds : ∀ v ∈ vs, v < n) : localOK m vs = true := by
  obtain ⟨code, _, good⟩ := List.any_eq_true.mp hc
  change proper n m code = true at good
  let cols := vs.map (fun v => dig 3 code (v+1))
  have len : cols.length = vs.length := by simp [cols]
  have bd : ∀ x ∈ cols, x < 3 := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.mod_lt _ (by decide)
  apply List.any_eq_true.mpr
  refine ⟨pack cols, List.mem_range.mpr (len ▸ pack_bound cols bd), ?_⟩
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  have ci := digit_pack cols bd i (by omega)
  have cj := digit_pack cols bd j (by omega)
  have pair := List.all_eq_true.mp (List.all_eq_true.mp good vs[i] (List.mem_range.mpr
    (bounds _ (List.getElem_mem hi')))) vs[j] (List.mem_range.mpr (bounds _ (List.getElem_mem hj')))
  simpa [ci,cj,cols,List.getElem!_eq_getElem?_getD,hi',hj'] using pair

-- Test all size-k subsets without constructing the power set. With k fixed at
-- six the recursion visits polynomially many nodes.
def allSubsets (m k : Nat) (rest chosen : List Nat) : Bool :=
  match rest with
  | [] => if k = 0 then localOK m chosen else true
  | v::vs => match k with
    | 0 => localOK m chosen
    | r+1 => allSubsets m r vs (v::chosen) && allSubsets m (r+1) vs chosen
termination_by structural rest

private theorem subsets_sound {n m} (hc : threeCol n m = true) (rest : List Nat) :
    ∀ k chosen, (∀ v ∈ rest, v < n) → (∀ v ∈ chosen, v < n) →
      allSubsets m k rest chosen = true := by
  induction rest with
  | nil =>
    intro k chosen _ hb
    cases k with
    | zero => simpa [allSubsets] using restrict_colouring hc chosen hb
    | succ k => simp [allSubsets]
  | cons v vs ih =>
    intro k chosen ha hb
    have ht : ∀ u ∈ vs, u < n := fun u hu => ha u (by simp [hu])
    cases k with
    | zero => simpa [allSubsets] using restrict_colouring hc chosen hb
    | succ k =>
      have hv := ha v (by simp)
      have hch : ∀ u ∈ v::chosen, u < n := by simpa using And.intro hv hb
      simp [allSubsets, ih k (v::chosen) ht hch, ih (k+1) chosen ht hb]

-- Keep colours for the first six vertices, then first-fit the remaining labels.
-- A failed greedy attempt can only withhold a YES certificate.
def completeSeed (n m seed : Nat) : Nat :=
  ((List.range n).drop 6).foldl (fun code u =>
    let available := fun k => (List.range u).all fun v =>
      !(adj m u v && dig 3 code (v+1) == k)
    let k := ([0,1,2].find? available).getD 0
    code + k * 3^u) seed % 3^n

def extendsSeed (n m : Nat) : Bool :=
  (List.range (3^(min n 6))).any fun c => proper (min n 6) m c && proper n m (completeSeed n m c)

private theorem extension_sound {n m} (hy : extendsSeed n m = true) : threeCol n m = true := by
  obtain ⟨c, _, h⟩ := List.any_eq_true.mp hy
  simp only [Bool.and_eq_true] at h
  exact fits_of_proper (c := completeSeed n m c) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    h.2

private theorem all_mem_congr {p q : Nat → Bool} (xs : List Nat)
    (h : ∀ x ∈ xs, p x = q x) : xs.all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [hh,ht]

private theorem local_prefix (n m : Nat) :
    localOK m (List.range n) = threeCol n m := by
  unfold localOK threeCol
  simp only [List.length_range]
  apply congrArg (List.any (List.range (3^n)))
  funext c
  apply all_mem_congr
  intro i hi
  apply all_mem_congr
  intro j hj
  simp [List.getElem!_eq_getElem?_getD,List.mem_range.mp hi,List.mem_range.mp hj]

-- A bounded exact prefix test also handles inputs with fewer than six vertices.
-- If a full extension is found, skip the other local checks.
def secondRepair (n m : Nat) : Bool :=
  threeCol (min n 6) m &&
    (extendsSeed n m || (allSubsets m 6 (List.range n) [] && repaired n m))

private theorem prefix_sound {n m} (h : threeCol n m = true) :
    threeCol (min n 6) m = true := by
  rw [← local_prefix]
  exact restrict_colouring h _ (fun v hv => Nat.lt_of_lt_of_le (List.mem_range.mp hv) (Nat.min_le_left _ _))

/-- Every correct answer of the preceding repair is preserved. -/
theorem preserves_first_repair (n m) (h : repaired n m = threeCol n m) :
    secondRepair n m = threeCol n m := by
  cases hc : threeCol n m with
  | true =>
    have hs := subsets_sound hc (List.range n) 6 [] (fun _ hv => List.mem_range.mp hv) (by simp)
    simp [secondRepair,hs,h,hc,prefix_sound hc]
  | false =>
    have he : extendsSeed n m = false := by
      cases eq : extendsSeed n m with
      | false => rfl
      | true => have contra := extension_sound eq; simp [hc] at contra
    simp [secondRepair,he,h,hc]

/-- Applies to both torus pair members and every relabeling on which the
    original ordered count is correct. -/
theorem preserves_ordered_count (n m) (h : accepts n m = threeCol n m) :
    secondRepair n m = threeCol n m :=
  preserves_first_repair n m (preserves_every_correct_answer n m h)

theorem through_six (n m) (h : n ≤ 6) : secondRepair n m = threeCol n m := by
  have hk : min n 6 = n := Nat.min_eq_left h
  cases ht : threeCol n m with
  | false => simp [secondRepair,hk,ht]
  | true =>
    obtain ⟨c,hc,hp⟩ := List.any_eq_true.mp ht
    change proper n m c = true at hp
    have hdrop : (List.range n).drop 6 = [] := List.drop_of_length_le (by simpa using h)
    have he : extendsSeed n m = true := by
      unfold extendsSeed
      rw [hk]
      apply List.any_eq_true.mpr
      exact ⟨c,hc,by simp [completeSeed,hdrop,Nat.mod_eq_of_lt (List.mem_range.mp hc),hp]⟩
    simp [secondRepair,hk,ht,he]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem old_failures_fixed :
    secondRepair 6 32357 = false ∧ secondRepair 6 5996 = true := by
  rw [through_six 6 _ (by decide), through_six 6 _ (by decide)]
  decide

-- Two diamonds share vertex 0. Their opposite tips 3 and 6 are joined.
-- The two inner edges are 1--2 and 4--5.
def spindle := 1852535

def spindleEdges : List (Nat × Nat) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(0,5),(4,5),(4,6),(5,6),(3,6)]

theorem spindle_encoding :
    ((List.range 7).all fun u => (List.range 7).all fun v =>
      adj spindle u v == spindleEdges.contains (min u v, max u v)) = true := by decide

-- A diamond's two nonadjacent tips must use the third colour.
theorem diamond_forces_equal (a b x y : Nat) (ha : a < 3) (hb : b < 3)
    (hx : x < 3) (hy : y < 3) (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) : x = y := by omega

theorem first_failure :
    allSubsets spindle 6 (List.range 7) [] = true ∧
    markedCount 7 spindle = 0 ∧
    repaired 7 spindle = true ∧
    secondRepair 7 spindle = true ∧ threeCol 7 spindle = false := by
  have hall : allSubsets spindle 6 (List.range 7) [] = true := by decide +kernel
  have hcnt : markedCount 7 spindle = 0 := by decide
  have hold : repaired 7 spindle = true := by decide
  have hp : threeCol 6 spindle = true := by decide
  have hn : threeCol 7 spindle = false := by decide +kernel
  exact ⟨hall,hcnt,hold,by simp [secondRepair,hall,hold,hp],hn⟩

#print axioms preserves_ordered_count
#print axioms through_six
#print axioms old_failures_fixed
#print axioms spindle_encoding
#print axioms diamond_forces_equal
#print axioms first_failure
end OrderedSixVertexRepair
