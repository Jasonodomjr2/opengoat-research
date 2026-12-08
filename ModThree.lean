import GateElimination

/-! Two readers in a minimum circuit for a mod-three residue.
Uses OpenGoat's full binary basis, default-false wires, and free final polarity. -/
namespace OpenGoat.ModThree
open PEqualNP.MetaComplexity OpenGoat.GateElimination
open scoped BigOperators

def weight {n : ℕ} (x : Fin n → Bool) : ℕ := ∑ t, (x t).toNat
def target {n : ℕ} (r : Fin 3) (x : Fin n → Bool) : Bool := decide (weight x % 3 = r.val)
def Computes (n : ℕ) (r : Fin 3) (C : BinaryCircuit) : Prop :=
  ∃ p : Bool, ∀ x : Fin n → Bool, adjust p (C.eval (List.ofFn x)) = target r x

def reads (i : ℕ) (g : BinaryGate) : Bool := g.left == i || g.right == i

private def assignment {n : ℕ} (i j k : Fin n) (a b c : Bool) (t : Fin n) : Bool :=
  if t = i then a else if t = j then b else if t = k then c else false

private theorem weight_assignment {n : ℕ} (i j k : Fin n) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (a b c : Bool) :
    weight (assignment i j k a b c) = a.toNat + b.toNat + c.toNat := by
  have point (t : Fin n) : (assignment i j k a b c t).toNat =
      (if t = i then a.toNat else 0) + (if t = j then b.toNat else 0) +
        (if t = k then c.toNat else 0) := by
    by_cases hi : t = i <;> by_cases hj : t = j <;> by_cases hk : t = k <;>
      simp_all [assignment]
  simp [weight, point, Finset.sum_add_distrib]

private def test3 (r : Fin 3) (a b c : Bool) : Bool :=
  decide ((a.toNat + b.toNat + c.toNat) % 3 = r.val)

/-- No one-bit summary of two bits suffices to answer this three-bit test. -/
private theorem distinguish : ∀ (r : Fin 3) (u v w z : Bool),
    ∃ a b a' b' c : Bool,
      (if a then (if b then z else w) else (if b then v else u)) =
      (if a' then (if b' then z else w) else (if b' then v else u)) ∧
      test3 r a b c ≠ test3 r a' b' c := by decide

private theorem collision (r : Fin 3) (f : Bool → Bool → Bool) :
    ∃ a b a' b' c : Bool, f a b = f a' b' ∧ test3 r a b c ≠ test3 r a' b' c := by
  obtain ⟨a,b,d,e,c,he,hn⟩ := distinguish r (f false false) (f false true)
    (f true false) (f true true)
  exact ⟨a,b,d,e,c,by cases a <;> cases b <;> cases d <;> cases e <;> simp_all,hn⟩

private theorem third {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, i ≠ k ∧ j ≠ k := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  by_cases ha : i ≠ a ∧ j ≠ a
  · exact ⟨a, ha⟩
  by_cases hb : i ≠ b ∧ j ≠ b
  · exact ⟨b, hb⟩
  exact ⟨c, by simp [a,b,c,Fin.ext_iff] at *; omega⟩

private def step (xs : List Bool) (g : BinaryGate) : List Bool :=
  xs ++ [g.op (xs.getD g.left false) (xs.getD g.right false)]

private theorem rd_append (xs : List Bool) (b : Bool) (i : ℕ) :
    (xs ++ [b]).getD i false = if i = xs.length then b else xs.getD i false := by
  by_cases h : i < xs.length
  · simp [List.getD, List.getElem?_append, h, Nat.ne_of_lt h]
  · by_cases he : i = xs.length
    · subst i; simp [List.getD]
    · have : xs.length < i := by omega
      simp [List.getD, List.getElem?_append, h, he,
        List.getElem?_eq_none (by simp; omega : [b].length ≤ i - xs.length)]

private theorem preserves_input (gs : List BinaryGate) (xs : List Bool) {i : ℕ}
    (hi : i < xs.length) : (gs.foldl step xs).getD i false = xs.getD i false := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (step xs g) (by simp [step]; omega)]
    simp only [step, rd_append, ite_eq_right (Nat.ne_of_lt hi)]

private theorem read_input (x : Fin n → Bool) (t : ℕ) :
    (List.ofFn x).getD t false = if h : t < n then x ⟨t,h⟩ else false := by
  by_cases h : t < n <;> simp [List.getD, h]

private theorem output_not_input {n : ℕ} (hn : 3 ≤ n) (r : Fin 3) (C : BinaryCircuit)
    (hc : Computes n r C) : n ≤ C.output := by
  by_contra! hi
  let i : Fin n := ⟨C.output,hi⟩
  obtain ⟨j,hij,_⟩ := third hn i i
  obtain ⟨k,hik,hjk⟩ := third hn i j
  obtain ⟨a,b,d,e,c,he,hn'⟩ := collision r (fun u _ => u)
  obtain ⟨p,hp⟩ := hc
  have eqn (u v : Bool) : adjust p u = test3 r u v c := by
    let x := assignment i j k u v c
    have raw := preserves_input C.gates (List.ofFn x) (i := C.output) (by simpa using hi)
    have val : C.eval (List.ofFn x) = u := by
      change (C.gates.foldl step _).getD _ _ = _
      rw [raw,read_input]; simp [hi,x,assignment,i]
    have spec := hp x
    rw [val] at spec
    simpa [target,x,weight_assignment i j k hij hik hjk,test3] using spec
  exact hn' ((eqn a b).symm.trans ((congrArg (adjust p) he).trans (eqn d e)))

private theorem equal_except {i j : ℕ} (gs : List BinaryGate)
    (noRead : ∀ g ∈ gs, reads i g = false ∧ reads j g = false)
    (xs ys : List Bool) (len : xs.length = ys.length)
    (agree : ∀ t, t ≠ i → t ≠ j → xs.getD t false = ys.getD t false) :
    ∀ t, t ≠ i → t ≠ j →
      (gs.foldl step xs).getD t false = (gs.foldl step ys).getD t false := by
  induction gs generalizing xs ys with
  | nil => exact agree
  | cons g gs ih =>
    obtain ⟨hi,hj⟩ := noRead g (by simp)
    simp [reads] at hi hj
    have gl := agree g.left hi.1 hj.1
    have gr := agree g.right hi.2 hj.2
    apply ih (fun h hh => noRead h (List.mem_cons_of_mem _ hh)) (step xs g) (step ys g)
    · simp [step,len]
    · intro t ti tj
      simp only [step, rd_append,len,gl,gr,agree t ti tj]

private theorem no_single_pair {n : ℕ} (hn : 3 ≤ n) (r : Fin 3)
    (g : BinaryGate) (gs : List BinaryGate) (out : ℕ)
    (hc : Computes n r ⟨g :: gs,out⟩)
    (hl : g.left < n) (hr : g.right < n) (hlr : g.left ≠ g.right)
    (tail : ∀ h ∈ gs, reads g.left h = false ∧ reads g.right h = false) : False := by
  let i : Fin n := ⟨g.left,hl⟩
  let j : Fin n := ⟨g.right,hr⟩
  have hij : i ≠ j := fun e => hlr (congrArg Fin.val e)
  obtain ⟨k,hik,hjk⟩ := third hn i j
  obtain ⟨a,b,d,e,c,op,ne⟩ := collision r g.op
  let x := assignment i j k a b c
  let y := assignment i j k d e c
  have arg (u v : Bool) :
      step (List.ofFn (assignment i j k u v c)) g =
      List.ofFn (assignment i j k u v c) ++ [g.op u v] := by
    simp [step,hl,hr,assignment,i,j,Fin.ext_iff,Ne.symm hlr]
  have agree : ∀ t, t ≠ g.left → t ≠ g.right →
      (step (List.ofFn x) g).getD t false = (step (List.ofFn y) g).getD t false := by
    intro t ti tj
    simp only [x, y, arg, rd_append, List.length_ofFn, op, read_input]
    by_cases h : t < n <;> simp [h,assignment,i,j,Fin.ext_iff,ti,tj]
  have outGe := output_not_input hn r _ hc
  change n ≤ out at outGe
  have eqv := equal_except gs tail _ _ (by simp [step]) agree out (by omega) (by omega)
  change (BinaryCircuit.mk (g::gs) out).eval (List.ofFn x) =
    (BinaryCircuit.mk (g::gs) out).eval (List.ofFn y) at eqv
  obtain ⟨p,spec⟩ := hc
  have e' := (spec x).symm.trans ((congrArg (adjust p) eqv).trans (spec y))
  exact ne (by simpa [x,y,target,test3,weight_assignment i j k hij hik hjk] using e')


private def probe {m : ℕ} (a b : Bool) : Fin (m+2) → Bool :=
  Fin.cons a (Fin.cons b (fun _ => false))

private theorem probe_weight (a b : Bool) (m : ℕ) :
    weight (probe (m := m) a b) = a.toNat + b.toNat := by
  simp [weight,probe,Fin.sum_univ_succ]

private theorem nonempty {n : ℕ} (hn : 2 ≤ n) (r : Fin 3) (C : BinaryCircuit)
    (hc : Computes n r C) : C.gates ≠ [] := by
  rintro empty
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m] at *
  obtain ⟨p,spec⟩ := hc
  let pick (v : ℕ) (a b : Bool) : Bool := if v = 0 then a else if v = 1 then b else false
  have check (r : Fin 3) (p : Bool) (v : Fin 3) :
      ∃ a b : Bool, adjust p (pick v a b) ≠ decide ((a.toNat+b.toNat)%3 = r.val) := by
    revert r p v; decide
  let v : Fin 3 := if C.output = 0 then 0 else if C.output = 1 then 1 else 2
  obtain ⟨a,b,contra⟩ := check r p v
  have ev : C.eval (List.ofFn (probe (m := m) a b)) = pick v a b := by
    simp only [BinaryCircuit.eval,BinaryCircuit.wires,empty,List.foldl_nil]
    have seq : List.ofFn (probe (m := m) a b) = a :: b :: List.replicate m false := by
      simp [probe,List.ofFn_succ]
    rw [seq]
    cases h : C.output with
    | zero => simp [v,pick,h,List.getD]
    | succ q =>
      cases q with
      | zero => simp [v,pick,h,List.getD]
      | succ q => by_cases hq : q < m <;> simp [v,pick,h,List.getD,hq]
  exact contra (by simpa only [ev,target,probe_weight] using spec (probe (m := m) a b))

private theorem compose_adjust (u v b : Bool) : adjust (u ^^ v) b = adjust u (adjust v b) := by
  cases u <;> cases v <;> cases b <;> rfl

private theorem genuine_first {n : ℕ} (r : Fin 3) (g : BinaryGate) (gs : List BinaryGate)
    (out : ℕ) (hc : Computes n r ⟨g::gs,out⟩)
    (minimal : ∀ D, Computes n r D → gs.length + 1 ≤ D.size) :
    g.left < n ∧ g.right < n ∧ g.left ≠ g.right := by
  by_contra bad
  let f : Bool → Bool → Bool := fun a b =>
    if g.left = g.right then g.op a a
    else if n ≤ g.left then g.op false b else g.op a false
  let newG : BinaryGate := ⟨f,g.left,g.right⟩
  let T : BinaryCircuit := ⟨newG::gs,out⟩
  have unary : Unary newG := by
    by_cases same : g.left = g.right
    · exact Or.inl (by simp [newG,f,same])
    by_cases left : n ≤ g.left
    · exact Or.inr (by simp [newG,f,same,left])
    · exact Or.inl (by simp [newG,f,same,left])
  have sameStep (x : Fin n → Bool) : step (List.ofFn x) newG = step (List.ofFn x) g := by
    by_cases he : g.left = g.right
    · simp [step,newG,f,he]
    by_cases hl : g.left < n
    · have hr : ¬ g.right < n := fun h => bad ⟨hl,h,he⟩
      simp only [step,newG,f,ite_eq_right he,ite_eq_right (Nat.not_le.mpr hl),read_input,dite_eq_right hr]
    · simp only [step,newG,f,ite_eq_right he,ite_eq_left (Nat.le_of_not_gt hl),read_input,dite_eq_right hl]
  have eqv (x : Fin n → Bool) : T.eval (List.ofFn x) = (BinaryCircuit.mk (g::gs) out).eval (List.ofFn x) := by
    change (gs.foldl step (step _ newG)).getD _ _ = (gs.foldl step (step _ g)).getD _ _
    rw [sameStep]
  obtain ⟨D,q,small,corr⟩ := dropOne n T ⟨newG,by simp [T],unary⟩
  obtain ⟨p,spec⟩ := hc
  have hmin := minimal D ⟨p ^^ q,fun x => by rw [compose_adjust,corr,eqv,spec]⟩
  change D.size ≤ (gs.length+1) - 1 at small
  omega

/-- Every least-size circuit (across both output polarities) has an input
read by at least two different gate positions. -/
theorem two_read_min {n : ℕ} (hn : 3 ≤ n) (r : Fin 3) (C : BinaryCircuit)
    (hc : Computes n r C) (minimal : ∀ D, Computes n r D → C.size ≤ D.size) :
    ∃ i : Fin n, 2 ≤ C.gates.countP (reads i.val) := by
  have hne := nonempty (by omega : 2 ≤ n) r C hc
  obtain ⟨gs,out⟩ := C
  cases gs with
  | nil => exact False.elim (hne rfl)
  | cons g gs =>
    obtain ⟨hl,hr,hlr⟩ := genuine_first r g gs out hc minimal
    by_contra! h
    have nodup (i : Fin n) (hi : reads i.val g = true) :
        ∀ q ∈ gs, reads i.val q = false := by
      have hi' := h i
      change (g :: gs).countP (reads i.val) < 2 at hi'
      rw [List.countP_cons_of_pos hi] at hi'
      have zero : gs.countP (reads i.val) = 0 := by omega
      simpa using (List.countP_eq_zero.mp zero)
    apply no_single_pair hn r g gs out hc hl hr hlr
    exact fun q hq => ⟨nodup ⟨_,hl⟩ (by simp [reads]) q hq, nodup ⟨_,hr⟩ (by simp [reads]) q hq⟩

/- A permutation of just the input wires leaves every allocated gate and every
out-of-range forward reference in the same position. -/
private def wire {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℕ) : ℕ :=
  if h : t < n then (σ ⟨t,h⟩).val else t

private def renameGate {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : BinaryGate) : BinaryGate :=
  ⟨g.op, wire σ g.left, wire σ g.right⟩

private def rename {n : ℕ} (σ : Equiv.Perm (Fin n)) (C : BinaryCircuit) : BinaryCircuit :=
  ⟨C.gates.map (renameGate σ),wire σ C.output⟩

private theorem wire_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (t k : ℕ) (hk : n ≤ k) :
    wire σ t = k ↔ t = k := by
  by_cases ht : t < n
  · have bound := (σ ⟨t, ht⟩).isLt
    simp [wire,ht]; omega
  · simp [wire,ht]

private theorem runRename {n : ℕ} (σ : Equiv.Perm (Fin n)) (gs : List BinaryGate)
    (xs ys : List Bool) (len : xs.length = ys.length) (hn : n ≤ xs.length)
    (agree : ∀ t, xs.getD (wire σ t) false = ys.getD t false) :
    ∀ t, ((gs.map (renameGate σ)).foldl step xs).getD (wire σ t) false =
        (gs.foldl step ys).getD t false := by
  induction gs generalizing xs ys with
  | nil => exact agree
  | cons g gs ih =>
    apply ih (step xs (renameGate σ g)) (step ys g)
    · simp [step,len]
    · simp [step]; omega
    · intro t
      simp only [step,rd_append,renameGate,agree,← len,wire_eq σ t xs.length hn]

private theorem rename_eval {n : ℕ} (σ : Equiv.Perm (Fin n)) (C : BinaryCircuit)
    (x : Fin n → Bool) : (rename σ C).eval (List.ofFn x) = C.eval (List.ofFn (x ∘ σ)) := by
  apply runRename σ C.gates _ _ (by simp) (by simp)
  intro t
  by_cases h : t < n
  · simp only [wire,dite_eq_left h,read_input,dite_eq_left (σ ⟨t,h⟩).isLt, Function.comp_apply]
  · simp only [wire,dite_eq_right h,read_input]

private theorem weight_rename {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    weight (x ∘ σ) = weight x :=
  Equiv.sum_comp σ (fun t => (x t).toNat)

private theorem counts_rename {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (gs : List BinaryGate) :
    (gs.map (renameGate σ)).countP (reads (σ i).val) = gs.countP (reads i.val) := by
  have eqv (t : ℕ) : wire σ t = (σ i).val ↔ t = i.val := by
    by_cases h : t < n
    · simp only [wire,dite_eq_left h,← Fin.ext_iff, Equiv.apply_eq_iff_eq]; exact Fin.ext_iff
    · have h1 := (σ i).isLt; have h2 := i.isLt
      simp only [wire,dite_eq_right h]; omega
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have matched : reads (σ i).val (renameGate σ g) = reads i.val g := by
      apply Bool.eq_iff_iff.mpr
      simp [reads,renameGate,eqv]
    simp [List.countP_cons,matched,ih]

/-- A minimum-size representative exists below any given implementing circuit. -/
private theorem minimum {n : ℕ} (r : Fin 3) (C : BinaryCircuit) (hc : Computes n r C) :
    ∃ M : BinaryCircuit, Computes n r M ∧ M.size ≤ C.size ∧
      ∀ D, Computes n r D → M.size ≤ D.size := by
  classical
  let P (s : ℕ) := ∃ D : BinaryCircuit, Computes n r D ∧ D.size = s
  have ex : ∃ s, P s := ⟨_,C,hc,rfl⟩
  obtain ⟨M,hm,hs⟩ := Nat.find_spec ex
  have min (D : BinaryCircuit) (hd : Computes n r D) : M.size ≤ D.size := by
    rw [hs]
    exact Nat.find_min' ex ⟨D,hd,rfl⟩
  exact ⟨M,hm,min C hc,min⟩

/-- Fix one bit to false and save at least two gates. The residue is unchanged. -/
theorem shrink {n : ℕ} (hn : 2 ≤ n) (r : Fin 3) (C : BinaryCircuit)
    (hc : Computes (n+1) r C) :
    ∃ D : BinaryCircuit, Computes n r D ∧ D.size + 2 ≤ C.size := by
  obtain ⟨M,hm,leM,min⟩ := minimum r C hc
  obtain ⟨i,two⟩ := two_read_min (by omega) r M hm min
  let σ := Equiv.swap i (Fin.last n)
  let T := rename σ M
  have sw : σ i = Fin.last n := Equiv.swap_apply_left _ _
  have count : 2 ≤ T.gates.countP (reads n) := by
    have e := counts_rename σ i M.gates
    rw [sw] at e
    exact e.symm ▸ two
  have markedEnough : 2 ≤ removedCount n T := by
    apply Nat.le_trans count
    apply List.countP_mono_left
    intro g _ hg
    simp [reads] at hg
    exact (marked_iff n g).mpr (Or.inl (hg.elim Or.inl (Or.inr ∘ Or.inl)))
  let D := (restrictLast n false T).1
  refine ⟨D, ?_, ?_⟩
  · obtain ⟨p,spec⟩ := hm
    refine ⟨p ^^ (restrictLast n false T).2, fun x => ?_⟩
    have tail : List.ofFn (Fin.snoc x false) = List.ofFn x ++ [false] := by
      rw [List.ofFn_succ']; simp [List.concat_eq_append]
    have corr := restrictLast_correct T false (List.ofFn x)
    simp only [List.length_ofFn] at corr
    rw [compose_adjust,show D = _ from rfl,corr,← tail,rename_eval,spec]
    simp only [target,weight_rename]
    have wt : weight (Fin.snoc x false) = weight x := by
      simp [weight,Fin.sum_univ_castSucc]
    rw [wt]
  · have exactSize := restrictLast_size n false T
    have hsize : T.size = M.size := by simp [T,rename,BinaryCircuit.size]
    change D.size + removedCount n T = T.size at exactSize
    omega

/-- Counting the two-input base gate gives the slightly stronger floor 2n − 3. -/
theorem modThree_lower_bound {n : ℕ} (r : Fin 3) (C : BinaryCircuit)
    (hc : Computes n r C) : 2*n - 3 ≤ C.size := by
  induction n generalizing C with
  | zero => omega
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨D,hd,small⟩ := shrink hn r C hc
      have bound := ih D hd
      omega
    · by_cases h : n = 0
      · subst n; omega
      · have hpos := nonempty (by omega : 2 ≤ n+1) r C hc
        have pos : 0 < C.size := List.length_pos_iff.mpr hpos
        omega

/-- The house size predicate, for an ordinary circuit computing MOD3 itself. -/
theorem desk_floor {n s : ℕ} (r : Fin 3) (h : HasBinarySize n (target r) s) :
    2*n - 4 ≤ s := by
  obtain ⟨C,budget,correct⟩ := h
  have bound := modThree_lower_bound r C ⟨false,correct⟩
  omega

/-- The input weight also agrees with the count on the actual list of input bits. -/
theorem weight_eq_count {n : ℕ} (x : Fin n → Bool) :
    weight x = (List.ofFn x).count true := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [List.ofFn_succ,List.count_cons]
    unfold weight
    rw [Fin.sum_univ_succ]
    change (x 0).toNat + weight (fun i : Fin n => x i.succ) = _
    rw [ih]
    cases x 0 <;> simp [Nat.add_comm]

/-- Explicit house-size version, counting the original input list and allowing
either requested output polarity. -/
theorem count_mod_three_floor {n s : ℕ} (r : Fin 3) (p : Bool)
    (h : HasBinarySize n (fun x =>
      decide ((List.ofFn x).count true % 3 = r.val) ^^ p) s) :
    2*n - 3 ≤ s := by
  obtain ⟨C,hs,hc⟩ := h
  apply Nat.le_trans (modThree_lower_bound r C _) hs
  refine ⟨p,fun x => ?_⟩
  rw [hc]
  simp only [target,weight_eq_count]
  cases p <;> cases decide ((List.ofFn x).count true % 3 = r.val) <;> rfl

end OpenGoat.ModThree
