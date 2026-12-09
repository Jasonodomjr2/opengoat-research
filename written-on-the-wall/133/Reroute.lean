import Graph

namespace Focus133

/-- Every vertex is distinct and precisely consecutive vertices are adjacent. -/
def Induced {n : Nat} (f : Fin n → V) : Prop :=
  (∀ i j, f i = f j → i = j) ∧
    (∀ i j, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)

def fromArray (a : Array Nat) (n : Nat) (i : Fin n) : V := Fin.ofNat 127 a[i.val]!
def pathA := fromArray seedA 11
def pathB := fromArray seedB 11
def longerA := fromArray witnessA 12
def longerB := fromArray witnessB 12
theorem paths_exist : Induced pathA ∧ Induced pathB ∧ Induced longerA ∧ Induced longerB := by
  unfold Induced
  native_decide

/-- A single symbol stands for every vertex outside the first 19. -/
def project (v : V) : Nat := min v.val 19

/-- Compatibility relaxes every edge or nonedge between two outside symbols.
For one outside symbol, an edge is possible only at the shared vertex 4. -/
def pairOK (a b : Nat) (near : Bool) : Bool :=
  if a == 19 && b == 19 then true
  else if a == 19 || b == 19 then !near || a == 4 || b == 4
  else a != b && ((rows[a]!).testBit b == near)

private theorem projected_pair : ∀ u v : V, u ≠ v →
    pairOK (project u) (project v) (link u v) = true := by native_decide

def allowed (x : Nat) : List Nat → Bool
  | [] => true
  | a::p => pairOK a x true && p.all (fun v => pairOK v x false)

def pref {α : Type} (f : Nat → α) : Nat → List α
  | 0 => []
  | i+1 => f i :: pref f i

private theorem mem_pref {α : Type} {f : Nat → α} {a : α} {n : Nat} (h : a ∈ pref f n) :
    ∃ i < n, f i = a := by
  induction n with
  | zero => simp [pref] at h
  | succ n ih =>
    rcases List.mem_cons.mp h with e | prev
    · exact ⟨n,by omega,e.symm⟩
    · obtain ⟨i,hi,eq⟩ := ih prev
      exact ⟨i,by omega,eq⟩

private def atN (f : Fin 12 → V) (i : Nat) := f (Fin.ofNat 12 i)
private theorem path_pair {f : Fin 12 → V} (hf : Induced f) (i j : Nat) (ij : i < j) (hj : j < 12) :
    pairOK (project (atN f i)) (project (atN f j)) (decide (i+1=j)) = true := by
  let a := Fin.ofNat 12 i
  let b := Fin.ofNat 12 j
  have av : a.val = i := Nat.mod_eq_of_lt (by omega)
  have bv : b.val = j := Nat.mod_eq_of_lt hj
  have ne : f a ≠ f b := by
    intro e
    have h := congrArg Fin.val (hf.1 a b e)
    omega
  have e := hf.2 a b
  change (link (f a) (f b) = true ↔ _) at e
  rw [av,bv] at e
  have eq : link (f a) (f b) = decide (i+1=j) := by
    have back : j+1 ≠ i := by omega
    cases h : link (f a) (f b) <;> by_cases step : i+1=j <;> simp_all
  exact eq ▸ projected_pair (f a) (f b) ne

private theorem path_allowed {f : Fin 12 → V} (hf : Induced f) (k : Nat) (hk : k < 12) :
    allowed (project (atN f k)) (pref (fun i => project (atN f i)) k) = true := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [pref, allowed, Bool.and_eq_true, List.all_eq_true]
    constructor
    · simpa using path_pair hf k (k+1) (by omega) hk
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_pref ha
      have no : i+1 ≠ k+1 := by omega
      simpa only [decide_eq_false no] using path_pair hf i (k+1) (by omega) hk

def score (tag : Array Nat) (xs : List Nat) := xs.countP tag.contains

/-- A bounded search over all compatible symbol sequences. Prefixes are reversed. -/
def check (tag : Array Nat) (cap : Nat) : Nat → List Nat → Bool
  | 0,p => decide (score tag p ≤ cap)
  | n+1,p => (List.range 20).all (fun x => !allowed x p || check tag cap n (x::p))

private theorem check_sound (tag : Array Nat) (cap : Nat) {f : Fin 12 → V} (hf : Induced f)
    (n k : Nat) (total : k+n=12)
    (ok : check tag cap n (pref (fun i => project (atN f i)) k) = true) :
    score tag (pref (fun i => project (atN f i)) 12) ≤ cap := by
  induction n generalizing k with
  | zero =>
    have : k = 12 := by omega
    simpa [check,this] using ok
  | succ n ih =>
    let x := project (atN f k)
    have mem : x ∈ List.range 20 := List.mem_range.mpr (by dsimp [x,project]; omega)
    have step := List.all_eq_true.mp ok x mem
    have adm := path_allowed hf k (by omega)
    change (!allowed (project (atN f k)) _ || _) = true at step
    rw [adm] at step
    exact ih (k+1) (by omega) (by simpa [pref,x] using step)

/-- Count original vertex labels among the twelve vertices of f. -/
def retained (tag : Array Nat) (f : Fin 12 → V) :=
  score tag (pref (fun i => (atN f i).val) 12)

private theorem project_score (tag : Array Nat) (same : ∀ v : V, tag.contains v.val = tag.contains (project v))
    (f : Fin 12 → V) (n : Nat) :
    score tag (pref (fun i => (atN f i).val) n) =
    score tag (pref (fun i => project (atN f i)) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [pref,score,List.countP_cons,same] using congrArg
      (fun a => a + (if tag.contains (project (atN f n)) then 1 else 0)) ih

private theorem finite_checks :
    check seedA 8 12 [] = true ∧ check seedB 7 12 [] = true ∧
    (∀ v : V, seedA.contains v.val = seedA.contains (project v)) ∧
    (∀ v : V, seedB.contains v.val = seedB.contains (project v)) := by native_decide

theorem best_possible (f : Fin 12 → V) (hf : Induced f) :
    retained seedA f ≤ 8 ∧ retained seedB f ≤ 7 := by
  unfold retained
  rw [project_score seedA finite_checks.2.2.1,project_score seedB finite_checks.2.2.2]
  exact ⟨check_sound seedA 8 hf 12 0 rfl finite_checks.1,
    check_sound seedB 7 hf 12 0 rfl finite_checks.2.1⟩

theorem bounds_attained : retained seedA longerA = 8 ∧ retained seedB longerB = 7 := by native_decide

theorem seeds_in_core : (∀ i, pathA i ∈ core) ∧ (∀ i, pathB i ∈ core) ∧
    (∃ i, pathA i = 4) ∧ (∀ i, longerA i ∈ core) ∧ (∀ i, longerB i ∈ core) := by native_decide

/-- The arrays count precisely the vertices in the two displayed starting paths. -/
theorem labels_exact : (∀ v : V, seedA.contains v.val = true ↔ ∃ i, pathA i = v) ∧
    (∀ v : V, seedB.contains v.val = true ↔ ∃ i, pathB i = v) := by native_decide

def affinePath := fromArray #[67,4,74,26,68,19,75,27,69,20,76,28,70,21,77,29,71,22,78,30,72,23,79,31,73,24,80] 27
theorem long_affine_path : Induced affinePath := by unfold Induced; native_decide

def five := fromArray #[0,1,2,3,18] 5
theorem five_cycle : (∀ i j, five i = five j → i = j) ∧
    (∀ i j : Fin 5, G.Adj (five i) (five j) ↔ (i+1=j ∨ j+1=i)) := by native_decide

/-- No starting path inside the Robertson piece can retain ten vertices in a path of order twelve. -/
def blockLabels := (List.range 19).toArray
theorem block_bound (f : Fin 12 → V) (hf : Induced f) : retained blockLabels f ≤ 9 := by
  have same : ∀ v : V, blockLabels.contains v.val = blockLabels.contains (project v) := by native_decide
  have checked : check blockLabels 9 12 [] = true := by native_decide
  unfold retained
  rw [project_score blockLabels same]
  exact check_sound _ _ hf 12 0 rfl checked

theorem block_attained : retained blockLabels longerA = 9 := by native_decide

end Focus133
