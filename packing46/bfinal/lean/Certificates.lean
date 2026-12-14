import Cover

/- Generated from the ordered six-array file by generate.py.
   Lines 0 to 6 are pivot lines, 7 to 9 double-tag lines,
   and 10 to 30 plain lines. Point numbers begin at zero. -/
namespace Packing46.CaseB
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def center (q : Fin 6) : P := match q.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | _ => 0

def through (q : Fin 6) : Family 6 := fun j => match q.val, j.val with
  | 0, 0 => {0, 1, 2, 3, 4, 5, 45}  -- line 0
  | 0, 1 => {0, 6, 12, 18, 24, 43, 44}  -- line 7
  | 0, 2 => {0, 11, 16, 19, 27, 33, 41}  -- line 10
  | 0, 3 => {0, 8, 13, 23, 28, 34, 39}  -- line 11
  | 0, 4 => {0, 7, 15, 21, 29, 31, 36}  -- line 12
  | 0, 5 => {0, 9, 14, 22, 25, 30, 37}  -- line 13
  | 1, 0 => {0, 1, 2, 3, 4, 5, 45}  -- line 0
  | 1, 1 => {0, 6, 12, 18, 24, 43, 44}  -- line 7
  | 1, 2 => {0, 10, 15, 19, 27, 35, 40}  -- line 10
  | 1, 3 => {0, 9, 13, 21, 29, 31, 36}  -- line 11
  | 1, 4 => {0, 8, 17, 22, 25, 30, 41}  -- line 12
  | 1, 5 => {0, 7, 14, 23, 28, 33, 38}  -- line 13
  | 2, 0 => {0, 1, 2, 3, 4, 5, 45}  -- line 0
  | 2, 1 => {0, 6, 12, 18, 24, 43, 44}  -- line 7
  | 2, 2 => {0, 11, 16, 19, 27, 33, 40}  -- line 10
  | 2, 3 => {0, 9, 14, 21, 25, 30, 41}  -- line 11
  | 2, 4 => {0, 8, 13, 22, 28, 34, 38}  -- line 12
  | 2, 5 => {0, 7, 15, 23, 29, 31, 36}  -- line 13
  | 3, 0 => {0, 1, 2, 3, 4, 5, 45}  -- line 0
  | 3, 1 => {0, 6, 12, 18, 24, 43, 44}  -- line 7
  | 3, 2 => {0, 10, 15, 19, 29, 34, 37}  -- line 10
  | 3, 3 => {0, 8, 13, 23, 26, 33, 40}  -- line 11
  | 3, 4 => {0, 7, 17, 22, 25, 32, 36}  -- line 12
  | 3, 5 => {0, 9, 14, 21, 27, 30, 41}  -- line 13
  | 4, 0 => {0, 1, 2, 3, 4, 5, 45}  -- line 0
  | 4, 1 => {0, 6, 12, 18, 24, 43, 44}  -- line 7
  | 4, 2 => {0, 11, 16, 19, 29, 35, 37}  -- line 10
  | 4, 3 => {0, 9, 13, 23, 25, 32, 36}  -- line 11
  | 4, 4 => {0, 8, 15, 21, 27, 30, 40}  -- line 12
  | 4, 5 => {0, 7, 14, 22, 26, 33, 41}  -- line 13
  | 5, 0 => {0, 1, 2, 3, 4, 5, 45}  -- line 0
  | 5, 1 => {0, 6, 12, 18, 24, 43, 44}  -- line 7
  | 5, 2 => {0, 10, 15, 19, 29, 34, 38}  -- line 10
  | 5, 3 => {0, 9, 14, 21, 27, 30, 40}  -- line 11
  | 5, 4 => {0, 8, 13, 22, 26, 33, 41}  -- line 12
  | 5, 5 => {0, 7, 17, 23, 25, 32, 36}  -- line 13
  | _, _ => ∅

def extra (q : Fin 6) : Family 5 := fun j => match q.val, j.val with
  | 0, 0 => {4, 10, 12, 19, 26, 34, 36}  -- line 22
  | 0, 1 => {5, 7, 17, 20, 24, 34, 41}  -- line 16
  | 0, 2 => {30, 31, 32, 33, 34, 35, 45}  -- line 5
  | 0, 3 => {36, 37, 38, 39, 40, 41, 45}  -- line 6
  | 0, 4 => {1, 7, 13, 19, 30, 42, 44}  -- line 8
  | 1, 0 => {4, 11, 13, 20, 24, 33, 40}  -- line 19
  | 1, 1 => {3, 6, 16, 19, 26, 33, 36}  -- line 14
  | 1, 2 => {30, 31, 32, 33, 34, 35, 45}  -- line 5
  | 1, 3 => {36, 37, 38, 39, 40, 41, 45}  -- line 6
  | 1, 4 => {1, 7, 13, 19, 30, 42, 44}  -- line 8
  | 2, 0 => {5, 10, 12, 19, 26, 34, 36}  -- line 18
  | 2, 1 => {3, 7, 17, 20, 24, 34, 40}  -- line 24
  | 2, 2 => {30, 31, 32, 33, 34, 35, 45}  -- line 5
  | 2, 3 => {36, 37, 38, 39, 40, 41, 45}  -- line 6
  | 2, 4 => {1, 7, 13, 19, 30, 42, 44}  -- line 8
  | 3, 0 => {3, 11, 14, 19, 24, 31, 40}  -- line 14
  | 3, 1 => {1, 8, 16, 21, 24, 32, 38}  -- line 17
  | 3, 2 => {2, 8, 14, 20, 36, 42, 43}  -- line 9
  | 3, 3 => {3, 8, 17, 18, 28, 30, 39}  -- line 28
  | 3, 4 => {30, 31, 32, 33, 34, 35, 45}  -- line 5
  | 4, 0 => {1, 10, 14, 21, 24, 32, 38}  -- line 21
  | 4, 1 => {4, 6, 17, 20, 26, 30, 37}  -- line 16
  | 4, 2 => {5, 9, 14, 18, 28, 30, 39}  -- line 27
  | 4, 3 => {30, 31, 32, 33, 34, 35, 45}  -- line 5
  | 4, 4 => {1, 7, 13, 19, 30, 42, 44}  -- line 8
  | 5, 0 => {3, 11, 12, 20, 26, 30, 38}  -- line 19
  | 5, 1 => {3, 6, 16, 19, 28, 33, 36}  -- line 14
  | 5, 2 => {30, 31, 32, 33, 34, 35, 45}  -- line 5
  | 5, 3 => {36, 37, 38, 39, 40, 41, 45}  -- line 6
  | 5, 4 => {1, 7, 13, 19, 30, 42, 44}  -- line 8
  | _, _ => ∅

theorem centers : ∀ q : Fin 6, ∀ i, center q ∈ through q i := by decide +kernel
theorem avoids : ∀ q : Fin 6, ∀ j, center q ∉ extra q j := by decide +kernel
theorem covers : ∀ q : Fin 6, ∀ x : P,
    (∃ i, x ∈ through q i) ∨ ∃ j, x ∈ extra q j := by decide +kernel

/-- None of these six prescribed eleven-line subfamilies can occur
inside a linear system of forty-six seven-point lines on forty-six points. -/
theorem no_completion {F : Family 46} (sz : Regular F) (lin : Linear F)
    (q : Fin 6)
    (u : ∀ i, ∃ k, F k = through q i)
    (v : ∀ j, ∃ k, F k = extra q j) : False :=
  forbidden_cover sz lin (centers q) (avoids q) (covers q) u v

end Packing46.CaseB

#print axioms Packing46.CaseB.no_completion
