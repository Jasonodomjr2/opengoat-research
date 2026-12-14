import RunMasks
import RunExtra

/- Jasonodomjr2 with ChatGPT. A class-by-class decision procedure.
   All search failures return true. Exhausting fuel never certifies a proof. -/
namespace Packing43.Run

structure W where
  val : T
  id : Nat
  a : Fin 6
  b : Fin 6
  c : Fin 6
  d : Fin 6
  e : Fin 6
  f : Fin 6

def pack (w : T) : W := ⟨w, key w, w 0, w 1, w 2, w 3, w 4, w 5⟩

@[inline] def hit (x y : W) : Nat :=
  (if x.a = y.a then 1 else 0) +
  (if x.b = y.b then 1 else 0) +
  (if x.c = y.c then 1 else 0) +
  (if x.d = y.d then 1 else 0) +
  (if x.e = y.e then 1 else 0) +
  (if x.f = y.f then 1 else 0)

@[inline] def apart (x y : W) : Bool :=
  x.a != y.a && x.b != y.b && x.c != y.c && x.d != y.d && x.e != y.e && x.f != y.f

structure Item where
  row : W
  full : Nat
  low : Nat
  here : Bool

@[inline] def fits (cur : List W) (lo : Nat) (w : W) : Bool :=
  decide (lo ≤ w.id) && cur.all (apart w)

@[inline] def step (x : W) (cur : List W) (len more b : Nat) (i : Item) : Option Item :=
  let a := hit i.row x
  if a > 1 then none else
  let full := i.full + if a = 0 then 1 else 0
  let here := decide (more > 0) && a == 0 && fits cur (x.id+1) i.row
  let low := if here then full - (len+1) else full
  if low ≤ b then some ⟨i.row, full, low, here⟩ else none

def rebate (t : Nat) : List Item → Nat
  | [] => 0
  | i :: is => (t - i.low) + rebate t is

def available : List Item → Nat
  | [] => 0
  | i :: is => (if i.here then 1 else 0) + available is

@[inline] def enough (cand : List Item) (need more b : Nat) : Bool :=
  decide (need ≤ cand.length) &&
  (more == 0 || decide (more ≤ available cand)) &&
  [1,2,3,4].all fun t => decide (need * t ≤ b + rebate t cand)

structure Env where
  pool : List T
  mask : MaskCache
  ex : Nat

@[inline] def cap (n k size : Nat) : Nat :=
  if n > 0 ∧ k = 5 then min 1 size else size

@[inline] def possible (n k size need : Nat) : Bool :=
  decide (need ≤ size * (6-k)) &&
  (n == 0 || decide (need ≤ size * (5-k) + 1))

def dfs (env : Env) (fuel k left need b lo : Nat) (cur : List W)
    (xs : List Pair) (cand : List Item) (m : Masks) : Bool :=
  match fuel with
  | 0 => false
  | fuel+1 =>
    if left = 0 then
      if k = 5 then
        if env.ex = 0 then false else finish xs env.pool env.ex b
      else
        (List.range (min need (cap env.ex (k+1) cur.length) + 1)).all fun a =>
          if possible env.ex (k+1) a need then
            dfs env fuel (k+1) a need b 0 [] xs cand (adv m)
          else true
    else
      cand.all fun i =>
        let x := i.row
        let cost := i.full - cur.length
        if cost > b then true else
        if fits cur lo x then
          let after := b - cost
          let mm := if env.ex = 0 then m else add m (env.mask.lookup x.val)
          let d := if env.ex = 0 then 0 else env.ex - free mm
          if after < d then true else
          let out := if need = 1 then [] else
            cand.filterMap (step x cur cur.length (left-1) after)
          if enough out (need-1) (left-1) (after-d) then
            dfs env fuel k (left-1) (need-1) after (x.id+1) (x :: cur)
              ((x.val,k) :: xs) out mm
          else true
        else true

def compatible (E : List T) (v : T) : Bool := E.all fun w => decide (agr v w ≤ 1)

def initial (E : List T) : List Item :=
  (perms.filter (compatible E)).map fun v =>
    ⟨pack v, (E.filter fun w => agr v w == 0).length, 0, true⟩

def root (E : List T) (env : Env) (p b : Nat) (cand : List Item) (m : Masks) : Bool :=
  (List.range 4).all fun j =>
    if possible env.ex 1 (j+3) p then
      dfs env 24 1 j (p-3) b 0 (E.map pack) (E.map (fun w => (w,1))) cand m
    else true

def check (E : List T) : Bool :=
  let pool := extras.filter (compatible E)
  let mask := cacheMasks pool
  let m := E.foldl (fun a v => add a (mask.lookup v)) (init pool)
  let cand := initial E
  root E ⟨pool,mask,0⟩ 15 6 cand m &&
  root E ⟨pool,mask,0⟩ 16 8 cand m &&
  [1,2,3,4].all fun n => root E ⟨pool,mask,n⟩ (15-n) 6 cand m

end Packing43.Run
