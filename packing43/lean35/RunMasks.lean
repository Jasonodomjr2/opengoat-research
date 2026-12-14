import RunCore

/- Jasonodomjr2 with ChatGPT. Bit i represents the extra tail at index i
   of the current pool. Keep separate possibilities for labels before,
   at, and after the current class. -/
namespace Packing43.Run

structure Masks where
  earlier : Nat
  current : Nat
  later : Nat
  deriving Repr, Inhabited

@[inline] def init (pool : List T) : Masks :=
  let all := (1 <<< pool.length) - 1
  ⟨all, all, all⟩

@[inline] def adv (m : Masks) : Masks :=
  ⟨m.earlier ||| m.current, m.later, m.later⟩

/- The first word records zero agreements, the second one agreement. -/
def packMasks (v : T) : List T → Nat × Nat
  | [] => (0, 0)
  | w :: ws =>
    let p := packMasks v ws
    let n := agr w v
    (p.1 * 2 + (if n = 0 then 1 else 0), p.2 * 2 + (if n = 1 then 1 else 0))

abbrev MaskTable := Array (Option (Nat × Nat))

def fillMasks (pool : List T) (table : MaskTable) (v : T) : MaskTable :=
  table.setIfInBounds (key v) (some (packMasks v pool))

def readMasks (pool : List T) (table : MaskTable) (v : T) : Nat × Nat :=
  match table[key v]? with
  | some (some p) => p
  | _ => packMasks v pool

structure MaskCache where
  lookup : T → Nat × Nat

/- Build a lookup closure once per seed. For a nonpermutation the same
   bits are computed directly, so the interface is total on all tails. -/
@[noinline] def cacheMasks (pool : List T) : MaskCache :=
  ⟨readMasks pool (perms.foldl (fillMasks pool) (Array.replicate 46656 none))⟩

def storeMasks (pool : List T) : T → Nat × Nat := (cacheMasks pool).lookup

@[inline] def add (m : Masks) (p : Nat × Nat) : Masks :=
  ⟨m.earlier &&& p.2, m.current &&& p.1, m.later &&& p.2⟩

/- Clear one set bit per step. At most four extra rows can be required. -/
def cappedCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => if m = 0 then 0 else cappedCount n (m &&& (m - 1)) + 1

@[inline] def free (m : Masks) : Nat :=
  cappedCount 4 (m.earlier ||| m.current ||| m.later)

end Packing43.Run
