import RunSearch
import SparseControl

/- Jasonodomjr2 with ChatGPT. Positive controls for the sparse search.
   These checks are separate from the 40 negative cases. A search returns
   false when it reaches an affordable completion, or on exhausted fuel.
   The controls below take at most 16 steps from a fuel allowance of 24. -/
namespace Packing43.Run.Control

def seed : List T := [tuple 0 1 2 3 4 5, tuple 1 0 3 2 5 4, tuple 2 3 4 5 0 1]

/- The same seed starts the known 14-permutation example. -/
theorem sameSeed :
    seed = [Normal.tail (Packing43.Control.control 0),
      Normal.tail (Packing43.Control.control 1), Normal.tail (Packing43.Control.control 2)] := by
  decide +kernel

/- A small positive example with four extra rows. Their first labels
   are 1, 2, 3, 4. All four agree at the third coordinate of the tail. -/
def sample : List T := [tuple 3 2 0 4 1 0, tuple 0 3 0 1 2 4,
  tuple 1 4 0 3 0 2, tuple 2 1 0 0 5 3]
def second := tuple 1 2 4 0 3 5
def third := tuple 0 5 4 2 1 3
def fourth := tuple 3 0 5 1 4 2
def choices : List Item := [⟨pack second,0,0,true⟩, ⟨pack third,0,0,true⟩,
    ⟨pack fourth,1,0,true⟩]

def known : List Pair :=
  [(fourth,4),(third,3),(second,2)] ++ seed.map fun w => (w,1)

def probe (pool : List T) (mask : MaskCache) : Bool :=
  let m := seed.foldl (fun a v => add a (mask.lookup v)) (init pool)
  root seed ⟨pool,mask,4⟩ 6 3 choices m

/- Direct evaluation on the four possible tails, without an array cache. -/
set_option maxHeartbeats 3000000 in
theorem fourExtras :
    finish known sample 4 0 = false ∧ finish known sample.tail 4 0 = true ∧
    probe sample ⟨fun w => packMasks w sample⟩ = false := by
  decide +kernel

/- Seventy unusable tails put every relevant bit beyond the first
   machine word. All four are free after the six permutations. One
   further permutation rules out just the fourth. -/
def padded := List.replicate 70 (tuple 0 0 2 3 4 5) ++ sample

def bits (mask : MaskCache) : Bool :=
  let m := seed.foldl (fun a v => add a (mask.lookup v)) (init padded)
  let m := add (adv m) (mask.lookup second)
  let m := add (adv m) (mask.lookup third)
  let m := add (adv m) (mask.lookup fourth)
  m.earlier == (7 <<< 70) && m.current == (8 <<< 70) && m.later == 0 &&
    free m == 4 && free (add (adv m) (mask.lookup (tuple 0 1 3 4 5 2))) == 3

set_option maxHeartbeats 3000000 in
theorem maskControl : bits ⟨fun w => packMasks w padded⟩ = true := by
  decide +kernel

end Packing43.Run.Control
#print axioms Packing43.Run.Control.sameSeed
#print axioms Packing43.Run.Control.fourExtras
#print axioms Packing43.Run.Control.maskControl

namespace Packing43.Run.Control

/- Replay these controls with the compiled caches and the full initial
   list of candidate permutations. The kernel checks above are retained
   independently of these executable tests. -/
def compiledChecks : Bool :=
  let m := cacheMasks padded
  bits m && !(probe padded m) &&
    !(root seed ⟨[],cacheMasks [],0⟩ 14 4 (initial seed) (init []))

#eval do
  unless compiledChecks do
    throw (IO.userError "A compiled positive control failed")
  IO.println "Compiled controls passed"

end Packing43.Run.Control
