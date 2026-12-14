import Conflict
import Terminal13

/- Jasonodomjr2 with ChatGPT. Coloring and splitting the 14 remaining
permutations. When exactly one permutation remains, the verifier checks
all possible terminal rows against the leave bound. -/
namespace Packing43.Seeds
open Finset

namespace Net13

def Goal (A : List Tail) (k u : ℕ) : Prop :=
  ∀ {D T S : Finset Tail}, SeedSix24Big D T → S ⊆ T →
    D ∪ T = S ∪ A.toFinset → S.card = k+1 →
    (∀ w ∈ S, u.testBit (encode w) = true) → False

def eraseBit (u : ℕ) (v : Tail) := u &&& (allWords ^^^ (1 <<< encode v))

theorem splitGoal {A : List Tail} {k u : ℕ} (v : Tail)
    (yes : Goal (v :: A) k (u &&& compat v)) (no : Goal A (k+1) (eraseBit u v)) :
    Goal A (k+1) u := by
  intro D T S h sub eq n all
  by_cases hv : v ∈ S
  · refine yes h (Subset.trans (erase_subset _ _) sub) ?_
      (by rw [card_erase_of_mem hv, n]; omega) ?_
    · rw [eq, List.toFinset_cons]
      ext w
      simp only [mem_union, mem_insert, mem_erase]
      by_cases e : w = v
      · subst w; simp [hv]
      · simp [e]
    · intro w hw
      obtain ⟨ne, hw⟩ := mem_erase.mp hw
      rw [Nat.testBit_and, all w hw, Bool.true_and]
      exact (compat_ok v w).mpr (h.sparse _ (mem_union_right _ (sub hv))
        _ (mem_union_right _ (sub hw)) ne.symm)
  · refine no h sub eq n ?_
    intro w hw
    have ne : encode v ≠ encode w := fun e => hv (encode_inj e ▸ hw)
    rw [eraseBit, Nat.testBit_and, all w hw, Nat.testBit_xor, allWords_ok,
      Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false ne]
    rfl

inductive Tree where
  | leaf (c : Cover)
  | fork (v : Tail) (yes no : Tree)
  | finish (last : List Tail)

def mask : List Tail → ℕ
  | [] => 0
  | v :: vs => (1 <<< encode v) ||| mask vs

theorem maskOK (w : Tail) (vs : List Tail) (ok : (mask vs).testBit (encode w) = true) :
    w ∈ vs := by
  induction vs with
  | nil => simp [mask] at ok
  | cons v vs ih =>
    rw [mask, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq] at ok
    exact List.mem_cons.mpr (ok.imp (fun h => (encode_inj h).symm) ih)

def check (A : List Tail) (k u : ℕ) : Tree → Bool
  | .leaf c => decide (c.limit ≤ k) && ((u &&& c.bits) == u)
  | .fork v l r => decide (0 < k) && check (v :: A) (k-1) (u &&& compat v) l &&
      check A k (eraseBit u v) r
  | .finish vs =>
      (k == 0) && ((u &&& mask vs) == u) && vs.all (fun v => terminalOK13 (v :: A))


def Terminal : Prop :=
  ∀ (U : List Tail) (_ : terminalOK13 U = true) {D T : Finset Tail},
    SeedSix24Big D T → D ∪ T = U.toFinset → False

private theorem liftBit {u v : ℕ} (h : u &&& v = u) (i : ℕ)
    (b : u.testBit i = true) : v.testBit i = true := by
  have d := b
  rw [← h, Nat.testBit_and, b, Bool.true_and] at d
  exact d

theorem sound (close : Terminal) (A : List Tail) (k u : ℕ) (b : Tree)
    (ok : check A k u b = true) : Goal A k u := by
  induction b generalizing A k u with
  | leaf c =>
    intro D T S h sub _ n all
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    have s : Cover.Sparse S :=
      fun w hw v hv => h.sparse w (mem_union_right _ (sub hw)) v (mem_union_right _ (sub hv))
    have := Cover.sound c S s (fun w hw => liftBit ok.2 _ (all w hw))
    omega
  | fork v l r il ir =>
    cases k with
    | zero => simp [check] at ok
    | succ k =>
      simp only [check, Bool.and_eq_true, Nat.add_sub_cancel] at ok
      exact splitGoal v (il _ _ _ ok.1.2) (ir _ _ _ ok.2)
  | finish vs =>
    intro D T S h sub eq n all
    simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
    rw [ok.1.1, zero_add] at n
    obtain ⟨w, rfl⟩ := card_eq_one.mp n
    have hw := maskOK w vs (liftBit ok.1.2 _ (all w (mem_singleton_self _)))
    exact close _ (ok.2 w hw) h (by rw [eq, List.toFinset_cons]; simp)

theorem done (D : List Tail) (g : Goal D 13 (candidates D))
    {T : Finset Tail} (h : SeedSix24Big D.toFinset T) : False := by
  refine g h (Subset.refl _) (union_comm _ _) h.restSize ?_
  intro w hw
  rw [candidates,Nat.testBit_and,Bool.and_eq_true,common_ok]
  refine ⟨allowed_ok w (h.good w (mem_union_right _ hw)), ?_⟩
  intro v hv
  have m := List.mem_toFinset.mpr hv
  exact (compat_ok v w).mpr (h.sparse _ (mem_union_left _ m) _ (mem_union_right _ hw)
    (fun e => disjoint_left.mp h.separate (e ▸ m) hw))

end Net13
end Packing43.Seeds

