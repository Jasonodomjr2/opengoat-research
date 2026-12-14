import MixedChart
import SymmetryProof

/- Jasonodomjr2 with ChatGPT. The two grid axes are permuted
   independently. A row of type 2 records the transposed graph. -/
namespace Packing43.Mixed
open Finset Seeds

def renameT (f p : Perm) (r : TRow) : TRow :=
  if r.1 = 2 then (r.1,rename p f r.2) else (r.1,rename f p r.2)

theorem renameT_type (f p : Perm) (r : TRow) :
    (renameT f p r).1 = r.1 := by
  unfold renameT
  split <;> rfl

theorem renameT_inj (f p : Perm) : Function.Injective (renameT f p) := by
  rintro ⟨t,x⟩ ⟨u,y⟩ e
  have eq : t = u := by simpa only [renameT_type] using congrArg Prod.fst e
  subst u
  simp only [renameT] at e
  by_cases h : t = 2
  · rw [ite_eq_left h,ite_eq_left h] at e
    exact congrArg (fun w => (t,w)) (renameInjective p f (congrArg Prod.snd e))
  · rw [ite_eq_right h,ite_eq_right h] at e
    exact congrArg (fun w => (t,w)) (renameInjective f p (congrArg Prod.snd e))

namespace Orbit

def Nonrare (r : TRow) := r.1 = 0 → r.2 0 ≠ 0

structure Good (D : Finset TRow) : Prop where
  rows : ∀ w ∈ D, Mixed.allowed w
  nr : ∀ w ∈ D, Nonrare w
  dis : ∀ w ∈ D, ∀ v ∈ D, w ≠ v → Disjoint (chart w) (chart v)

def count (D : Finset TRow) (k : Fin 3) := (D.filter fun w => w.1 = k).card

def Reaches (D : Finset TRow) (stage : Array (List TRow)) : Prop :=
  ∃ E ∈ stage, ∃ f p : Perm, f 0 = 0 ∧ p 0 = 0 ∧
    E.length = D.card ∧ E.toFinset = D.image (renameT f p)

def Covers (a b c : ℕ) (stage : Array (List TRow)) : Prop :=
  ∀ D, Good D → count D 0 = a → count D 1 = b → count D 2 = c → Reaches D stage

end Orbit
end Packing43.Mixed

