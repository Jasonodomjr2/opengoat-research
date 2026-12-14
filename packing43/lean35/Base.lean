import Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Packing43
open Finset
abbrev Pt := Fin 43
abbrev Ix := Fin 33
def deficit (B : Blocks) (x : Pt) : ℕ := 6 - (pencil B x).card
def defect (B : Blocks) : ℕ := ∑ y, (deficit B y).choose 2
def h (B : Blocks) (x : Pt) : ℕ := ∑ y ∈ neighborhood B x, deficit B y
def off (B : Blocks) (x : Pt) := univ \ pencil B x
def j (B : Blocks) (x : Pt) (i : Ix) := (neighborhood B x ∩ B i).card - 1
def delta (B : Blocks) (x : Pt) := ∑ i ∈ off B x, (j B x i - 1)
def kept (B : Blocks) (x : Pt) := (off B x).filter (fun i => j B x i = 0)
def edges2 (B : Blocks) (S : Finset Ix) := ∑ i ∈ S, (S.filter fun k => (B i ∩ B k).card = 0).card
def cls (B : Blocks) (S : Finset Ix) (y : Pt) := S.filter (fun i => y ∈ B i)
def completeRows (B : Blocks) (S C : Finset Ix) :=
  (S \ C).filter (fun i => ∀ k ∈ C, (B i ∩ B k).card ≠ 0)
def keyClass (B : Blocks) (S : Finset Ix) (y : Pt) : Prop :=
  6 ≤ (cls B S y).card ∨
  ((cls B S y).card = 5 ∧ 10 ≤ (completeRows B S (cls B S y)).card)
def arrayAt (B : Blocks) (S : Finset Ix) (x : Pt) : Prop :=
  (∀ i ∈ S, x ∉ B i) ∧ ∃ col : Pt → Fin 7,
    (∀ c, (univ.filter fun y => y ≠ x ∧ col y = c).card = 6) ∧
    (∀ i ∈ S, ∀ c, ((B i).filter fun y => col y = c).card = 1)
def lemmaA : Prop :=
  ∀ (B : Blocks) (S : Finset Ix) (x : Pt),
    (∀ i, (B i).card = 7) → (∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1) →
    S.card = 23 → arrayAt B S x → 24 ≤ edges2 B S
def lemmaB : Prop :=
  ∀ (B : Blocks) (S : Finset Ix) (x : Pt),
    (∀ i, (B i).card = 7) → (∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1) →
    (∀ y, (pencil B y).card ≤ 6) → x ∈ reg B → S ⊆ kept B x →
    S.card = 21 → edges2 B S ≤ 24 → ∀ y, ¬ keyClass B S y
def noQuad (B : Blocks) : Prop :=
  ∀ x ∈ reg B, ∀ y ∈ reg B, ∀ z ∈ reg B, ∀ w ∈ reg B,
      missed B x y → missed B x z → missed B x w →
      missed B y z → missed B y w → missed B z w → False
end Packing43
