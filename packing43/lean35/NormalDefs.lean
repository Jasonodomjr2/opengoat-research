import Base
import Mathlib.Data.Fintype.EquivFin

/- Jasonodomjr2 with ChatGPT. Normalized seven-column arrays.
   A row index only has meaning inside S. The first column is column 0. -/
namespace Packing43.Normal
open Finset

abbrev Word := Fin 7 → Fin 6
abbrev Table := Ix → Word
abbrev Cell := Fin 7 × Fin 6

def graph (w : Word) : Finset Cell := univ.image (fun c => (c, w c))
def tail (w : Word) (c : Fin 6) := w c.succ
def markSet (a : Table) (S : Finset Ix) := S.filter (fun i => a i 0 = 0)
def agreements (u v : Word) := (univ.filter (fun c => u c = v c)).card
def leave (a : Table) (S : Finset Ix) :=
  ∑ i ∈ S, (S.filter (fun k => agreements (a i) (a k) = 0)).card
def permutations (a : Table) (S : Finset Ix) :=
  (S \ markSet a S).filter (fun i => Function.Injective (tail (a i)))

structure Normalized (a : Table) (S : Finset Ix) : Prop where
  sparse : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → agreements (a i) (a k) ≤ 1
  count : (markSet a S).card = 6 ∨ (markSet a S).card = 5
  constant : ∀ i ∈ markSet a S, ∀ c, tail (a i) c = tail (a i) 0
  labels : ∀ z : Fin 6, (z ≠ 0 ∨ (markSet a S).card = 6) →
    ∃ i ∈ markSet a S, tail (a i) 0 = z
  distinct : ∀ i ∈ S \ markSet a S, ∀ c d,
    tail (a i) c = tail (a i) d → c = d ∨ (tail (a i) c = 0 ∧ (markSet a S).card = 5)
  full : (markSet a S).card = 6 → permutations a S = S \ markSet a S

structure Encoding (B : Blocks) (S : Finset Ix) (x y : Pt) (col : Pt → Fin 7)
    (a : Table) (lab : Pt → Cell) : Prop where
  norm : Normalized a S
  inj : Set.InjOn lab ↑(univ.erase x)
  colEq : ∃ e : Equiv.Perm (Fin 7), ∀ z : Pt, z ≠ x → (lab z).1 = e (col z)
  marked : lab y = (0, 0)
  rows : ∀ i ∈ S, (B i).image lab = graph (a i)
  overlap : ∀ i ∈ S, ∀ k ∈ S, agreements (a i) (a k) = (B i ∩ B k).card
  marks : markSet a S = cls B S y
  cost : leave a S = edges2 B S
  complete : permutations a S = completeRows B S (cls B S y)

def CanEncode : Prop :=
  ∀ (B : Blocks) (_linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (S : Finset Ix) (x y : Pt) (col : Pt → Fin 7)
    (_avoid : ∀ i ∈ S, x ∉ B i)
    (_width : ∀ c, (univ.filter fun z => z ≠ x ∧ col z = c).card = 6)
    (_cover : ∀ i ∈ S, ∀ c, ((B i).filter fun z => col z = c).card = 1)
    (_count : (cls B S y).card = 6 ∨ (cls B S y).card = 5),
    ∃ a lab, Encoding B S x y col a lab

end Packing43.Normal
