import FourCommon

/- Jasonodomjr2 with ChatGPT. A pair of regular centers missing each
   other and four further points in common. The two pencils form a
   six-by-six grid with one absent intersection. Points u and v occupy
   the two sides of this gap. -/
namespace Packing43.Mixed
open Finset

def core (B : Blocks) (x y : Pt) := neighborhood B x ∩ neighborhood B y
def outer (B : Blocks) (x y : Pt) := off B x \ pencil B y
def rows (B : Blocks) (x y u v : Pt) :=
  (outer B x y).filter fun i =>
    (core B x y ∩ B i).card = 0 ∨ ((core B x y ∩ B i).card = 1 ∧ ¬(u ∈ B i ∧ v ∈ B i))
def cells (B : Blocks) (x y u : Pt) (i : Ix) :=
  if (core B x y ∩ B i).card = 0 then (B i).erase u else B i \ core B x y

structure Special (B : Blocks) (x y u v : Pt) : Prop where
  ne : u ≠ v
  ux : u ≠ x
  uy : u ≠ y
  vx : v ≠ x
  vy : v ≠ y
  un : u ∉ core B x y
  vn : v ∉ core B x y
  left : neighborhood B x = insert u (insert y (core B x y))
  right : neighborhood B y = insert v (insert x (core B x y))

structure Grid (B : Blocks) (x y u v : Pt) where
  pos : Pt → Fin 6 × Fin 6
  spec : Special B x y u v
  rare : ∀ i ∈ rows B x y u v, (core B x y ∩ B i).card = 0 → u ∈ B i ∧ v ∈ B i
  hole : ∀ i ∈ rows B x y u v, ∀ z ∈ cells B x y u i,
    pos z = (0,0) ↔ z = u ∨ z = v
  inj : ∀ i ∈ rows B x y u v, ∀ z ∈ cells B x y u i,
    ∀ j ∈ rows B x y u v, ∀ w ∈ cells B x y u j,
    pos z = pos w → pos z ≠ (0,0) → z = w
  first : ∀ i ∈ rows B x y u v, ∀ z ∈ cells B x y u i,
    z ≠ u → z ≠ v → ∀ w ∈ cells B x y u i, w ≠ u → w ≠ v → (pos z).1 = (pos w).1 → z = w
  second : ∀ i ∈ rows B x y u v, ∀ z ∈ cells B x y u i,
    z ≠ u → z ≠ v → ∀ w ∈ cells B x y u i, w ≠ u → w ≠ v → (pos z).2 = (pos w).2 → z = w
  coverX : ∀ i ∈ rows B x y u v, u ∉ cells B x y u i →
    ∀ c, ((cells B x y u i).filter fun z => (pos z).1 = c).card = 1
  coverY : ∀ i ∈ rows B x y u v, (v ∉ cells B x y u i ∨ (core B x y ∩ B i).card = 0) →
    ∀ c, ((cells B x y u i).filter fun z => (pos z).2 = c).card = 1
end Packing43.Mixed
