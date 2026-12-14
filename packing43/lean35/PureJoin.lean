import PureProof

/- Jasonodomjr2 with ChatGPT. Assemble the finite exclusions once
   for each size of the first label class. -/
namespace Packing43.Sparse.Packing
open Finset Seeds

def Excluded (L : List Tail) : Prop :=
  ∀ T : Finset Tail, PureCase L.toFinset T → False

theorem cons3 {L : List Tail} {R : List (List Tail)} {p : Plan}
    (a : verify L 15 6 2 p = true) (len : L.length = 3) (nd : L.Nodup)
    (rest : ∀ E ∈ R, Excluded E) : ∀ E ∈ L :: R, Excluded E := by
  intro E em
  rcases List.mem_cons.mp em with rfl | hm
  · intro T bad
    have eq : E.toFinset.card = 3 := (List.toFinset_card_of_nodup nd).trans len
    rcases bad with h|⟨lo,_⟩
    · rw [eq] at h
      exact exclude h nd p (by decide) a
    · omega
  exact rest _ hm

theorem consMore {L : List Tail} {R : List (List Tail)} {p q : Plan} {k : ℕ}
    (a : verify L 15 6 (pureCut k) p = true) (b : verify L 16 8 k q = true)
    (len : L.length = k) (nd : L.Nodup)
    (rest : ∀ E ∈ R, Excluded E) : ∀ E ∈ L :: R, Excluded E := by
  intro E em
  rcases List.mem_cons.mp em with rfl | hm
  · intro T bad
    have eq : E.toFinset.card = k := (List.toFinset_card_of_nodup nd).trans len
    rcases bad with h|⟨_,h⟩
    · rw [eq] at h
      exact exclude h nd p (by decide) a
    · rw [eq] at h
      exact exclude h nd q (by decide) b
  exact rest _ hm

end Packing43.Sparse.Packing

