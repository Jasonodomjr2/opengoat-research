import RunSearch
import RunMasksProof
import RunTags
import RunSizes

namespace Packing43.Run
open Finset Seeds Sparse

structure State (U P Q X : Finset T) (g : T → Fin 6) (env : Env)
    (k b lo : Nat) (cur L : List T) (R : List (List T))
    (xs : List Pair) (cand : List Item) (m : Masks) : Prop where
  lab : Labeled U g
  part : U = P ∪ (Q ∪ X)
  perm : P ∪ Q = U.filter Function.Injective
  extras : X = U.filter fun w => ¬Function.Injective w
  dis : Disjoint P (Q ∪ X)
  sep : Disjoint Q X
  priceBound : price U g ≤ price P g + 2*b
  ex : env.ex = X.card
  small : X.card ≤ 4
  four : env.ex > 0 → FourCase U g
  pool : ∀ w ∈ U, ¬Function.Injective w → w ∈ env.pool
  cache : env.mask = cacheMasks env.pool
  masks : MaskOK env.pool m P X g k
  value : (xs.map Prod.fst).toFinset = P
  unique : (xs.map Prod.fst).Nodup
  labels : ∀ x ∈ xs, x.2 = (g x.1).val
  past : ∀ v ∈ P, (g v).val ≤ k
  current : cur.toFinset = P.filter fun w => (g w).val = k
  nd : cur.Nodup
  rest : (L :: R).flatten.toFinset = Q
  nodup : (L :: R).flatten.Nodup
  here : ∀ v ∈ L, (g v).val = k
  later : Tagged g (k+1) R
  len : R.length + k = 5
  order : ((cur.length + L.length) :: R.map List.length).Pairwise (· ≥ ·)
  last : env.ex > 0 → ((cur.length + L.length) :: R.map List.length).getLast? = some 1 ∨
    ((cur.length + L.length) :: R.map List.length).getLast? = some 0
  floor : ∀ w ∈ L, lo ≤ key w
  increasing : L.Pairwise fun a b => key a < key b
  sorted : Sorted R
  candidates : ∀ w ∈ Q, ∃ i ∈ cand, i.row = pack w ∧ i.full = tailMiss P w

def Sound : Prop :=
  ∀ {U P Q X : Finset T} {g : T → Fin 6} {env : Env}
    {k b lo : Nat} {cur L : List T} {R : List (List T)}
    {xs : List Pair} {cand : List Item} {m : Masks} {fuel : Nat},
    State U P Q X g env k b lo cur L R xs cand m →
    dfs env fuel k L.length Q.card b lo (cur.map pack) xs cand m = true → False

end Packing43.Run
