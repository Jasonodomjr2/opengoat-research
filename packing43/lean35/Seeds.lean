import Normalize
import PA26

/- Jasonodomjr2 with ChatGPT.
   Reduce a packing with a point of degree seven to a search on
   length-six tails. The first column is omitted after selecting
   two of its classes. No validation of the search is assumed here. -/
namespace Packing43.Seeds
open Finset Normal

abbrev Tail := Fin 6 → Fin 6
def valid (spare : Bool) (w : Tail) : Prop :=
  ∀ i j, w i = w j → i = j ∨ (w i = 0 ∧ spare = true)
def overlap (w v : Tail) := (univ.filter fun j => w j = v j).card
def zeroes (w : Tail) := (univ.filter fun j => w j = 0).card
def excess (w : Tail) := zeroes w - 1
def cost (D : Finset Tail) (w : Tail) := excess w + (D.filter fun v => overlap w v = 0).card

/-- D is the second selected class (or four of its rows).
    T consists of all sixteen remaining tails. With five marks, 0 can
    repeat. The missing incidences between the two classes count twice. -/
structure SeedCase (spare : Bool) (D T : Finset Tail) : Prop where
  seedSize : D.card = if spare then 5 else 4
  restSize : T.card = 16
  separate : Disjoint D T
  good : ∀ w ∈ D ∪ T, valid spare w
  sparse : ∀ w ∈ D ∪ T, ∀ v ∈ D ∪ T, w ≠ v → overlap w v ≤ 1
  deranged : ∀ w ∈ D, ∀ v ∈ D, w ≠ v → overlap w v = 0
  four : 4 ≤ (D.filter Function.Injective).card
  budget : spare = true → 2 * (∑ w ∈ D, excess w) + (∑ w ∈ T, cost D w) ≤ 12

def rowMiss (a : Table) (G : Finset Ix) (i : Ix) :=
  (G.filter fun k => agreements (a i) (a k) = 0).card

def tails (a : Table) (G : Finset Ix) := G.image (fun i => tail (a i))

theorem agreementSplit (u v : Word) :
    agreements u v = overlap (tail u) (tail v) + if u 0 = v 0 then 1 else 0 := by
  unfold agreements overlap tail
  have split : (univ.filter fun c => u c = v c) =
      (univ.filter fun c => u c.succ = v c.succ).image Fin.succ ∪
      (({0} : Finset (Fin 7)).filter fun c => u c = v c) := by
    ext c
    refine Fin.cases ?_ (fun j => ?_) c
    · simp
    · simp
  have dis : Disjoint ((univ.filter fun c : Fin 6 => u c.succ = v c.succ).image Fin.succ)
      (({0} : Finset (Fin 7)).filter fun c => u c = v c) := by
    refine disjoint_left.mpr ?_
    intro c hc h
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    simp at h
  rw [split,card_union_of_disjoint dis,card_image_of_injective _ (Fin.succ_injective 6)]
  rw [filter_singleton]
  split <;> simp_all

theorem rowTranspose (a : Table) (G H : Finset Ix) :
    (∑ i ∈ G, rowMiss a H i) = ∑ i ∈ H, rowMiss a G i := by
  unfold rowMiss agreements
  simp only [card_filter]
  rw [sum_comm]
  simp only [eq_comm]

variable {a : Table} {S : Finset Ix} (norm : Normalized a S)

include norm in
theorem tailInjective : Set.InjOn (fun i => tail (a i)) ↑S := by
  intro i hi k hk same
  by_contra ne
  have h := norm.sparse i hi k hk ne
  change tail (a i) = tail (a k) at same
  rw [agreementSplit,same] at h
  have eq : overlap (tail (a k)) (tail (a k)) = 6 := by simp [overlap]
  omega

include norm in
theorem groupDistinct {i k : Ix} (hi : i ∈ S) (hk : k ∈ S) (h : a i 0 = a k 0)
    (j : Fin 6) (eq : tail (a i) j = tail (a k) j) : i = k := by
  by_contra ne
  have p : 0 < overlap (tail (a i)) (tail (a k)) :=
    card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  have q := norm.sparse i hi k hk ne
  rw [agreementSplit,ite_eq_left h] at q
  omega

include norm in
theorem markInjective : Set.InjOn (fun i => tail (a i) 0) ↑(markSet a S) := by
  intro i hi k hk eq
  obtain ⟨his,hi0⟩ := mem_filter.mp hi
  obtain ⟨hks,hk0⟩ := mem_filter.mp hk
  exact groupDistinct norm his hks (hi0.trans hk0.symm) 0 eq

include norm in
theorem markNonzero (five : (markSet a S).card = 5) {i : Ix} (hi : i ∈ markSet a S) :
    tail (a i) 0 ≠ 0 := by
  let P := (markSet a S).image fun k => tail (a k) 0
  have sz : P.card = 5 := (card_image_of_injOn (markInjective norm)).trans five
  have sub : (univ.erase (0 : Fin 6)) ⊆ P := by
    intro z hz
    exact mem_image.mpr (norm.labels z (.inl (mem_erase.mp hz).1))
  have eq : univ.erase (0 : Fin 6) = P :=
    eq_of_subset_of_card_le sub (by rw [sz,card_erase_of_mem (mem_univ _),card_fin])
  have h : tail (a i) 0 ∈ P := mem_image_of_mem _ hi
  rw [←eq] at h
  exact (mem_erase.mp h).1


include norm in
theorem excessBound (five : (markSet a S).card = 5) (k : Ix)
    (hk : k ∈ S \ markSet a S) :
    excess (tail (a k)) ≤ rowMiss a (markSet a S) k := by
  let M := markSet a S
  let W := M.filter fun i => ¬agreements (a k) (a i) = 0
  let J := univ.filter fun j => ¬tail (a k) j = 0
  have notMark : a k 0 ≠ 0 := fun h =>
    (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨(mem_sdiff.mp hk).1,h⟩)
  have sub : (W.image fun i => tail (a i) 0) ⊆ J.image (tail (a k)) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨im,pos⟩ := mem_filter.mp hi
    have h0 : a i 0 = 0 := (mem_filter.mp im).2
    rw [agreementSplit,h0,ite_eq_right notMark,add_zero] at pos
    obtain ⟨j,hj⟩ := card_ne_zero.mp pos
    have eq := (mem_filter.mp hj).2
    rw [norm.constant i im j] at eq
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,eq ▸ markNonzero norm five im⟩,eq⟩
  have inj : Set.InjOn (fun i => tail (a i) 0) ↑W :=
    fun _ hi _ hk e => markInjective norm (mem_filter.mp hi).1 (mem_filter.mp hk).1 e
  have bound := (card_le_card sub).trans card_image_le
  rw [card_image_of_injOn inj] at bound
  have w : rowMiss a M k + W.card = 5 :=
    (card_filter_add_card_filter_not _).trans five
  have j : zeroes (tail (a k)) + J.card = 6 :=
    (card_filter_add_card_filter_not _).trans (card_fin 6)
  change zeroes (tail (a k)) - 1 ≤ rowMiss a M k
  omega

theorem zeroesPos {w : Tail} {spare : Bool} (h : valid spare w) : 1 ≤ zeroes w := by
  by_contra bad
  have nz (i : Fin 6) : w i ≠ 0 := by
    intro e
    have p : 0 < zeroes w := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    omega
  have inj : Function.Injective w := by
    intro i j e
    rcases h i j e with r|r
    · exact r
    · exact False.elim (nz i r.1)
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj 0
  exact nz i hi

theorem zeroesTwo {w : Tail} {spare : Bool} (h : valid spare w)
    (notPerm : ¬Function.Injective w) : 2 ≤ zeroes w := by
  by_contra bad
  apply notPerm
  intro i j e
  rcases h i j e with r|r
  · exact r
  · have q : zeroes w ≤ 1 := by omega
    exact card_le_one.mp q i (mem_filter.mpr ⟨mem_univ _,r.1⟩)
      j (mem_filter.mpr ⟨mem_univ _,e ▸ r.1⟩)


theorem seedFour {spare : Bool} {D : Finset Tail}
    (dsize : D.card = if spare then 5 else 4)
    (good : ∀ w ∈ D, valid spare w)
    (deranged : ∀ w ∈ D, ∀ v ∈ D, w ≠ v → overlap w v = 0) :
    4 ≤ (D.filter Function.Injective).card := by
  cases spare with
  | false =>
    have sub : D ⊆ D.filter Function.Injective := by
      intro w hw
      refine mem_filter.mpr ⟨hw,?_⟩
      intro i j eq
      rcases good w hw i j eq with e|e
      · exact e
      · cases e.2
    have h := card_le_card sub
    simpa [dsize] using h
  | true =>
    have bound : (∑ w ∈ D, zeroes w) ≤ 6 := by
      unfold zeroes
      simp only [card_filter]
      rw [sum_comm]
      calc
        _ ≤ ∑ _j : Fin 6, (1 : ℕ) := by
          refine sum_le_sum ?_
          intro j _
          rw [←card_filter]
          refine card_le_one.mpr ?_
          intro w hw v hv
          obtain ⟨hw,wo⟩ := mem_filter.mp hw
          obtain ⟨hv,vo⟩ := mem_filter.mp hv
          by_contra ne
          have p : 0 < overlap w v :=
            card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,wo.trans vo.symm⟩⟩
          exact (Nat.ne_of_gt p) (deranged w hw v hv ne)
        _ = 6 := by simp
    have lower : (∑ w ∈ D, (1 + if Function.Injective w then 0 else 1 : ℕ)) ≤
        ∑ w ∈ D, zeroes w := by
      refine sum_le_sum fun w hw => ?_
      split
      · exact zeroesPos (good w hw)
      · exact zeroesTwo (good w hw) (by assumption)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at lower
    have eq : (∑ w ∈ D, (if Function.Injective w then 0 else 1 : ℕ)) =
        (D.filter fun w => ¬ Function.Injective w).card := by
      rw [card_filter]
      simp
    have split := card_filter_add_card_filter_not (s:=D) Function.Injective
    simp only [ite_true] at dsize
    rw [←eq] at split
    omega


include norm in
theorem seedBudget (D : Finset Ix) (five : (markSet a S).card = 5)
    (sub : D ⊆ S \ markSet a S)
    (outside : ∀ i ∈ (S \ markSet a S) \ D, ∀ k ∈ D, a i 0 ≠ a k 0)
    (budget : (∑ i ∈ markSet a S, rowMiss a S i) + (∑ i ∈ D, rowMiss a S i) ≤ 12) :
    2 * (∑ w ∈ tails a D, excess w) +
      (∑ w ∈ tails a ((S \ markSet a S) \ D), cost (tails a D) w) ≤ 12 := by
  let M := markSet a S
  let U := S \ M
  let T := U \ D
  have um : U ⊆ S := sdiff_subset
  have mu : M ⊆ S := filter_subset _ _
  have tu : T ⊆ U := sdiff_subset
  have ds : D ⊆ S := sub.trans um
  have di : Set.InjOn (fun i => tail (a i)) ↑D :=
    (tailInjective norm).mono (show (D : Set Ix) ⊆ S from ds)
  have ti : Set.InjOn (fun i => tail (a i)) ↑T :=
    (tailInjective norm).mono (show (T : Set Ix) ⊆ S from tu.trans um)
  have charge (i : Ix) (hi : i ∈ T) :
      cost (tails a D) (tail (a i)) = excess (tail (a i)) + rowMiss a D i := by
    unfold cost tails rowMiss
    rw [filter_image,card_image_of_injOn (di.mono (show _ from filter_subset _ _))]
    congr 2
    ext k
    rw [mem_filter,mem_filter]
    refine and_congr_right fun hk => ?_
    rw [agreementSplit,ite_eq_right (outside i hi k hk),add_zero]
  have upD : ∑ i ∈ D, excess (tail (a i)) ≤ ∑ i ∈ D, rowMiss a M i :=
    sum_le_sum fun i hi => excessBound norm five i (sub hi)
  have upT : ∑ i ∈ T, excess (tail (a i)) ≤ ∑ i ∈ T, rowMiss a M i :=
    sum_le_sum fun i hi => excessBound norm five i (tu hi)
  have left : (∑ i ∈ T, rowMiss a M i) + (∑ i ∈ D, rowMiss a M i) ≤ ∑ i ∈ M, rowMiss a S i := by
    rw [rowTranspose a M S]
    exact le_trans (le_of_eq (sum_sdiff sub)) (sum_le_sum_of_subset um)
  have right : (∑ i ∈ T, rowMiss a D i) + (∑ i ∈ D, rowMiss a M i) ≤ ∑ i ∈ D, rowMiss a S i := by
    rw [rowTranspose a D S,rowTranspose a D M]
    have small : (∑ i ∈ T, rowMiss a D i) ≤ ∑ i ∈ U, rowMiss a D i :=
      sum_le_sum_of_subset tu
    have eq : (∑ i ∈ U, rowMiss a D i) + (∑ i ∈ M, rowMiss a D i) =
        ∑ i ∈ S, rowMiss a D i := sum_sdiff mu
    omega
  change 2 * (∑ w ∈ tails a D, excess w) + (∑ w ∈ tails a T, cost (tails a D) w) ≤ 12
  unfold tails
  rw [sum_image di,sum_image ti]
  have t : (∑ i ∈ T, cost (tails a D) (tail (a i))) =
      (∑ i ∈ T, excess (tail (a i))) + ∑ i ∈ T, rowMiss a D i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl charge
  unfold tails at t
  rw [t]
  change (∑ i ∈ M, rowMiss a S i) + (∑ i ∈ D, rowMiss a S i) ≤ 12 at budget
  omega


include norm in
theorem seedOfRows (rows : S.card = 26) (spare : Bool)
    (count : (markSet a S).card = if spare then 5 else 6)
    (D : Finset Ix) (dsize : D.card = if spare then 5 else 4)
    (sub : D ⊆ S \ markSet a S)
    (same : ∀ i ∈ D, ∀ k ∈ D, a i 0 = a k 0)
    (outside : spare = true → ∀ i ∈ (S \ markSet a S) \ D, ∀ k ∈ D, a i 0 ≠ a k 0)
    (budget : spare = true →
      (∑ i ∈ markSet a S, rowMiss a S i) + (∑ i ∈ D, rowMiss a S i) ≤ 12) :
    SeedCase spare (tails a D) (tails a ((S \ markSet a S) \ D)) := by
  let U := S \ markSet a S
  let T := U \ D
  have um : U ⊆ S := sdiff_subset
  have tu : T ⊆ U := sdiff_subset
  have ds : D ⊆ S := sub.trans um
  have ts : T ⊆ S := tu.trans um
  have di : Set.InjOn (fun i => tail (a i)) ↑D :=
    (tailInjective norm).mono (show (D : Set Ix) ⊆ S from ds)
  have ti : Set.InjOn (fun i => tail (a i)) ↑T :=
    (tailInjective norm).mono (show (T : Set Ix) ⊆ S from ts)
  have dsz : (tails a D).card = if spare then 5 else 4 :=
    (card_image_of_injOn di).trans dsize
  have src (w : Tail) (hw : w ∈ tails a D ∪ tails a T) : ∃ i ∈ U, tail (a i) = w := by
    rcases mem_union.mp hw with hd|ht
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      exact ⟨i,sub hi,rfl⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact ⟨i,tu hi,rfl⟩
  have good : ∀ w ∈ tails a D ∪ tails a T, valid spare w := by
    intro w hw c d
    obtain ⟨i,hi,rfl⟩ := src w hw
    intro eq
    rcases norm.distinct i hi c d eq with e|⟨ez,e5⟩
    · exact .inl e
    · have hb : spare = true := by
        cases spare
        · simp at count
          omega
        · rfl
      exact .inr ⟨ez,hb⟩
  have deranged : ∀ w ∈ tails a D, ∀ v ∈ tails a D, w ≠ v → overlap w v = 0 := by
    intro w hw v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    intro ne
    have h := norm.sparse i (ds hi) k (ds hk) (fun e => ne (e ▸ rfl))
    rw [agreementSplit,ite_eq_left (same i hi k hk)] at h
    omega
  refine ⟨dsz,?_,?_,good,?_,deranged,
    seedFour dsz (fun w hw => good w (mem_union_left _ hw)) deranged,?_⟩
  · have h : T.card = 16 := by
      unfold T U
      rw [card_sdiff_of_subset sub,card_sdiff_of_subset (show markSet a S ⊆ S from filter_subset _ _),rows,count,dsize]
      cases spare <;> rfl
    exact (card_image_of_injOn ti).trans h
  · refine disjoint_left.mpr ?_
    intro w hw ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨k,hk,e⟩ := mem_image.mp ht
    have eq : k = i := tailInjective norm (ts hk) (ds hi) e
    exact (mem_sdiff.mp hk).2 (eq ▸ hi)
  · intro w hw v hv
    obtain ⟨i,hi,rfl⟩ := src w hw
    obtain ⟨k,hk,rfl⟩ := src v hv
    intro ne
    have h := norm.sparse i (um hi) k (um hk) (fun e => ne (e ▸ rfl))
    rw [agreementSplit] at h
    omega
  · intro hs
    exact seedBudget norm D (by simpa [hs] using count) sub (outside hs) (budget hs)


theorem seedFromPacking (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (x : Pt) (hx : (pencil B x).card = 7) :
    ∃ spare D T, SeedCase spare D T := by
  let S := off B x
  have rows : S.card = 26 := by
    unfold S
    rw [off,card_sdiff_of_subset (subset_univ _),card_fin,hx]
  obtain ⟨col,width,cover,y,z,yx,zx,yz,same,pair⟩ := pairAtSeven B size linear x hx
  have avoid (i : Ix) (hi : i ∈ S) : x ∉ B i := by
    intro h
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have count : (cls B S y).card = 6 ∨ (cls B S y).card = 5 :=
    pair.imp (fun h => h.1) (fun h => h.1)
  obtain ⟨a,lab,enc⟩ := canEncode B linear S x y col avoid width cover count
  obtain ⟨e,eq⟩ := enc.colEq
  have z0 : (lab z).1 = 0 := by rw [eq z zx,←same,←eq y yx,enc.marked]
  let v := (lab z).2
  have zv : lab z = (0,v) := Prod.ext z0 rfl
  have nz : v ≠ 0 := by
    intro zero
    apply yz
    refine enc.inj (mem_erase.mpr ⟨yx,mem_univ _⟩) (mem_erase.mpr ⟨zx,mem_univ _⟩) ?_
    rw [enc.marked,zv,zero]
  let D := cls B S z
  have membership (i : Ix) (hi : i ∈ S) : i ∈ D ↔ a i 0 = v := by
    rw [←mem_graph_iff,←enc.rows i hi,←zv]
    constructor
    · intro h
      exact mem_image_of_mem _ (mem_filter.mp h).2
    · intro h
      obtain ⟨w,hw,h⟩ := mem_image.mp h
      have we : w ∈ univ.erase x :=
        mem_erase.mpr ⟨fun eq => avoid i hi (eq ▸ hw),mem_univ _⟩
      have wz := enc.inj we (mem_erase.mpr ⟨zx,mem_univ _⟩) h
      exact mem_filter.mpr ⟨hi,wz ▸ hw⟩
  have ds : D ⊆ S := filter_subset _ _
  have sub : D ⊆ S \ markSet a S := by
    intro i hi
    refine mem_sdiff.mpr ⟨ds hi,fun m => nz ?_⟩
    exact ((membership i (ds hi)).mp hi).symm.trans (mem_filter.mp m).2
  have groups (i : Ix) (hi : i ∈ D) (k : Ix) (hk : k ∈ D) : a i 0 = a k 0 :=
    ((membership i (ds hi)).mp hi).trans ((membership k (ds hk)).mp hk).symm
  rcases pair with ⟨six,many⟩|⟨five,dsize,bd⟩
  · obtain ⟨G,gd,sz⟩ := exists_subset_card_eq many
    refine ⟨false,_,_,seedOfRows enc.norm rows false (enc.marks ▸ six) G sz
      (gd.trans sub) (fun i hi k hk => groups i (gd hi) k (gd hk)) ?_ ?_⟩
    · intro h
      cases h
    · intro h
      cases h
  · have incidence (w : Pt) :
        (∑ i ∈ cls B S w, rowMiss a S i) = classLeave B S w := by
      refine sum_congr rfl ?_
      intro i hi
      unfold rowMiss
      congr 1
      refine filter_congr ?_
      intro k hk
      rw [enc.overlap i (mem_filter.mp hi).1 k hk]
    refine ⟨true,_,_,seedOfRows enc.norm rows true (enc.marks ▸ five) D dsize sub groups ?_ ?_⟩
    · intro _ i hi k hk same
      obtain ⟨im,id⟩ := mem_sdiff.mp hi
      exact id ((membership i (mem_sdiff.mp im).1).mpr (same.trans ((membership k (ds hk)).mp hk)))
    · intro _
      unfold D
      rw [enc.marks,incidence,incidence]
      exact bd

def excluded : Prop := ∀ spare D T, ¬SeedCase spare D T

theorem pointDegreeSix (h : excluded) (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (x : Pt) : (pencil B x).card ≤ 6 := by
  have seven := pointDegreeSeven B size linear x
  by_contra bad
  obtain ⟨spare,D,T,seed⟩ := seedFromPacking B size linear x (by omega)
  exact h spare D T seed

#print axioms pointDegreeSix
end Packing43.Seeds

