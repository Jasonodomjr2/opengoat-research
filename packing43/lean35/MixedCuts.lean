import MixedDefs

/- Jasonodomjr2 with ChatGPT. Ordinary label classes partition most
   of the 37 points outside the centers and their common neighborhood.
   Two five-classes leave at most two pairs uncovered. A six-class
   misses only rows through its unique omitted point. -/
namespace Packing43.Mixed
open Finset

variable (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (cap : ∀ z, (pencil B z).card ≤ 6)
    {x y u v : Pt} (hx : x ∈ reg B) (hy : y ∈ reg B)
    (m : missed B x y) (four : (neighborhood B x ∩ neighborhood B y).card = 4)
    (spec : Special B x y u v)

private def ground (B : Blocks) (x y : Pt) : Finset Pt := ((univ \ core B x y).erase x).erase y

include hx hy m four in
private theorem groundCard : (ground B x y).card = 37 := by
  have self (z : Pt) (hz : z ∈ reg B) : z ∉ neighborhood B z := by
    have d : (pencil B z).card = 6 := (mem_filter.mp hz).2
    simp [neighborhood,missed,d]
  have xn : x ∉ core B x y := fun h => self x hx (mem_inter.mp h).1
  have yn : y ∉ core B x y := fun h => self y hy (mem_inter.mp h).2
  have yx : y ≠ x := fun h => self x hx (show x ∈ neighborhood B x from (show y ∈ neighborhood B x from mem_filter.mpr ⟨mem_univ _,m⟩) |> fun e => h ▸ e)
  have cx : x ∈ univ \ core B x y := mem_sdiff.mpr ⟨mem_univ _,xn⟩
  have cy : y ∈ (univ \ core B x y).erase x :=
    mem_erase.mpr ⟨yx,mem_sdiff.mpr ⟨mem_univ _,yn⟩⟩
  rw [ground,card_erase_of_mem cy,card_erase_of_mem cx,card_sdiff_of_subset (subset_univ _),card_fin,core,four]

private theorem outside (i : Ix) (hi : i ∈ rows B x y u v) :
    ground B x y ∩ B i = B i \ core B x y := by
  obtain ⟨io,iy⟩ := mem_sdiff.mp (mem_filter.mp hi).1
  have xn : x ∉ B i := fun h => (mem_sdiff.mp io).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have yn : y ∉ B i := fun h => iy (mem_filter.mpr ⟨mem_univ _,h⟩)
  ext t
  simp only [ground,mem_inter,mem_erase,mem_sdiff,mem_univ,true_and]
  exact ⟨fun h => ⟨h.2,h.1.2.2⟩,fun h => ⟨⟨fun e => yn (e ▸ h.1),
    fun e => xn (e ▸ h.1),h.2⟩,h.1⟩⟩

private theorem tag (i : Ix) (hi : i ∈ rows B x y u v) :
    (core B x y ∩ B i).card ≤ 1 := by
  rcases (mem_filter.mp hi).2 with h|⟨h,_⟩ <;> omega

private def support (B : Blocks) (x y : Pt) (D : Finset Ix) :=
  (ground B x y).filter fun t => ∃ i ∈ D, t ∈ B i

include linear in
private theorem fewThrough {z : Pt} (hz : z ∈ core B x y) {t : Pt}
    (ht : t ∈ ground B x y) :
    ((rows B x y u v ∩ pencil B z).filter fun i => t ∈ B i).card ≤ 1 := by
  have nz : z ≠ t := by
    intro eq
    exact (mem_sdiff.mp (mem_erase.mp (mem_erase.mp ht).2).2).2 (eq ▸ hz)
  refine le_trans (card_le_card ?_) (dualLinear B linear z t nz)
  intro i hi
  obtain ⟨m,ti⟩ := mem_filter.mp hi
  exact mem_inter.mpr ⟨(mem_inter.mp m).2,mem_filter.mpr ⟨mem_univ _,ti⟩⟩

include size linear in
private theorem volume {z : Pt} (hz : z ∈ core B x y) :
    (support B x y (rows B x y u v ∩ pencil B z)).card =
      6 * (rows B x y u v ∩ pencil B z).card := by
  let D := rows B x y u v ∩ pencil B z
  have eq := weightedIncidences (ground B x y) D B (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at eq
  have c (i : Ix) (hi : i ∈ D) : (ground B x y ∩ B i).card = 6 := by
    obtain ⟨ri,pi⟩ := mem_inter.mp hi
    have p := card_pos.mpr (show (core B x y ∩ B i).Nonempty from
      ⟨z,mem_inter.mpr ⟨hz,(mem_filter.mp pi).2⟩⟩)
    have t := tag B i ri
    have k := card_sdiff_add_card_inter (B i) (core B x y)
    rw [size,inter_comm] at k
    rw [outside B i ri]
    omega
  rw [sum_congr rfl c,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm] at eq
  change (support B x y D).card = 6 * D.card
  rw [←eq,support,card_filter]
  refine sum_congr rfl ?_
  intro t ht
  have g : (D.filter fun i => t ∈ B i).card ≤ 1 := fewThrough B linear hz ht
  split
  · rename_i e
    obtain ⟨i,hi,ti⟩ := e
    exact le_antisymm (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,ti⟩⟩) g
  · rename_i e
    exact (card_eq_zero.mpr (eq_empty_of_forall_notMem (fun i hi =>
      e ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩))).symm

include size linear in
private theorem outsideCost (i : Ix) (hi : i ∈ rows B x y u v)
    (D : Finset Ix) (out : i ∉ D) :
    (D.filter fun k => (B i ∩ B k).card = 0).card + 7 ≤
      D.card + ((ground B x y \ support B x y D) ∩ B i).card + (core B x y ∩ B i).card := by
  let S := support B x y D
  have a := weightedIncidences (S ∩ B i) D B (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at a
  have lo : (S ∩ B i).card ≤ ∑ k ∈ D, ((S ∩ B i) ∩ B k).card := by
    rw [←a]
    have e : (S ∩ B i).card = ∑ _t ∈ S ∩ B i, (1 : ℕ) := by simp
    rw [e]
    refine sum_le_sum ?_
    intro t ht
    obtain ⟨k,hk,tk⟩ := (mem_filter.mp (mem_inter.mp ht).1).2
    exact card_pos.mpr ⟨k,mem_filter.mpr ⟨hk,tk⟩⟩
  have hi' : (D.filter fun k => (B i ∩ B k).card = 0).card +
      (∑ k ∈ D, ((S ∩ B i) ∩ B k).card) ≤ D.card := by
    rw [card_filter,←sum_add_distrib]
    calc
      _ ≤ ∑ _k ∈ D, (1 : ℕ) := by
        refine sum_le_sum fun k hk => ?_
        have t := card_le_card (inter_subset_inter (show S ∩ B i ⊆ B i from inter_subset_right)
          (Subset.refl (B k)))
        have h := linear i k (fun e => out (e.symm ▸ hk))
        split <;> omega
      _ = _ := by simp
  have sub : S ∩ B i ⊆ ground B x y ∩ B i :=
    inter_subset_inter (filter_subset _ _) (Subset.refl _)
  have eq := card_sdiff_add_card_eq_card sub
  have t : (ground B x y ∩ B i) \ (S ∩ B i) = (ground B x y \ S) ∩ B i := by
    ext; simp; tauto
  rw [t,outside B i hi] at eq
  have k := card_sdiff_add_card_inter (B i) (core B x y)
  rw [size,inter_comm] at k
  change _ ≤ D.card + ((ground B x y \ S) ∩ B i).card + _
  omega

include size linear cap hx hy m four spec in
theorem pairBound (z w : Pt) (hz : z ∈ core B x y) (hw : w ∈ core B x y) (ne : z ≠ w)
    (sz : (rows B x y u v ∩ pencil B z).card = 5)
    (sw : (rows B x y u v ∩ pencil B w).card = 5) :
    pairMiss B (rows B x y u v ∩ pencil B z) (rows B x y u v ∩ pencil B w) ≤ 2 := by
  let D := rows B x y u v ∩ pencil B z
  let E := rows B x y u v ∩ pencil B w
  let L := ground B x y \ support B x y D
  have c : L.card = 7 := by
    unfold L D
    rw [card_sdiff_of_subset (show support B x y _ ⊆ _ from filter_subset _ _),
      groundCard B hx hy m four,volume B size linear hz,sz]
  have cost (i : Ix) (hi : i ∈ E) :
      (D.filter fun k => (B i ∩ B k).card = 0).card + 1 ≤ (L ∩ B i).card := by
    obtain ⟨ri,pi⟩ := mem_inter.mp hi
    have q := tag B i ri
    have out : i ∉ D := fun zi => ne (card_le_one.mp q _
      (mem_inter.mpr ⟨hz,(mem_filter.mp (mem_inter.mp zi).2).2⟩) _
      (mem_inter.mpr ⟨hw,(mem_filter.mp pi).2⟩))
    have a := outsideCost B size linear i ri D out
    change D.card = 5 at sz
    unfold L; omega
  have capL : (∑ i ∈ E, (L ∩ B i).card) ≤ L.card := by
    have p := weightedIncidences L E B (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at p
    rw [←p]
    exact (sum_le_sum (s:=L) (f:=fun t => (E.filter fun i => t ∈ B i).card)
      (g:=fun _ => 1) (fun t ht => fewThrough B linear hw (mem_sdiff.mp ht).1)).trans
        (by simp)
  have t := (sum_le_sum cost).trans capL
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,c] at t
  change pairMiss B E D + E.card ≤ 7 at t
  rw [pairMissSym] at t
  change E.card = 5 at sw
  change pairMiss B D E ≤ 2
  omega

include size linear cap hx hy m four spec in
theorem sixBound (z : Pt) (hz : z ∈ core B x y)
    (sz : (rows B x y u v ∩ pencil B z).card = 6) :
    pairMiss B (rows B x y u v ∩ pencil B z) (rows B x y u v) ≤ 3 := by
  let R := rows B x y u v
  let D := R ∩ pencil B z
  let L := ground B x y \ support B x y D
  have c : L.card = 1 := by
    unfold L D R
    rw [card_sdiff_of_subset (show support B x y _ ⊆ _ from filter_subset _ _),
      groundCard B hx hy m four,volume B size linear hz,sz]
  obtain ⟨t,eq⟩ := card_eq_one.mp c
  have tg : t ∈ ground B x y := (mem_sdiff.mp (show t ∈ L by rw [eq]; simp)).1
  have cost (i : Ix) (hi : i ∈ R) :
      (D.filter fun k => (B i ∩ B k).card = 0).card ≤
      ∑ w ∈ (core B x y).erase z, if w ∈ B i ∧ t ∈ B i then 1 else 0 := by
    by_cases di : i ∈ D
    · have null : (D.filter fun k => (B i ∩ B k).card = 0).card = 0 := by
        apply card_eq_zero.mpr
        refine eq_empty_of_forall_notMem fun k hk => ?_
        exact card_ne_zero.mpr ⟨z,mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp di).2).2,
          (mem_filter.mp (mem_inter.mp (mem_filter.mp hk).1).2).2⟩⟩ (mem_filter.mp hk).2
      rw [null]
      exact Nat.zero_le _
    have a := outsideCost B size linear i hi D di
    have q := tag B i hi
    change D.card = 6 at sz
    change _ ≤ D.card + (L ∩ B i).card + _ at a
    rw [eq] at a
    by_cases ti : t ∈ B i
    · rw [singleton_inter_of_mem ti,card_singleton] at a
      have az : z ∉ B i := fun zi => di (mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,zi⟩⟩)
      have exact : ((core B x y).erase z).filter (fun w => w ∈ B i ∧ t ∈ B i) =
          core B x y ∩ B i := by
        ext w
        simp only [mem_filter,mem_erase,mem_inter,ti,and_true]
        exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => az (e ▸ h.2),h.1⟩,h.2⟩⟩
      rw [←card_filter,exact]
      omega
    · have empty : ({t} : Finset Pt) ∩ B i = ∅ := by ext; simp; grind
      rw [empty,card_empty] at a
      omega
  have each (w : Pt) (hw : w ∈ (core B x y).erase z) :
      (∑ i ∈ R, if w ∈ B i ∧ t ∈ B i then (1:ℕ) else 0) ≤ 1 := by
    rw [←card_filter]
    have e : R.filter (fun i => w ∈ B i ∧ t ∈ B i) =
        (R ∩ pencil B w).filter (fun i => t ∈ B i) := by
      ext; simp [pencil,and_assoc]
    rw [e]
    exact fewThrough B linear (mem_erase.mp hw).2 tg
  have q := sum_le_sum cost
  rw [sum_comm] at q
  have t := q.trans (sum_le_sum each)
  have fourC : (core B x y).card = 4 := four
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_erase_of_mem hz,fourC] at t
  change pairMiss B D R ≤ 3
  rw [pairMissSym]
  exact t
end Packing43.Mixed
#print axioms Packing43.Mixed.sixBound
#print axioms Packing43.Mixed.pairBound
