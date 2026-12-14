import Reduction

/- Jasonodomjr2 with ChatGPT. A short independent consequence of the degree bound.
   With 36 blocks, one regular point admits a seventh block after four deletions. -/
namespace Packing43
open Finset

def Cap33 : Prop := ∀ (A : Blocks), (∀ i, (A i).card = 7) →
  (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) → ∀ x, (pencil A x).card ≤ 6

namespace Upgrade
variable {n : ℕ} (B : Fin n → Finset Pt)
    (sz : ∀ i, (B i).card = 7)
    (lin : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)

def pen (x : Pt) := univ.filter fun i => x ∈ B i
def good := univ.filter fun x => (pen B x).card = 6
def f (x : Pt) := 6 - (pen B x).card
def free (x y : Pt) := (pen B x ∩ pen B y).card = 0
instance (x y : Pt) : Decidable (free B x y) := by unfold free; infer_instance
def near (x : Pt) := univ.filter (free B x)

include sz lin in
theorem capTransfer (cap : Cap33) (lo : 33 ≤ n) (x : Pt) : (pen B x).card ≤ 6 := by
  by_contra bad
  obtain ⟨I, -, sub, seven⟩ := exists_subsuperset_card_eq (empty_subset (pen B x))
    (by simp : (∅ : Finset (Fin n)).card ≤ 7) (by omega)
  obtain ⟨J,ij,-,m⟩ := exists_subsuperset_card_eq (subset_univ I) (show I.card ≤ 33 by omega)
    (by rw [card_fin]; exact lo)
  let e := (equivFinOfCardEq m).symm
  let C : Blocks := fun i => B (e i).val
  have bound := cap C (fun i => sz _) (fun i j ne =>
    lin _ _ (fun h => ne (e.injective (Subtype.ext h)))) x
  have h : I ⊆ (pencil C x).image (fun i => (e i).val) := by
    intro i hi
    obtain ⟨k,hk⟩ := e.surjective ⟨i,ij hi⟩
    have eq : (e k).val = i := congrArg Subtype.val hk
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _, by
      unfold C; rw [eq]; exact (mem_filter.mp (sub hi)).2⟩,eq⟩
  have := (card_le_card h).trans (card_image_le.trans bound)
  omega

include sz in
theorem icount : (∑ x, (pen B x).card) = n * 7 := by
  have eq := weightedIncidences univ univ B (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,univ_inter,sz,card_fin] at eq
  exact eq

include sz lin in
theorem cover (x : Pt) (hx : x ∈ good B) : (near B x).card = 6 := by
  have dx : (pen B x).card = 6 := (mem_filter.mp hx).2
  let U := (pen B x).biUnion (fun i => (B i).erase x)
  have count : U.card = 36 := by
    unfold U
    rw [card_biUnion]
    · have h : ∀ i ∈ pen B x, ((B i).erase x).card = 6 := by
        intro i hi; rw [card_erase_of_mem (mem_filter.mp hi).2, sz]
      rw [sum_congr rfl h, sum_const, dx]; decide
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro y yi yj
    have xy := card_le_one.mp (lin i j ne) x
      (mem_inter.mpr ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2⟩)
      y (mem_inter.mpr ⟨(mem_erase.mp yi).2, (mem_erase.mp yj).2⟩)
    exact (mem_erase.mp yi).1 xy.symm
  have notself : x ∉ U := by
    intro hm
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
    exact (mem_erase.mp hi).1 rfl
  have he : near B x = univ \ insert x U := by
    ext y
    simp only [near,mem_filter,mem_sdiff,mem_univ,true_and,mem_insert,not_or]
    constructor
    · intro hm
      refine ⟨?_,?_⟩
      · rintro rfl; simp [free,dx] at hm
      intro hy
      obtain ⟨i,hi,mi⟩ := mem_biUnion.mp hy
      exact (card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,
        (show i ∈ pen B y from mem_filter.mpr ⟨mem_univ _,(mem_erase.mp mi).2⟩)⟩⟩).ne' hm
    rintro ⟨ne,nh⟩
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    exact nh (mem_biUnion.mpr ⟨i, (mem_inter.mp hi).1, mem_erase.mpr
      ⟨ne, (mem_filter.mp (mem_inter.mp hi).2).2⟩⟩)
  rw [he,card_sdiff_of_subset (subset_univ _),card_insert_of_notMem notself,card_fin,count]

include sz in
theorem manyFree (cap : ∀ x, (pen B x).card ≤ 6) (y : Pt) :
    (good B).card * f B y ≤ ((good B).filter (free B y)).card * f B y + 30 * f B y := by
  by_cases dy : (pen B y).card = 6
  · simp [f,dy]
  let T := (good B).filter fun x => ¬ free B y x
  have sub : T ⊆ (pen B y).biUnion (fun i => (B i).erase y) := by
    intro x hx
    obtain ⟨rg, e⟩ := mem_filter.mp hx
    have ne : x ≠ y := by rintro rfl; exact dy (mem_filter.mp rg).2
    obtain ⟨i,hi⟩ := card_ne_zero.mp e
    exact mem_biUnion.mpr ⟨i,(mem_inter.mp hi).1,mem_erase.mpr
      ⟨ne,(mem_filter.mp (mem_inter.mp hi).2).2⟩⟩
  have u := cap y
  have m := (card_le_card sub).trans (card_biUnion_le_card_mul (pen B y)
    (fun i => (B i).erase y) 6 (fun i hi => by rw [card_erase_of_mem (mem_filter.mp hi).2,sz]))
  have w : ((good B).filter (free B y)).card + T.card = (good B).card :=
    card_filter_add_card_filter_not _
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

include sz in
theorem goodPoint (hn : n = 36) (cap : ∀ x, (pen B x).card ≤ 6) :
    ∃ x ∈ good B, 2 ≤ ∑ y ∈ near B x, f B y := by
  have sf : (∑ y, f B y) = 6 := by
    have h : (∑ y, (pen B y).card) + (∑ y, f B y) = ∑ _y : Pt, 6 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ => Nat.add_sub_of_le (cap y)
    rw [icount B sz,sum_const,card_fin,nsmul_eq_mul,Nat.cast_id] at h
    omega
  have ng : 37 ≤ (good B).card := by
    have b : ∑ _x : Pt, 1 ≤ ∑ x : Pt, (f B x + if (pen B x).card = 6 then 1 else 0) := by
      refine sum_le_sum ?_
      intro i _
      have := cap i
      unfold f; split <;> omega
    rw [sum_const,card_fin,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,sf,← card_filter] at b
    unfold good; omega
  by_contra bad
  have sml : ∀ x ∈ good B, (∑ y ∈ near B x, f B y) ≤ 1 := by
    intro x hx; by_contra h; exact bad ⟨x,hx,by omega⟩
  have lo := sum_le_sum (s := univ) (fun y _ => manyFree B sz cap y)
  have hi := sum_le_sum sml
  have trans : (∑ x ∈ good B, ∑ y ∈ near B x, f B y) =
      ∑ y, ((good B).filter (free B y)).card * f B y := by
    simp only [near, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have : ∀ x, free B x y ↔ free B y x := fun x => by simp [free, inter_comm]
    rw [show (∑ x ∈ good B, if free B x y then f B y else 0) =
        ∑ x ∈ good B, if free B y x then f B y else 0 from
      sum_congr rfl fun x _ => if_congr (this x) rfl rfl, ← sum_filter, sum_const, nsmul_eq_mul,
      Nat.cast_id]
  rw [trans,sum_const,nsmul_eq_mul,Nat.cast_id] at hi
  rw [← mul_sum,sum_add_distrib,← mul_sum, sf] at lo
  omega

include sz lin in
theorem fewBad (hn : n = 36) (cap : ∀ x, (pen B x).card ≤ 6)
    (x : Pt) (hx : x ∈ good B) (many : 2 ≤ ∑ y ∈ near B x, f B y) :
    32 ≤ (univ.filter fun i => (insert x (near B x) ∩ B i).card ≤ 1).card := by
  let A := insert x (near B x)
  have dx : (pen B x).card = 6 := (mem_filter.mp hx).2
  have self : x ∉ near B x := by simp [near,free,dx]
  have an : A.card = 7 := by rw [card_insert_of_notMem self,cover B sz lin x hx]
  have lower : ∀ i, 1 ≤ (A ∩ B i).card := by
    intro i
    by_cases xi : x ∈ B i
    · exact card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_insert_self _ _,xi⟩⟩
    have u : ∑ k ∈ pen B x, (B i ∩ B k).card ≤ ∑ _k ∈ pen B x, 1 :=
      sum_le_sum fun k hk => lin i k (by rintro rfl; exact xi (mem_filter.mp hk).2)
    rw [sum_const,dx,nsmul_eq_mul,Nat.cast_id] at u
    have sub : B i ⊆ (A ∩ B i) ∪ (pen B x).biUnion (fun k => B i ∩ B k) := by
      intro y hy
      by_cases e : free B x y
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_insert_of_mem (mem_filter.mpr
          ⟨mem_univ _,e⟩),hy⟩)
      obtain ⟨k,hk⟩ := card_ne_zero.mp e
      exact mem_union_right _ (mem_biUnion.mpr ⟨k,(mem_inter.mp hk).1,
        mem_inter.mpr ⟨hy,(mem_filter.mp (mem_inter.mp hk).2).2⟩⟩)
    have w := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le.trans u) _))
    rw [sz] at w
    omega
  have cnt := weightedIncidences A univ B (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at cnt
  change (∑ y ∈ A, (pen B y).card) = _ at cnt
  have bal : (∑ y ∈ A, (pen B y).card) + (∑ y ∈ A, f B y) = ∑ _y ∈ A, 6 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => Nat.add_sub_of_le (cap y)
  have sumf : (∑ y ∈ A, f B y) = f B x + ∑ y ∈ near B x, f B y := sum_insert self
  rw [cnt,sumf,sum_const,an,nsmul_eq_mul,Nat.cast_id] at bal
  have low : ∑ _i : Fin n, 2 ≤
      ∑ i, ((A ∩ B i).card + if (A ∩ B i).card ≤ 1 then 1 else 0) := by
    refine sum_le_sum ?_
    intro i _
    have := lower i
    split <;> omega
  rw [sum_const,card_fin,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,← card_filter] at low
  change 32 ≤ (univ.filter fun i => (A ∩ B i).card ≤ 1).card
  omega

include sz lin in
theorem improve (hn : n = 36) (cap : Cap33) : False := by
  have cp := capTransfer B sz lin cap (by omega)
  obtain ⟨x,hx,many⟩ := goodPoint B sz hn cp
  have dx : (pen B x).card = 6 := (mem_filter.mp hx).2
  let A := insert x (near B x)
  have self : x ∉ near B x := by simp [near,free,dx]
  have an : A.card = 7 := by rw [card_insert_of_notMem self,cover B sz lin x hx]
  let J := univ.filter fun i => (A ∩ B i).card ≤ 1
  have sub : pen B x ⊆ J := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,card_le_one.mpr ?_⟩
    have only : ∀ y ∈ A ∩ B i, y = x := by
      intro y hy
      obtain ⟨m,n⟩ := mem_inter.mp hy
      rcases mem_insert.mp m with e | e
      · exact e
      have z : free B x y := (mem_filter.mp e).2
      have q : 0 < (pen B x ∩ pen B y).card := card_pos.mpr
        ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,n⟩⟩⟩
      exact False.elim (q.ne' z)
    exact fun y hy z hz => (only y hy).trans (only z hz).symm
  obtain ⟨I,inp,ins,ic⟩ := exists_subsuperset_card_eq sub
    (by omega : (pen B x).card ≤ 32) (fewBad B sz lin hn cp x hx many)
  let e := (equivFinOfCardEq ic).symm
  let C : Blocks := Fin.cons (α := fun _ : Fin 33 => Finset Pt) A (fun i : Fin 32 => B (e i).val)
  have c0 : C 0 = A := Fin.cons_zero ..
  have ci (i : Fin 32) : C i.succ = B (e i).val := Fin.cons_succ ..
  have csz : ∀ i, (C i).card = 7 := by
    intro i; cases i using Fin.cases with
    | zero => rw [c0,an]
    | succ j => rw [ci,sz]
  have clin : ∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1 := by
    intro i j ne
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact False.elim (ne rfl)
      | succ k => rw [c0,ci]; exact (mem_filter.mp (ins (e k).property)).2
    | succ k =>
      cases j using Fin.cases with
      | zero => rw [ci,c0,inter_comm]; exact (mem_filter.mp (ins (e k).property)).2
      | succ l =>
        rw [ci,ci]; exact lin _ _ (fun he => ne (congrArg Fin.succ (e.injective (Subtype.ext he))))
  have bound := cap C csz clin x
  have z : 0 ∈ pencil C x := mem_filter.mpr ⟨mem_univ _,by rw [c0];exact mem_insert_self _ _⟩
  let back := Fin.cases (motive := fun _ : Fin 33 => Fin n) (e 0).val (fun j => (e j).val)
  have inj : pen B x ⊆ ((pencil C x).erase 0).image back := by
    intro i hi
    obtain ⟨k,hk⟩ := e.surjective ⟨i,inp hi⟩
    have eq : (e k).val = i := congrArg Subtype.val hk
    have mp : k.succ ∈ pencil C x :=
      mem_filter.mpr ⟨mem_univ _,by rw [ci,eq];exact (mem_filter.mp hi).2⟩
    refine mem_image.mpr ⟨k.succ,mem_erase.mpr ⟨Fin.succ_ne_zero _,mp⟩,?_⟩
    simpa [back] using eq
  have t := (card_le_card inj).trans card_image_le
  rw [card_erase_of_mem z] at t
  omega

end Upgrade

theorem upper35_of_cap (cap : Cap33) : ¬ HasBlocks 36 := by
  rintro ⟨B,sz,lin⟩
  exact Upgrade.improve B sz lin rfl cap

end Packing43
#print axioms Packing43.upper35_of_cap
