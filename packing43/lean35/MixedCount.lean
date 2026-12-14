import MixedDefs
import WeakGraph

/- Jasonodomjr2 with ChatGPT. Counting the rows that admit both
   projections at two regular centers with four common misses. -/
namespace Packing43.Mixed
open Finset
variable (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (cap : ∀ z, (pencil B z).card ≤ 6)
    (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B)
    (m : missed B x y)
    (four : (neighborhood B x ∩ neighborhood B y).card = 4)
    (u v : Pt) (spec : Special B x y u v)

include hx hy m in
theorem outerSize : (outer B x y).card = 21 := by
  have py : (pencil B y).card = 6 := (mem_filter.mp hy).2
  rw [outer,card_sdiff_of_subset (pencilOff B m),offCard B x hx,py]

theorem coreOuter (z : Pt) (hz : z ∈ core B x y) :
    pencil B z ⊆ outer B x y := by
  obtain ⟨zx,zy⟩ := mem_inter.mp hz
  intro i hi
  exact mem_sdiff.mpr ⟨pencilOff B (mem_filter.mp zx).2 hi,
    (mem_sdiff.mp (pencilOff B (mem_filter.mp zy).2 hi)).2⟩

/- All incidences of the four common misses occur off both pencils. -/
include cap four in
theorem coreTotal :
    (∑ i ∈ outer B x y, (core B x y ∩ B i).card) +
      (∑ z ∈ core B x y, deficit B z) = 24 := by
  have eq := weightedIncidences (core B x y) (outer B x y) B (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at eq
  rw [← eq,← sum_add_distrib]
  have each (z : Pt) (hz : z ∈ core B x y) :
      ((outer B x y).filter fun i => z ∈ B i).card + deficit B z = 6 := by
    have e : ((outer B x y).filter fun i => z ∈ B i) = pencil B z := by
      ext i
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨coreOuter B x y z hz h,(mem_filter.mp h).2⟩⟩
    rw [e,deficit,Nat.add_sub_of_le (cap z)]
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,Nat.cast_id,core,four]
  decide


include size linear hx m in
theorem oneRegular (i : Ix) :
    ((reg B ∩ core B x y) ∩ B i).card ≤ 1 := by
  have xy : x ≠ y := by
    intro e
    subst y
    exact Large.selfNotMissed B x hx (mem_filter.mpr ⟨mem_univ _,m⟩)
  refine card_le_one.mpr ?_
  intro a ha b hb
  obtain ⟨ac,ai⟩ := mem_inter.mp ha
  obtain ⟨bc,bi⟩ := mem_inter.mp hb
  obtain ⟨ar,ac⟩ := mem_inter.mp ac
  obtain ⟨br,bc⟩ := mem_inter.mp bc
  obtain ⟨ax,ay⟩ := mem_inter.mp ac
  obtain ⟨bx,by'⟩ := mem_inter.mp bc
  by_contra ab
  have free := commonMiss B size linear a ar b br ab x y xy
    (mem_filter.mp ax).2 (mem_filter.mp bx).2 (mem_filter.mp ay).2 (mem_filter.mp by').2
  exact (card_ne_zero.mpr ⟨i,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ai⟩,
    mem_filter.mpr ⟨mem_univ _,bi⟩⟩⟩) free

/- If all four misses were regular, sharing x and y would force
   them to miss one another. This would require 24 distinct rows. -/
include size linear cap hx hy m four in
theorem corePositive : 1 ≤ ∑ z ∈ core B x y, deficit B z := by
  by_contra bad
  have regular : core B x y ⊆ reg B := by
    intro z hz
    have t := single_le_sum (f := deficit B) (fun _ _ => Nat.zero_le _) hz
    have := cap z
    have dz := lt_of_le_of_lt t (Nat.lt_of_not_ge bad)
    unfold deficit at dz
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have bound : ∑ i ∈ outer B x y, (core B x y ∩ B i).card ≤
      ∑ _i ∈ outer B x y, 1 := by
    refine sum_le_sum ?_
    intro i _
    simpa only [inter_eq_right.mpr regular] using oneRegular B size linear x hx y m i
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,outerSize B x hx y hy m] at bound
  have := coreTotal B cap x y four
  omega


include size linear hx hy spec in
theorem rareBoth (i : Ix) (out : i ∈ outer B x y)
    (zero : (core B x y ∩ B i).card = 0) : u ∈ B i ∧ v ∈ B i := by
  have xi : x ∉ B i := fun t => (mem_sdiff.mp (mem_sdiff.mp out).1).2
    (mem_filter.mpr ⟨mem_univ _,t⟩)
  have yi : y ∉ B i := fun t => (mem_sdiff.mp out).2 (mem_filter.mpr ⟨mem_univ _,t⟩)
  have avoid (z : Pt) (zc : z ∈ core B x y) (zi : z ∈ B i) : False :=
    (card_ne_zero.mpr ⟨z,mem_inter.mpr ⟨zc,zi⟩⟩) zero
  constructor
  · obtain ⟨z,hz⟩ := card_pos.mp (offPencil B size linear x hx i xi)
    obtain ⟨zx,zi⟩ := mem_inter.mp hz
    rw [spec.left,mem_insert,mem_insert] at zx
    rcases zx with eq | eq | zc
    · exact eq ▸ zi
    · exact (yi (eq ▸ zi)).elim
    exact (avoid z zc zi).elim
  obtain ⟨z,hz⟩ := card_pos.mp (offPencil B size linear y hy i yi)
  obtain ⟨zy,zi⟩ := mem_inter.mp hz
  rw [spec.right,mem_insert,mem_insert] at zy
  rcases zy with eq | eq | zc
  · exact eq ▸ zi
  · exact (xi (eq ▸ zi)).elim
  exact (avoid z zc zi).elim

include size linear hx hy spec in
theorem rareBound :
    ((rows B x y u v).filter fun i => (core B x y ∩ B i).card = 0).card ≤ 1 := by
  refine le_trans (card_le_card ?_) (dualLinear B linear u v spec.ne)
  intro i hi
  obtain ⟨hr,hz⟩ := mem_filter.mp hi
  obtain ⟨a,b⟩ := rareBoth B size linear x hx y hy u v spec i (mem_filter.mp hr).1 hz
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,mem_filter.mpr ⟨mem_univ _,b⟩⟩


/- A row contributes at least two when we count core points, membership
   among the retained rows, and the possible joint occurrence of u and v. -/
include size linear cap hx hy m four spec in
theorem rowCount :
    18 ≤ (rows B x y u v).card ∧
    17 + (∑ z ∈ core B x y, deficit B z) ≤ (rows B x y u v).card := by
  have per : ∑ _i ∈ outer B x y, 2 ≤ ∑ i ∈ outer B x y,
      ((core B x y ∩ B i).card + (if i ∈ rows B x y u v then 1 else 0) +
        if i ∈ pencil B u ∩ pencil B v then 1 else 0) := by
    refine sum_le_sum ?_
    intro i hi
    by_cases both : u ∈ B i ∧ v ∈ B i
    · have h : i ∈ pencil B u ∩ pencil B v := by simpa [pencil] using both
      rw [ite_eq_left h]
      by_cases e : (core B x y ∩ B i).card = 0
      · rw [ite_eq_left (show i ∈ rows B x y u v from mem_filter.mpr ⟨hi,.inl e⟩)]
        omega
      omega
    have nz : (core B x y ∩ B i).card ≠ 0 :=
      fun e => both (rareBoth B size linear x hx y hy u v spec i hi e)
    by_cases e : (core B x y ∩ B i).card = 1
    · rw [ite_eq_left (show i ∈ rows B x y u v from mem_filter.mpr ⟨hi,.inr ⟨e,both⟩⟩)]
      omega
    omega
  have sub : rows B x y u v ⊆ outer B x y := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,sum_ite_mem _ (rows B x y u v) (fun _ => 1),
    inter_eq_right.mpr sub,sum_ite_mem _ _ (fun _ => 1)] at per
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,outerSize B x hx y hy m] at per
  have joint := (card_le_card (inter_subset_right (s₁ := outer B x y))).trans
    (dualLinear B linear u v spec.ne)
  have t := coreTotal B cap x y four
  have nz := corePositive B size linear cap x hx y hy m four
  omega


variable (f : (∑ z ∈ core B x y, deficit B z) = 1)

/- When the total deficit is one the low point is unique. -/
include cap f in
theorem lowCore : ∃ t ∈ core B x y, deficit B t = 1 ∧
    (core B x y).erase t ⊆ reg B := by
  obtain ⟨t,tc,nonzero⟩ : ∃ t ∈ core B x y, deficit B t ≠ 0 := by
    by_contra! h
    have := sum_eq_zero h
    omega
  have total : deficit B t + (∑ z ∈ (core B x y).erase t, deficit B z) = 1 :=
    (add_sum_erase (core B x y) (deficit B) tc).trans f
  refine ⟨t,tc,by omega,?_⟩
  intro z hz
  have le : deficit B z ≤ ∑ w ∈ (core B x y).erase t, deficit B w :=
    single_le_sum (f:=deficit B) (fun _ _ => Nat.zero_le _) hz
  have dz : deficit B z = 0 := by omega
  have := cap z
  unfold deficit at dz
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

include size linear hx m in
theorem uniqueRegular (t : Pt) (regs : (core B x y).erase t ⊆ reg B) (i : Ix) :
    ((core B x y).erase t ∩ B i).card ≤ 1 :=
  (card_le_card (inter_subset_inter (subset_inter regs (erase_subset _ _)) Subset.rfl)).trans
    (oneRegular B size linear x hx y m i)

include size linear cap hx hy m four f in
theorem mixedRow (t : Pt) (tc : t ∈ core B x y) (regs : (core B x y).erase t ⊆ reg B) :
    ∃ a ∈ (core B x y).erase t, ¬missed B a t := by
  have excess : ∃ i ∈ outer B x y, 2 ≤ (core B x y ∩ B i).card := by
    by_contra no
    have b : ∑ i ∈ outer B x y, (core B x y ∩ B i).card ≤ ∑ _i ∈ outer B x y, 1 := by
      refine sum_le_sum fun i hi => ?_
      by_contra h
      exact no ⟨i,hi,by omega⟩
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,outerSize B x hx y hy m] at b
    have := coreTotal B cap x y four
    omega
  obtain ⟨i,_,hi⟩ := excess
  have ti : t ∈ B i := by
    by_contra no
    have sub : core B x y ∩ B i ⊆ (core B x y).erase t ∩ B i := by
      intro z hz
      obtain ⟨zc,zi⟩ := mem_inter.mp hz
      exact mem_inter.mpr ⟨mem_erase.mpr ⟨fun e => no (e ▸ zi),zc⟩,zi⟩
    have := (card_le_card sub).trans (uniqueRegular B size linear x hx y m t regs i)
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((core B x y ∩ B i).erase t).card by
    rw [card_erase_of_mem (mem_inter.mpr ⟨tc,ti⟩)]
    omega)
  obtain ⟨at',ha⟩ := mem_erase.mp ha
  obtain ⟨ac,ai⟩ := mem_inter.mp ha
  exact ⟨a,mem_erase.mpr ⟨at',ac⟩,card_ne_zero.mpr ⟨i,mem_inter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,ai⟩,mem_filter.mpr ⟨mem_univ _,ti⟩⟩⟩⟩


/- The low point must occur together with each regular core point.
   Otherwise a covered pair shares two further local misses, exceeding
   the deficit of the low point. -/
include size linear cap hx hy m four f in
theorem allPairs (t : Pt) (tc : t ∈ core B x y) (dt : deficit B t = 1)
    (regs : (core B x y).erase t ⊆ reg B) :
    ∀ b ∈ (core B x y).erase t, ¬missed B b t := by
  obtain ⟨a,ha,at'⟩ := mixedRow B size linear cap x hx y hy m four f t tc regs
  intro b hb bt
  have ab : a ≠ b := fun e => at' (e.symm ▸ bt)
  obtain ⟨ta,ac⟩ := mem_erase.mp ha
  have bc := (mem_erase.mp hb).2
  obtain ⟨ax,ay⟩ := mem_inter.mp ac
  obtain ⟨bx,by'⟩ := mem_inter.mp bc
  obtain ⟨tx,ty⟩ := mem_inter.mp tc
  have xy : x ≠ y := by
    intro e
    subst y
    exact Large.selfNotMissed B x hx (mem_filter.mpr ⟨mem_univ _,m⟩)
  have free := commonMiss B size linear a (regs ha) b (regs hb) ab x y xy
    (mem_filter.mp ax).2 (mem_filter.mp bx).2 (mem_filter.mp ay).2 (mem_filter.mp by').2
  have one := localCommon B size linear cap x hx a (mem_inter.mpr ⟨regs ha,ax⟩) t tx ta at'
  rw [dt] at one
  have ey : b = y := card_le_one.mp one b
    (mem_inter.mpr ⟨mem_inter.mpr ⟨bx,mem_filter.mpr ⟨mem_univ _,free⟩⟩,
      mem_filter.mpr ⟨mem_univ _,missSym B b t bt⟩⟩) y
    (mem_inter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,m⟩,
      mem_filter.mpr ⟨mem_univ _,missSym B y a (mem_filter.mp ay).2⟩⟩,
      mem_filter.mpr ⟨mem_univ _,missSym B y t (mem_filter.mp ty).2⟩⟩)
  exact Large.selfNotMissed B y hy (ey ▸ by')


include size linear cap hx hy m four f in
theorem rareExists (t : Pt) (tc : t ∈ core B x y) (dt : deficit B t = 1)
    (regs : (core B x y).erase t ⊆ reg B) :
    ∃ j ∈ outer B x y, (core B x y ∩ B j).card = 0 := by
  let A := (core B x y).erase t
  have n : A.card = 3 := by
    unfold A
    rw [card_erase_of_mem tc,core,four]
  have inc : 3 ≤ ∑ i ∈ pencil B t, (A ∩ B i).card := by
    have eq := weightedIncidences A (pencil B t) B (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at eq
    have lo : ∑ _a ∈ A, 1 ≤ ∑ a ∈ A, ((pencil B t).filter fun i => a ∈ B i).card := by
      refine sum_le_sum ?_
      intro a ha
      have h := allPairs B size linear cap x hx y hy m four f t tc dt regs a ha
      have e : ((pencil B t).filter fun i => a ∈ B i) = pencil B a ∩ pencil B t := by
        ext i
        simp [pencil,and_comm]
      rw [e]
      exact Nat.pos_of_ne_zero h
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,n,eq] at lo
    exact lo
  by_contra no
  have lo : ∑ i ∈ outer B x y, (1 + if i ∈ pencil B t then (A ∩ B i).card else 0)
      ≤ ∑ i ∈ outer B x y, (core B x y ∩ B i).card := by
    refine sum_le_sum ?_
    intro i hi
    split
    · next h =>
      have e : A ∩ B i = (core B x y ∩ B i).erase t := by
        ext a
        simp only [A,mem_inter,mem_erase,and_assoc]
      rw [e,card_erase_of_mem (mem_inter.mpr ⟨tc,(mem_filter.mp h).2⟩)]
      have := card_pos.mpr (show (core B x y ∩ B i).Nonempty from
        ⟨t,mem_inter.mpr ⟨tc,(mem_filter.mp h).2⟩⟩)
      omega
    exact Nat.pos_of_ne_zero (fun e => no ⟨i,hi,e⟩)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,outerSize B x hx y hy m,
    sum_ite_mem _ _ (fun i => (A ∩ B i).card),inter_eq_right.mpr (coreOuter B x y t tc)] at lo
  have := coreTotal B cap x y four
  omega

