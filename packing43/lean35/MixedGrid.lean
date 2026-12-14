import MixedDefs

/- Jasonodomjr2 with ChatGPT. Intersect the pencils in both orders.
   The single missing intersection supplies the two distinguished axes.
   Exceptional points on either axis share coordinate (0,0). -/
namespace Packing43.Mixed
open Finset

variable (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B)
    (m : missed B x y) (four : (neighborhood B x ∩ neighborhood B y).card = 4)

private theorem self (z : Pt) (hz : z ∈ reg B) : z ∉ neighborhood B z := by
  have d : (pencil B z).card = 6 := (mem_filter.mp hz).2
  simp [neighborhood,missed,d]

include hx hy size linear m four in
private theorem side : ∃ u : Pt, u ≠ x ∧ u ≠ y ∧ u ∉ core B x y ∧
    neighborhood B x = insert u (insert y (core B x y)) := by
  have out : y ∉ core B x y := fun h => self B y hy (mem_inter.mp h).2
  have sub : insert y (core B x y) ⊆ neighborhood B x :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,m⟩) inter_subset_left
  have d : (neighborhood B x \ insert y (core B x y)).card = 1 := by
    rw [card_sdiff_of_subset sub,card_insert_of_notMem out,sizeSix B size linear x hx]
    unfold core; omega
  obtain ⟨u,eq⟩ := card_eq_one.mp d
  have h : u ∈ neighborhood B x \ insert y (core B x y) := by rw [eq]; simp
  obtain ⟨hu,hn⟩ := mem_sdiff.mp h
  refine ⟨u,fun e => self B x hx (e ▸ hu), fun e => hn (mem_insert.mpr (.inl e)),
    fun c => hn (mem_insert.mpr (.inr c)),?_⟩
  rw [←singleton_union,←eq,sdiff_union_of_subset sub]

include hx hy size linear m four in
theorem specialPair : ∃ u v, Special B x y u v := by
  obtain ⟨u,ux,uy,un,sx⟩ := side B size linear x hx y hy m four
  have sy := side B size linear y hy x hx (missSym B x y m) (by rw [inter_comm]; exact four)
  rw [show core B y x = core B x y from inter_comm _ _] at sy
  obtain ⟨v,vy,vx,vn,sy⟩ := sy
  refine ⟨u,v,?_,ux,uy,vx,vy,un,vn,sx,sy⟩
  rintro rfl
  exact un (mem_inter.mpr ⟨by rw [sx]; simp, by rw [sy]; simp⟩)

include hx hy size linear m four in
private theorem gap : ∃ a ∈ pencil B x, ∃ d ∈ pencil B y, (B a ∩ B d).card = 0 := by
  have h := commonCross B size linear x hx y hy m
  by_contra! bad
  have z : pairMiss B (pencil B y) (pencil B x) = 0 := by
    refine sum_eq_zero fun d hd => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro a ha
    exact bad a (mem_filter.mp ha).1 d hd (by rw [inter_comm]; exact (mem_filter.mp ha).2)
  omega
private theorem noBoth (z w : Pt) (h : w ∈ neighborhood B z)
    {i : Ix} (zi : z ∈ B i) (wi : w ∈ B i) : False :=
  card_ne_zero.mpr ⟨i,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,zi⟩,
    mem_filter.mpr ⟨mem_univ _,wi⟩⟩⟩ (mem_filter.mp h).2

include size linear hy m in
private theorem gapPoint {a d : Ix} (ha : a ∈ pencil B x) (hd : d ∈ pencil B y)
    (empty : (B a ∩ B d).card = 0) (v : Pt)
    (right : neighborhood B y = insert v (insert x (core B x y))) : v ∈ B a := by
  have xa := (mem_filter.mp ha).2
  have q := offPencilExact B size linear y hy a
    (fun ya => noBoth B x y (mem_filter.mpr ⟨mem_univ _,m⟩) xa ya)
  have p : 0 < ((pencil B y).filter fun k => (B a ∩ B k).card = 0).card :=
    card_pos.mpr ⟨d,mem_filter.mpr ⟨hd,empty⟩⟩
  by_contra h
  have sub : neighborhood B y ∩ B a ⊆ {x} := by
    intro z hz
    obtain ⟨zy,za⟩ := mem_inter.mp hz
    rw [right,mem_insert,mem_insert] at zy
    rcases zy with rfl | rfl | hc
    · contradiction
    · simp
    · exact (noBoth B x z (mem_inter.mp hc).1 xa za).elim
  have b := card_le_card sub
  rw [card_singleton] at b
  omega

private structure Axis (B : Blocks) (x y u v : Pt) (a : Ix) where
  pos : Pt → Fin 6
  idx : Fin 6 → Ix
  code : idx 0 = a
  center : ∀ j, x ∈ B (idx j)
  u0 : pos u = 0
  v0 : pos v = 0
  land : ∀ z, z ≠ y → z ∉ core B x y → z ≠ u → z ∈ B (idx (pos z))

include hx in
private theorem makeAxis {a : Ix} (ha : a ∈ pencil B x)
    (u v : Pt) (va : v ∈ B a)
    (left : neighborhood B x = insert u (insert y (core B x y))) :
    Nonempty (Axis B x y u v a) := by
  let e := equivFinOfCardEq (show (pencil B x).card = 6 from (mem_filter.mp hx).2)
  let k := e.trans (Equiv.swap (e ⟨a,ha⟩) 0)
  have ko : k ⟨a,ha⟩ = 0 := by simp [k]
  let f (z : Pt) := (pencil B x ∩ pencil B z)
  let r (z : Pt) : ↥(pencil B x) := if z = v then ⟨a,ha⟩ else
    if h : (f z).Nonempty then ⟨h.choose,(mem_inter.mp h.choose_spec).1⟩ else ⟨a,ha⟩
  have ru : r u = ⟨a,ha⟩ := by
    have unm : u ∈ neighborhood B x := by rw [left]; simp
    have none : ¬ (f u).Nonempty := fun hu => card_ne_zero.mpr hu (mem_filter.mp unm).2
    simp [r,none]
  refine ⟨⟨fun z => k (r z),fun j => (k.symm j).val,?_,
    fun j => (mem_filter.mp (k.symm j).property).2,by rw [ru,ko],by simp [r,ko],?_⟩⟩
  · exact congrArg Subtype.val (k.symm_apply_eq.mpr ko.symm)
  intro z zy zn zu
  rw [Equiv.symm_apply_apply]
  by_cases zv : z = v
  · simpa [r,zv] using va
  have nz : (f z).Nonempty := by
    apply card_ne_zero.mp
    intro eq
    have h : z ∈ neighborhood B x := mem_filter.mpr ⟨mem_univ _,eq⟩
    simp [left,zu,zy,zn] at h
  simp only [r,zv,ite_false,dite_eq_left nz]
  exact (mem_filter.mp (mem_inter.mp nz.choose_spec).2).2

variable {u v : Pt} (spec : Special B x y u v)

private theorem outside {i : Ix} (hi : i ∈ rows B x y u v) : x ∉ B i ∧ y ∉ B i := by
  obtain ⟨io,iy⟩ := mem_sdiff.mp (mem_filter.mp hi).1
  exact ⟨fun h => (mem_sdiff.mp io).2 (mem_filter.mpr ⟨mem_univ _,h⟩),
    fun h => iy (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

private theorem inside {i : Ix} {z : Pt} (hz : z ∈ cells B x y u i) :
    z ∈ B i ∧ z ∉ core B x y := by
  unfold cells at hz
  split at hz
  · rename_i r
    have m := (mem_erase.mp hz).2
    exact ⟨m,fun hc => card_ne_zero.mpr ⟨z,mem_inter.mpr ⟨hc,m⟩⟩ r⟩
  · exact mem_sdiff.mp hz

include size linear hx hy spec in
theorem bothMem {i : Ix} (hi : i ∈ rows B x y u v)
    (e : (core B x y ∩ B i).card = 0) : u ∈ B i ∧ v ∈ B i := by
  have out := outside B x y hi
  have absent (z : Pt) (hz : z ∈ B i) (cm : z ∈ core B x y) : False :=
    card_ne_zero.mpr ⟨z,mem_inter.mpr ⟨cm,hz⟩⟩ e
  constructor
  · obtain ⟨z,hz⟩ := card_pos.mp (offPencil B size linear x hx i out.1)
    obtain ⟨zx,zi⟩ := mem_inter.mp hz
    rw [spec.left,mem_insert,mem_insert] at zx
    rcases zx with rfl | rfl | h
    · exact zi
    · exact (out.2 zi).elim
    · exact (absent z zi h).elim
  · obtain ⟨z,hz⟩ := card_pos.mp (offPencil B size linear y hy i out.2)
    obtain ⟨zy,zi⟩ := mem_inter.mp hz
    rw [spec.right,mem_insert,mem_insert] at zy
    rcases zy with rfl | rfl | h
    · exact zi
    · exact (out.1 zi).elim
    · exact (absent z zi h).elim

include size linear hx hy spec in
theorem cellsCard {i : Ix} (hi : i ∈ rows B x y u v) : (cells B x y u i).card = 6 := by
  unfold cells
  split
  · rename_i h
    rw [card_erase_of_mem (bothMem B size linear x hx y hy spec hi h).1,size]
  · rename_i h
    have eq := ((mem_filter.mp hi).2.resolve_left h).1
    rw [inter_comm] at eq
    have count := card_sdiff_add_card_inter (B i) (core B x y)
    rw [eq,size] at count
    omega

private theorem cover {S : Finset Pt} (f : Pt → Fin 6) (six : S.card = 6)
    (inj : ∀ z ∈ S, ∀ w ∈ S, f z = f w → z = w)
    (j : Fin 6) : (S.filter fun z => f z = j).card = 1 := by
  have fi : Set.InjOn f ↑S := fun z hz w hw => inj z hz w hw
  have all : S.image f = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn fi,card_fin,six])
  obtain ⟨z,hz,eq⟩ := mem_image.mp (show j ∈ S.image f by rw [all]; simp)
  refine le_antisymm (card_le_one.mpr ?_) (card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,eq⟩⟩)
  intro w hw v hv
  exact inj _ (mem_filter.mp hw).1 _ (mem_filter.mp hv).1
    ((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm)

include linear in
private theorem tie {i j : Ix} {z w : Pt} (ne : i ≠ j)
    (zi : z ∈ B i) (zj : z ∈ B j) (wi : w ∈ B i) (wj : w ∈ B j) : z = w :=
  card_le_one.mp (linear i j ne) _ (mem_inter.mpr ⟨zi,zj⟩) _ (mem_inter.mpr ⟨wi,wj⟩)

include size linear hx hy m four spec in
theorem gridExists : Nonempty (Grid B x y u v) := by
  obtain ⟨a,ha,d,hd,ad⟩ := gap B size linear x hx y hy m four
  have va := gapPoint B size linear x y hy m ha hd ad v spec.right
  have ud := gapPoint B size linear y x hx (missSym B x y m) hd ha
    (by rw [inter_comm]; exact ad) u (by rw [show core B y x = core B x y from inter_comm _ _]; exact spec.left)
  obtain ⟨A⟩ := makeAxis B x hx y ha u v va spec.left
  obtain ⟨D⟩ := makeAxis B y hy x hd v u ud
    (by rw [show core B y x = core B x y from inter_comm _ _]; exact spec.right)
  have landA {i : Ix} (hi : i ∈ rows B x y u v) {z : Pt} (hz : z ∈ cells B x y u i)
      (n : z ≠ u) : z ∈ B (A.idx (A.pos z)) :=
    A.land z (fun e => (outside B x y hi).2 (e ▸ (inside B x y hz).1)) (inside B x y hz).2 n
  have landD {i : Ix} (hi : i ∈ rows B x y u v) {z : Pt} (hz : z ∈ cells B x y u i)
      (n : z ≠ v) : z ∈ B (D.idx (D.pos z)) :=
    D.land z (fun e => (outside B x y hi).1 (e ▸ (inside B x y hz).1))
      (by rw [show core B y x = core B x y from inter_comm _ _]; exact (inside B x y hz).2) n
  have first {i : Ix} (hi : i ∈ rows B x y u v) {z : Pt} (hz : z ∈ cells B x y u i)
      (nz : z ≠ u) {w : Pt} (hw : w ∈ cells B x y u i) (nw : w ≠ u)
      (e : A.pos z = A.pos w) : z = w :=
    tie B linear (i:=i) (j:=A.idx (A.pos z)) (fun eq => (outside B x y hi).1 (eq.symm ▸ A.center _))
      (inside B x y hz).1 (landA hi hz nz) (inside B x y hw).1 (by rw [e]; exact landA hi hw nw)
  have second {i : Ix} (hi : i ∈ rows B x y u v) {z : Pt} (hz : z ∈ cells B x y u i)
      (nz : z ≠ v) {w : Pt} (hw : w ∈ cells B x y u i) (nw : w ≠ v)
      (e : D.pos z = D.pos w) : z = w :=
    tie B linear (i:=i) (j:=D.idx (D.pos z)) (fun eq => (outside B x y hi).2 (eq.symm ▸ D.center _))
      (inside B x y hz).1 (landD hi hz nz) (inside B x y hw).1 (by rw [e]; exact landD hi hw nw)
  have hole {i : Ix} (hi : i ∈ rows B x y u v) {z : Pt} (hz : z ∈ cells B x y u i) :
      (A.pos z,D.pos z) = (0,0) ↔ z = u ∨ z = v := by
    constructor
    · intro eq
      by_contra! n
      have la := landA hi hz n.1
      have ld := landD hi hz n.2
      rw [show A.pos z = 0 from congrArg Prod.fst eq,A.code] at la
      rw [show D.pos z = 0 from congrArg Prod.snd eq,D.code] at ld
      exact card_ne_zero.mpr ⟨z,mem_inter.mpr ⟨la,ld⟩⟩ ad
    · rintro (rfl | rfl)
      · rw [A.u0,D.v0]
      · rw [A.v0,D.u0]
  refine ⟨⟨fun z => (A.pos z,D.pos z),spec,fun _ => bothMem B size linear x hx y hy spec,
    fun _ hi _ hz => hole hi hz,?_,fun _ hi _ hz nz _ _ hw nw _ => first hi hz nz hw nw,
    fun _ hi _ hz _ nz _ hw _ nw => second hi hz nz hw nw,?_,?_⟩⟩
  · intro i hi z hz j hj w hw e n
    have nz := mt (hole hi hz).mpr n
    have nw := mt (hole hj hw).mpr (fun eq => n (e.trans eq))
    have dif : A.idx (A.pos z) ≠ D.idx (D.pos z) := by
      intro eq
      exact noBoth B x y (mem_filter.mpr ⟨mem_univ _,m⟩) (A.center (A.pos z))
        (by rw [eq]; exact D.center _)
    apply tie B linear dif (landA hi hz (fun h => nz (.inl h))) (landD hi hz (fun h => nz (.inr h)))
    · rw [show A.pos z = A.pos w from congrArg Prod.fst e]
      exact landA hj hw (fun h => nw (.inl h))
    · rw [show D.pos z = D.pos w from congrArg Prod.snd e]
      exact landD hj hw (fun h => nw (.inr h))
  · intro i hi uo
    exact cover A.pos (cellsCard B size linear x hx y hy spec hi) fun z hz w hw =>
      first hi hz (fun e => uo (e ▸ hz)) hw (fun e => uo (e ▸ hw))
  intro i hi vo
  refine cover D.pos (cellsCard B size linear x hx y hy spec hi) ?_
  have never (z : Pt) (hz : z ∈ cells B x y u i) (nz : z ≠ v)
      (hv : v ∈ cells B x y u i) (eq : D.pos z = D.pos v) : False := by
    have r := vo.resolve_left (fun n => n hv)
    have ui := (bothMem B size linear x hx y hy spec hi r).1
    have dz := landD hi hz nz
    rw [eq,D.u0,D.code] at dz
    have n : i ≠ d := fun e => (outside B x y hi).2 (e.symm ▸ (mem_filter.mp hd).2)
    have zu := tie B linear n (inside B x y hz).1 dz ui ud
    simp [cells,r,zu] at hz
  intro z hz w hw eq
  by_cases zv : z = v
  · subst z
    exact by_contra fun n => never w hw (Ne.symm n) hz eq.symm
  by_cases wv : w = v
  · subst w
    exact (never z hz zv hw eq).elim
  exact second hi hz zv hw wv eq

include size linear hx hy m four in
theorem paired : ∃ u v, Nonempty (Grid B x y u v) := by
  obtain ⟨u,v,spec⟩ := specialPair B size linear x hx y hy m four
  exact ⟨u,v,gridExists B size linear x hx y hy m four spec⟩
end Packing43.Mixed
#print axioms Packing43.Mixed.paired
