import FourSearch

/- Jasonodomjr2 with ChatGPT.
   Four common missed points force a missing row whose cells sharply
   restrict the other rows of the normalized array. -/
namespace Packing43.FourGeometry
open Finset Normal Seeds

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ y, (pencil B y).card ≤ 6)
  (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B)
  (m : missed B x y)
  (four : (neighborhood B x ∩ neighborhood B y).card = 4)

include size linear hx hy m four in
theorem missingRow :
    ∃ b ∈ pencil B y, b ∉ kept B x ∧ (pencil B y).erase b = cls B (kept B x) y ∧
      (neighborhood B x ∩ B b).card = 2 := by
  have one : ∑ i ∈ pencil B y, j B x i = 1 := by
    have e : ∑ i ∈ pencil B y, j B x i = pairMiss B (pencil B y) (pencil B x) :=
      sum_congr rfl fun i hi => jCount B size linear x hx i (pencilOff B m hi)
    have c := commonCross B size linear x hx y hy m
    omega
  have someRow : ∃ b ∈ pencil B y, j B x b ≠ 0 := by
    by_contra none
    push Not at none
    have z := sum_eq_zero none
    omega
  obtain ⟨b,hb,pos⟩ := someRow
  have eq := add_sum_erase (pencil B y) (j B x) hb
  have sum0 : ∑ i ∈ (pencil B y).erase b, j B x i = 0 := by omega
  have big : (neighborhood B x ∩ B b).card = 2 := by
    have n : j B x b = 1 := by omega
    unfold j at n
    omega
  have out : b ∉ kept B x := fun h => pos (mem_filter.mp h).2
  refine ⟨b,hb,out,?_,big⟩
  ext i
  constructor
  · intro hi
    have zero : j B x i = 0 := Nat.eq_zero_of_le_zero (by
      rw [←sum0]
      exact single_le_sum (f:= j B x) (fun _ _ => Nat.zero_le _) hi)
    have ip := (mem_erase.mp hi).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨pencilOff B m ip,zero⟩,(mem_filter.mp ip).2⟩
  · intro hi
    obtain ⟨keptI,yi⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨fun e => out (e ▸ keptI),mem_filter.mpr ⟨mem_univ _,yi⟩⟩


variable (S : Finset Ix) (a : Table) (col : Pt → Fin 7) (lab : Pt → Cell)
  (enc : Encoding B S x y col a lab)
  (width : ∀ c : Fin 7, (univ.filter fun z => z ≠ x ∧ col z = c).card = 6)
  (covered : ∀ z : Pt, z ≠ x → col z ≠ Fin.last 6 → ∃ i ∈ pencil B x, z ∈ B i)

include size linear hx m enc width covered in
theorem firstColumn (z : Pt) (zx : z ≠ x) :
    (lab z).1 = 0 ↔ z ∈ neighborhood B x := by
  have sx : x ∉ neighborhood B x := by
    have h : (pencil B x).card = 6 := (mem_filter.mp hx).2
    simp [neighborhood,missed,h]
  have sub : neighborhood B x ⊆ (univ.filter fun z => z ≠ x ∧ col z = Fin.last 6) := by
    intro u hu
    have ux : u ≠ x := fun e => sx (e ▸ hu)
    refine mem_filter.mpr ⟨mem_univ _,ux,?_⟩
    by_contra bad
    obtain ⟨i,hi,ui⟩ := covered u ux bad
    exact (card_ne_zero.mpr
      ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,ui⟩⟩⟩) (mem_filter.mp hu).2
  have eq := eq_of_subset_of_card_le sub (by rw [width,sizeSix B size linear x hx])
  have ym : y ∈ neighborhood B x := mem_filter.mpr ⟨mem_univ _,m⟩
  obtain ⟨yx,yl⟩ := (mem_filter.mp (sub ym)).2
  obtain ⟨e,cols⟩ := enc.colEq
  have last : e (Fin.last 6) = 0 := by rw [←yl,←cols y yx,enc.marked]
  rw [cols z zx,←last,eq,mem_filter]
  exact ⟨fun h => ⟨mem_univ _,zx,e.injective h⟩,fun h => congrArg e h.2.2⟩

theorem withoutX {i : Ix} (hi : i ∈ off B x) (z : Pt) (hz : z ∈ B i) :
    z ∈ univ.erase x :=
  mem_erase.mpr ⟨fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,e ▸ hz⟩),mem_univ _⟩

include size linear hx m enc width covered in
theorem twoFirst (b : Ix) (bo : b ∈ off B x) (count : (neighborhood B x ∩ B b).card = 2) :
    (((B b).image lab).filter fun u => u.1 = 0).card = 2 := by
  have eq : ((B b).image lab).filter (fun u => u.1 = 0) =
      (neighborhood B x ∩ B b).image lab := by
    rw [filter_image]
    congr 1
    ext z
    rw [mem_filter,mem_inter]
    conv_rhs => rw [and_comm]
    exact and_congr_right fun hz => firstColumn B size linear x hx y m S a col lab
      enc width covered z (mem_erase.mp (withoutX B x bo z hz)).1
  rw [eq,card_image_of_injOn]
  · exact count
  · apply enc.inj.mono
    exact fun z hz => withoutX B x bo z (mem_inter.mp hz).2


include linear enc in
theorem otherCells (sub : S ⊆ off B x) (b : Ix) (bo : b ∈ off B x)
    (bs : b ∉ S) (by' : y ∈ B b) (j : Fin 6) (v : Fin 6)
    (mem : (j.succ,v) ∈ (B b).image lab) : v = 0 := by
  by_contra nz
  obtain ⟨i,hi,eq⟩ := enc.norm.labels v (.inl nz)
  have im := hi
  rw [enc.marks] at im
  obtain ⟨hs,yi⟩ := mem_filter.mp im
  have unique := imageLinear B linear S x y col a lab enc b bo i (sub hs)
    (fun e => bs (e ▸ hs))
  have marked : (0,0) ∈ (B b).image lab ∩ (B i).image lab := by
    rw [←enc.marked]
    exact mem_inter.mpr ⟨mem_image_of_mem _ by',mem_image_of_mem _ yi⟩
  have also : (j.succ,v) ∈ (B b).image lab ∩ (B i).image lab := by
    refine mem_inter.mpr ⟨mem,?_⟩
    rw [enc.rows i hs,mem_graph_iff]
    exact (enc.norm.constant i hi j).trans eq
  have eq : j.succ = 0 := congrArg Prod.fst (card_le_one.mp unique _ also _ marked)
  exact (Fin.succ_ne_zero j) eq


include size linear hx m enc width covered in
theorem missingCells (sub : S ⊆ off B x) (b : Ix) (bo : b ∈ off B x)
    (bs : b ∉ S) (by' : y ∈ B b) (count : (neighborhood B x ∩ B b).card = 2) :
    ∃ α v : Fin 6, v ≠ 0 ∧ (0,v) ∈ (B b).image lab ∧
      ∀ j ∈ univ.erase α, (j.succ,0) ∈ (B b).image lab := by
  let E := (B b).image lab
  let F := E.filter fun u => u.1 = 0
  let Z := univ.filter fun j : Fin 6 => (j.succ,0) ∈ E
  have ec : E.card = 7 := by
    unfold E
    rw [card_image_of_injOn (enc.inj.mono (show ↑(B b) ⊆ (↑(univ.erase x) : Set Pt)
        from fun z hz => withoutX B x bo z hz)),size]
  have fc : F.card = 2 := twoFirst B size linear x hx y m S a col lab enc width covered b bo count
  have subE : E ⊆ F ∪ Z.image (fun j => (j.succ,0)) := by
    rintro ⟨c,v⟩
    refine Fin.cases ?_ (fun j => ?_) c
    · intro h
      exact mem_union_left _ (mem_filter.mpr ⟨h,rfl⟩)
    · intro h
      have vz := otherCells B linear x y S a col lab enc sub b bo bs by' j v h
      subst v
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
  have zc : 5 ≤ Z.card := by
    have bd := (card_le_card subE).trans (card_union_le _ _)
    have im : (Z.image (fun j => (j.succ,(0 : Fin 6)))).card ≤ Z.card := card_image_le
    omega
  have pick : ∃ α : Fin 6, univ.erase α ⊆ Z := by
    by_cases full : univ ⊆ Z
    · exact ⟨0,(erase_subset _ _).trans full⟩
    · obtain ⟨α,ha,hz⟩ := not_subset.mp full
      have us : Z ⊆ univ.erase α := subset_erase.mpr ⟨subset_univ _,hz⟩
      exact ⟨α,(eq_of_subset_of_card_le us (by
        rw [card_erase_of_mem ha,card_fin]; omega)).symm.subset⟩
  obtain ⟨α,ha⟩ := pick
  obtain ⟨⟨c,v⟩,hf,hne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({(0,0)} : Finset Cell).card < F.card by rw [fc,card_singleton]; decide)
  obtain ⟨hv,he⟩ := mem_filter.mp hf
  change c = 0 at he
  subst c
  exact ⟨α,v,fun e => hne (mem_singleton.mpr (by rw [e])),hv,fun _ hj => (mem_filter.mp (ha hj)).2⟩


include size linear hx m enc width covered in
theorem restriction (sub : S ⊆ off B x) (b : Ix) (bo : b ∈ off B x)
    (bs : b ∉ S) (by' : y ∈ B b) (count : (neighborhood B x ∩ B b).card = 2) :
    ∃ α v : Fin 6, v ≠ 0 ∧
      ∀ i ∈ S \ markSet a S, (if a i 0 = v then 1 else 0) +
        ((univ.erase α).filter fun j => tail (a i) j = 0).card ≤ 1 := by
  obtain ⟨α,v,nz,hv,hz⟩ := missingCells B size linear x hx y m S a col lab enc width covered
    sub b bo bs by' count
  refine ⟨α,v,nz,?_⟩
  intro i hi
  have hs := (mem_sdiff.mp hi).1
  have uniq := imageLinear B linear S x y col a lab enc i (sub hs) b bo
    (fun eq => bs (eq ▸ hs))
  rw [enc.rows i hs] at uniq
  let M := (univ.erase α).filter fun j => tail (a i) j = 0
  let f := fun j : Fin 6 => (j.succ,(0 : Fin 6))
  have subI : M.image f ⊆ graph (a i) ∩ (B b).image lab := by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
    obtain ⟨ha,he⟩ := mem_filter.mp hj
    exact mem_inter.mpr ⟨mem_graph_iff.mpr he,hz j ha⟩
  have im : (M.image f).card = M.card := by
    apply card_image_of_injective
    exact fun _ _ eq => Fin.succ_injective 6 (congrArg Prod.fst eq)
  by_cases e : a i 0 = v
  · have nov : (0,v) ∉ M.image f := by
      intro hv
      obtain ⟨j,_,he⟩ := mem_image.mp hv
      exact Fin.succ_ne_zero j (congrArg Prod.fst he)
    have add := insert_subset (mem_inter.mpr ⟨mem_graph_iff.mpr e,hv⟩) subI
    have bd := (card_le_card add).trans uniq
    rw [card_insert_of_notMem nov,im] at bd
    rw [ite_eq_left e,add_comm]
    exact bd
  · rw [ite_eq_right e,zero_add]
    exact le_trans im.ge ((card_le_card subI).trans uniq)


theorem fewExtras (norm : Normalized a S) (five : (markSet a S).card = 5)
    (α v : Fin 6) (nz : v ≠ 0)
    (lim : ∀ i ∈ S \ markSet a S, (if a i 0 = v then 1 else 0) +
      ((univ.erase α).filter fun j => tail (a i) j = 0).card ≤ 1) :
    S.card ≤ (permutations a S).card + 9 ∧
      leave a S ≤ leave a (S \ markSet a S) + 8 := by
  let O := S \ markSet a S
  let R := O.filter fun i => tail (a i) α = 0 ∧ a i 0 ≠ v
  let V := (univ.erase (0 : Fin 6)).erase v
  have occ : R.image (fun i => a i 0) ⊆ V := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨hi,_,ne⟩ := mem_filter.mp hi
    refine mem_erase.mpr ⟨ne,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
    exact fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,e⟩)
  have inj : Set.InjOn (fun i => a i 0) ↑R := by
    intro i hi k hk same
    obtain ⟨io,iz,_⟩ := mem_filter.mp hi
    obtain ⟨ko,kz,_⟩ := mem_filter.mp hk
    exact groupDistinct norm (mem_sdiff.mp io).1 (mem_sdiff.mp ko).1 same α (iz.trans kz.symm)
  have small : R.card ≤ 4 := by
    have h := card_le_card occ
    rw [card_image_of_injOn inj] at h
    unfold V at h
    rw [card_erase_of_mem (mem_erase.mpr ⟨nz,mem_univ _⟩),card_erase_of_mem (mem_univ _),
      card_fin] at h
    exact h
  have price (i : Ix) (hi : i ∈ O) : excess (tail (a i)) ≤ if i ∈ R then 1 else 0 := by
    have h := lim i hi
    rw [filter_erase] at h
    unfold excess zeroes
    by_cases q : tail (a i) α = 0
    · rw [card_erase_of_mem (show α ∈ univ.filter (fun j => tail (a i) j = 0) from mem_filter.mpr ⟨mem_univ _,q⟩)] at h
      by_cases e : a i 0 = v
      · rw [ite_eq_left e] at h
        split <;> omega
      · rw [ite_eq_left (show i ∈ R from mem_filter.mpr ⟨hi,q,e⟩)]
        omega
    · rw [erase_eq_of_notMem (show α ∉ univ.filter (fun j => tail (a i) j = 0) from
          fun m => q (mem_filter.mp m).2)] at h
      split <;> omega
  have sub : O \ R ⊆ permutations a S := by
    intro i hi
    obtain ⟨io,ir⟩ := mem_sdiff.mp hi
    refine mem_filter.mpr ⟨io,?_⟩
    by_contra bad
    have validI : valid true (tail (a i)) := by
      intro c d eq
      exact (norm.distinct i io c d eq).imp_right fun h => ⟨h.1,rfl⟩
    have hi := price i io
    rw [ite_eq_right ir] at hi
    unfold excess at hi
    have := zeroesTwo validI bad
    omega
  have oc : O.card = S.card - 5 := by
    unfold O
    rw [card_sdiff_of_subset (show markSet a S ⊆ S from filter_subset _ _),five]
  have ro : R ⊆ O := filter_subset _ _
  have cp := card_le_card sub
  rw [card_sdiff_of_subset ro] at cp
  have tailSum := sum_le_sum price
  rw [←card_filter,filter_mem_eq_inter,inter_eq_right.mpr ro] at tailSum
  rw [outsideCost a S norm]
  refine ⟨by omega,?_⟩
  change leave a O + 2 * (∑ i ∈ O, excess (tail (a i))) ≤ leave a O + 8
  omega



include size in
theorem trimOrdinary (O : Finset Ix) (large : 16 ≤ O.card)
    (bound : edges2 B O + 48 ≤ 4 * O.card) :
    ∃ R ⊆ O, R.card = 16 ∧ edges2 B R ≤ 16 := by
  induction O using Finset.strongInductionOn with
  | _ O ih =>
    by_cases e : O.card = 16
    · exact ⟨O,Subset.rfl,e,by omega⟩
    obtain ⟨V,vo,sz,ev⟩ := edges2_step B size O (4*O.card - 52)
      (by omega) (by omega) (by omega)
    obtain ⟨R,rv,c,d⟩ := ih V (Finset.ssubset_iff_subset_ne.mpr ⟨vo,by
      intro eq; rw [eq] at sz; omega⟩) (by omega) (by omega)
    exact ⟨R,rv.trans vo,c,d⟩

include size linear hx hy m four in
theorem weightDifference : h B y ≤ h B x + 1 + defect B := by
  let X := neighborhood B x
  let Y := neighborhood B y
  let W := X ∩ Y
  have ay : x ∈ Y := mem_filter.mpr ⟨mem_univ _,missSym B x y m⟩
  have nx : x ∉ X := by
    have six : (pencil B x).card = 6 := (mem_filter.mp hx).2
    simp [X,neighborhood,missed,six]
  have s : W ⊆ Y := inter_subset_right
  have yp : x ∈ Y \ W := mem_sdiff.mpr ⟨ay,fun w => nx (mem_inter.mp w).1⟩
  have card : ((Y \ W).erase x).card = 1 := by
    have wc : W.card = 4 := four
    have yc : Y.card = 6 := sizeSix B size linear y hy
    rw [card_erase_of_mem yp,card_sdiff_of_subset s,wc,yc]
  obtain ⟨z,hz⟩ := card_eq_one.mp card
  have dx : deficit B x = 0 := by rw [deficit,(mem_filter.mp hx).2]
  have dz : deficit B z ≤ 1 + defect B := by
    have d : (deficit B z).choose 2 ≤ defect B :=
      single_le_sum (f:=fun t => (deficit B t).choose 2) (fun _ _ => Nat.zero_le _) (mem_univ z)
    have le : ∀ k : Fin 7, k.val ≤ 1 + k.val.choose 2 := by decide
    have bound : deficit B z ≤ 6 := Nat.sub_le _ _
    exact (le ⟨_,Nat.lt_succ_of_le bound⟩).trans (Nat.add_le_add_left d 1)
  have eq := sum_erase_add (Y \ W) (deficit B) yp
  rw [hz,sum_singleton,dx] at eq
  have add := sum_sdiff (f:=deficit B) s
  have low : W.sum (deficit B) ≤ X.sum (deficit B) := sum_le_sum_of_subset inter_subset_left
  change Y.sum (deficit B) ≤ X.sum (deficit B) + 1 + defect B
  rw [←add,←eq,add_zero,add_comm (deficit B z),Nat.add_assoc _ 1]
  exact Nat.add_le_add low dz


include size linear cap hx hy m four in
theorem chooseRows (b : Ix) (bp : b ∈ pencil B y)
    (eq : (pencil B y).erase b = cls B (kept B x) y)
    (n : 21 ≤ (kept B x).card ∨ (h B x = 2 ∧ h B y = 2)) :
    ∃ S ⊆ kept B x, (pencil B y).erase b ⊆ S ∧
      ((S.card = 21 ∧ edges2 B (S \ cls B S y) ≤ 16) ∨
       (S.card = 20 ∧ edges2 B (S \ cls B S y) ≤ 10)) := by
  let K := kept B x
  let C := cls B K y
  let O := K \ C
  have five : C.card = 5 := by
    unfold C K
    rw [←eq,card_erase_of_mem bp,(mem_filter.mp hy).2]
  have sub : C ⊆ K := filter_subset _ _
  have kc : K.card = 18 + h B x + delta B x := keptCard B size linear cap x hx
  have oc : O.card + 5 = K.card := by
    rw [←five]; exact card_sdiff_add_card_eq_card sub
  have exterior : O ⊆ off B x \ pencil B y := by
    intro i hi
    obtain ⟨ik,ic⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(mem_filter.mp ik).1,fun ip =>
      ic (mem_filter.mpr ⟨ik,(mem_filter.mp ip).2⟩)⟩
  have e := exteriorCost B size linear cap x hx y hy m
  have upper := edges2Mono B exterior
  have trim : ∃ R ⊆ O, (R.card = 16 ∧ edges2 B R ≤ 16) ∨
      (R.card = 15 ∧ edges2 B R ≤ 10) := by
    rcases n with many|⟨two,other⟩
    · change 21 ≤ K.card at many
      have dif := weightDifference B size linear x hx y hy m four
      obtain ⟨R,sub,bd⟩ := trimOrdinary B size O (by omega) (by omega)
      exact ⟨R,sub,.inl bd⟩
    · obtain ⟨R,r,c⟩ := exists_subset_card_eq (show 15 ≤ O.card by omega)
      exact ⟨R,r,.inr ⟨c,(edges2Mono B r).trans (by omega)⟩⟩
  obtain ⟨R,ro,route⟩ := trim
  have rs : R ⊆ K := ro.trans sdiff_subset
  have rc : Disjoint C R := disjoint_left.mpr fun _ ic ir => (mem_sdiff.mp (ro ir)).2 ic
  have cs : cls B (C ∪ R) y = C := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨h,iy⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨union_subset sub rs h,iy⟩
    · intro i hi
      exact mem_filter.mpr ⟨mem_union_left _ hi,(mem_filter.mp hi).2⟩
  have rem : (C ∪ R) \ C = R := by
    ext i
    rw [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,disjoint_left.mp rc.symm h⟩⟩
  refine ⟨C ∪ R,union_subset sub rs,?_,?_⟩
  · rw [eq]
    exact subset_union_left
  · rw [cs,rem,card_union_of_disjoint rc,five]
    omega

include enc in
theorem leaveRows {T : Finset Ix} (sub : T ⊆ S) :
    leave a T = edges2 B T := by
  refine sum_congr rfl fun i hi => ?_
  congr 1
  refine filter_congr fun k hk => ?_
  rw [enc.overlap i (sub hi) k (sub hk)]

end Packing43.FourGeometry

namespace Packing43
open Finset Normal FourGeometry

theorem M4 (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
    (cap : ∀ y, (pencil B y).card ≤ 6) (test : FourSearch)
    (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B)
    (m : missed B x y) (four : (neighborhood B x ∩ neighborhood B y).card = 4)
    (n : 21 ≤ (kept B x).card ∨ (h B x = 2 ∧ h B y = 2)) : False := by
  obtain ⟨b,bp,bk,eq,count⟩ := missingRow B size linear x hx y hy m four
  obtain ⟨S,sk,sub,budget⟩ := chooseRows B size linear cap x hx y hy m four b bp eq n
  have bs : b ∉ S := fun mem => bk (sk mem)
  have cs : (pencil B y).erase b = cls B S y := by
    apply Subset.antisymm
    · intro i hi
      exact mem_filter.mpr ⟨sub hi,(mem_filter.mp (mem_erase.mp hi).2).2⟩
    · intro i hi
      obtain ⟨is,iy⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨fun e => bs (e ▸ is),mem_filter.mpr ⟨mem_univ _,iy⟩⟩
  have five : (cls B S y).card = 5 := by
    rw [←cs,card_erase_of_mem bp,(mem_filter.mp hy).2]
  obtain ⟨avoid,col,width,cover,covered,_⟩ := columnsAtKept B size linear x hx
  obtain ⟨a,lab,enc⟩ := canEncode B linear S x y col (fun i hi => avoid i (sk hi))
    width (fun i hi => cover i (sk hi)) (.inr five)
  have marks := congrArg Finset.card enc.marks |>.trans five
  have so : S ⊆ off B x := sk.trans (filter_subset _ _)
  obtain ⟨α,v,nz,lim⟩ := restriction B size linear x hx y m S a col lab enc width
    covered so b (pencilOff B m bp) bs (mem_filter.mp bp).2 count
  obtain ⟨many,cost⟩ := fewExtras S a enc.norm marks α v nz lim
  refine test a S enc.norm marks α v nz ?_ many lim

  have eqcost : leave a (S \ markSet a S) = edges2 B (S \ cls B S y) := by
    rw [leaveRows B x y S a col lab enc sdiff_subset,enc.marks]
  omega

#print axioms M4
end Packing43
