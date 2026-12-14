import WeakGraph
import WeakMoment

/- Jasonodomjr2 with ChatGPT. A neighborhood of deficit three cannot
   have at most 22 retained rows under the local sparseness assumptions. -/
namespace Packing43
open Finset
namespace HThree
variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (cap : ∀ y, (pencil B y).card ≤ 6)
  (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
  (x : Pt) (hx : x ∈ reg B)
  (no : ¬ regTriAt B x)
  (sp : ∀ y ∈ reg B, missed B x y → (neighborhood B x ∩ neighborhood B y).card ≤ 3)

def edge (U V : Finset Pt) := ∑ y ∈ U, (V ∩ neighborhood B y).card

theorem swap (U V : Finset Pt) : edge B U V = edge B V U := by
  simp only [edge,← filterMiss,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  exact if_congr ⟨missSym B u v,missSym B v u⟩ rfl rfl

theorem parts (N A L : Finset Pt) (sep : Disjoint A L) (cover : A ∪ L = N) :
    edge B N N = edge B A A + 2 * edge B A L + edge B L L := by
  have split (U : Finset Pt) : edge B N U = edge B A U + edge B L U := by
    rw [← cover]
    exact sum_union sep
  rw [split N,swap B A N,swap B L N,split A,split L,swap B L A]
  omega

include degree in
theorem noSelf (y : Pt) : y ∉ neighborhood B y :=
  fun h => missIrr B degree y (mem_filter.mp h).2

include degree in
theorem degBound (U : Finset Pt) (y : Pt) (hy : y ∈ U) :
    (U ∩ neighborhood B y).card ≤ U.card - 1 := by
  rw [← card_erase_of_mem hy]
  apply card_le_card
  intro z hz
  exact mem_erase.mpr ⟨fun e => noSelf B degree y (e ▸ (mem_inter.mp hz).2),(mem_inter.mp hz).1⟩

theorem edgeBound (U V : Finset Pt) (n : ℕ)
    (bound : ∀ y ∈ U, (V ∩ neighborhood B y).card ≤ n) : edge B U V ≤ U.card * n := by
  simpa only [edge,nsmul_eq_mul,Nat.cast_id] using
    sum_le_card_nsmul U (fun y => (V ∩ neighborhood B y).card) n bound

include linear size degree in
theorem forced (a b : Pt)
    (ha : a ∈ reg B ∩ neighborhood B x) (hb : b ∈ reg B ∩ neighborhood B x)
    (ab : a ≠ b) (y : Pt) (hy : y ∈ neighborhood B x)
    (ya : a ∈ neighborhood B y) (yb : b ∈ neighborhood B y) :
    missed B a b := by
  obtain ⟨ar,ax⟩ := mem_inter.mp ha
  obtain ⟨br,bx⟩ := mem_inter.mp hb
  have xy : x ≠ y := fun e => noSelf B degree x (e ▸ hy)
  exact commonMiss B size linear a ar b br ab x y xy
    (mem_filter.mp ax).2 (mem_filter.mp bx).2 (mem_filter.mp ya).2 (mem_filter.mp yb).2


include size linear degree no in
theorem matching (y : Pt) (hy : y ∈ reg B ∩ neighborhood B x) :
    ((reg B ∩ neighborhood B x) ∩ neighborhood B y).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ar,ya⟩ := mem_inter.mp ha
  obtain ⟨br,yb⟩ := mem_inter.mp hb
  by_contra ab
  exact no ⟨y,hy,a,ar,b,br,(mem_filter.mp ya).2,(mem_filter.mp yb).2,
    forced B size linear degree x a b ar br ab y (mem_inter.mp hy).2 ya yb⟩

include size linear degree no in
theorem lowBound (y : Pt) (hy : y ∈ neighborhood B x) :
    ((reg B ∩ neighborhood B x) ∩ neighborhood B y).card ≤ 2 := by
  let R := reg B ∩ neighborhood B x
  let S := R ∩ neighborhood B y
  change S.card ≤ 2
  by_contra bad
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨ar,ya⟩ := mem_inter.mp ha
  have sub : S.erase a ⊆ R ∩ neighborhood B a := by
    intro b hb
    obtain ⟨ba,bs⟩ := mem_erase.mp hb
    obtain ⟨br,yb⟩ := mem_inter.mp bs
    exact mem_inter.mpr ⟨br,mem_filter.mpr ⟨mem_univ _,
      forced B size linear degree x a b ar br ba.symm y hy ya yb⟩⟩
  have le := (card_le_card sub).trans (matching B size linear degree x no a ar)
  rw [card_erase_of_mem ha] at le
  omega

theorem reverse {a b : Pt} (h : b ∈ neighborhood B a) : a ∈ neighborhood B b :=
  mem_filter.mpr ⟨mem_univ _,missSym B a b (mem_filter.mp h).2⟩

include size linear degree in
theorem findPair (R L : Finset Pt) (rdef : R = reg B ∩ neighborhood B x)
    (sub : L ⊆ neighborhood B x) (many : L.card < edge B R L) :
    ∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧ missed B a b := by
  by_contra absent
  have le : edge B L R ≤ L.card * 1 := by
    apply edgeBound
    intro y hy
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ar,ya⟩ := mem_inter.mp ha
    obtain ⟨br,yb⟩ := mem_inter.mp hb
    by_contra ab
    exact absent ⟨a,ar,b,br,ab,
      forced B size linear degree x a b (rdef ▸ ar) (rdef ▸ br) ab y (sub hy) ya yb⟩
  rw [swap B L R] at le
  omega


structure Context (B : Blocks) (x : Pt) (R L : Finset Pt) : Prop where
  rdef : R = reg B ∩ neighborhood B x
  ldef : L = neighborhood B x \ R
  cardR : R.card = 3
  cardL : L.card = 3
  low : ∀ y ∈ L, deficit B y = 1
  mass : 16 ≤ edge B (neighborhood B x) (neighborhood B x)
  lower : 4 ≤ edge B R L

include size linear degree hx no in
theorem reduce (three : h B x = 3)
    (mass : 16 ≤ edge B (neighborhood B x) (neighborhood B x)) :
    Context B x (reg B ∩ neighborhood B x)
      (neighborhood B x \ (reg B ∩ neighborhood B x)) := by
  let N := neighborhood B x
  let R := reg B ∩ N
  let L := N \ R
  have six : N.card = 6 := sizeSix B size linear x hx
  have sub : R ⊆ N := inter_subset_right
  have cov : R ∪ L = N := union_sdiff_of_subset sub
  have total : L.card + R.card = N.card := card_sdiff_add_card_eq_card sub
  have lower : ∀ y ∈ L, 1 ≤ deficit B y := by
    intro y hy
    obtain ⟨yn,yr⟩ := mem_sdiff.mp hy
    have ne : (pencil B y).card ≠ 6 := fun eq =>
      yr (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq⟩,yn⟩)
    have := degree y
    unfold deficit
    omega
  have lowSum : (∑ y ∈ L, deficit B y) ≤ h B x := sum_le_sum_of_subset sdiff_subset
  have le := card_nsmul_le_sum L (fun y => deficit B y) 1 lower
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one] at le
  have matchBound : edge B R R ≤ R.card * 1 :=
    edgeBound B R R 1 (matching B size linear degree x no)
  have mixedBound : edge B R L ≤ L.card * 2 := by
    rw [swap]
    exact edgeBound B L R 2 (fun y hy => lowBound B size linear degree x no y (mem_sdiff.mp hy).1)
  have lowBound' := edgeBound B L L _ (degBound B degree L)
  have eq := parts B N R L disjoint_sdiff cov
  change 16 ≤ edge B N N at mass
  have cl : L.card = 3 := by
    by_contra bad
    have cases : L.card = 0 ∨ L.card = 1 ∨ L.card = 2 := by omega
    rcases cases with e | e | e <;> rw [e] at lowBound' <;> omega
  rw [cl] at lowBound'
  have cr : R.card = 3 := by omega
  refine ⟨rfl,rfl,cr,cl,?_,mass,?_⟩
  · intro y hy
    have rl := lower y hy
    rw [← add_sum_erase L _ hy] at lowSum
    have rest := card_nsmul_le_sum (L.erase y) (fun z => deficit B z) 1
      (fun z hz => lower z (mem_erase.mp hz).2)
    rw [card_erase_of_mem hy,cl] at rest
    simp only [nsmul_eq_mul,Nat.cast_id,mul_one] at rest
    omega
  · change 4 ≤ edge B R L
    omega


variable (R L : Finset Pt) (ctx : Context B x R L)

include ctx in
theorem subL : L ⊆ neighborhood B x := by rw [ctx.ldef]; exact sdiff_subset

include ctx in
theorem partsRL : Disjoint R L ∧ R ∪ L = neighborhood B x := by
  have sub : R ⊆ neighborhood B x := ctx.rdef.symm ▸ inter_subset_right
  rw [ctx.ldef]
  exact ⟨disjoint_sdiff,union_sdiff_of_subset sub⟩

include ctx in
theorem inR {y : Pt} (hy : y ∈ R) : y ∈ reg B ∩ neighborhood B x :=
  ctx.rdef ▸ hy

include degree in
theorem twoClique (P : Finset Pt) (hp : P.card = 2) (high : 2 ≤ edge B P P) :
    ∀ a ∈ P, ∀ b ∈ P, a ≠ b → missed B a b := by
  intro a ha b hb ab
  have eq : P = {a,b} := (eq_of_subset_of_card_le
    (insert_subset ha (singleton_subset_iff.mpr hb)) (by rw [hp,card_pair ab])).symm
  by_contra bad
  have zero (y : Pt) (hy : y ∈ P) : (P ∩ neighborhood B y).card ≤ 0 := by
    suffices (P ∩ neighborhood B y).card = 0 from this.le
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨zp,zy⟩ := mem_inter.mp hz
    rw [eq] at hy zp
    simp only [mem_insert,mem_singleton] at hy zp
    rcases hy with rfl | rfl <;> rcases zp with rfl | rfl
    · exact noSelf B degree _ zy
    · exact bad (mem_filter.mp zy).2
    · exact bad (mem_filter.mp (reverse B zy)).2
    · exact noSelf B degree _ zy
  have := edgeBound B P P 0 zero
  omega

/- A regular point seeing exactly two lows leaves one other low. That
third low can see at most one of the first two, by localCommon. -/
include size linear cap degree hx ctx in
theorem gap (y : Pt) (hy : y ∈ R) (two : (L ∩ neighborhood B y).card = 2) :
    edge B L L ≤ 4 ∧ (4 ≤ edge B L L →
      ∀ a ∈ L ∩ neighborhood B y, ∀ b ∈ L ∩ neighborhood B y, a ≠ b → missed B a b) := by
  let P := L ∩ neighborhood B y
  have hp : P.card = 2 := two
  have sub : P ⊆ L := inter_subset_left
  have cnt := card_sdiff_add_card_eq_card sub
  rw [ctx.cardL,hp] at cnt
  obtain ⟨r,e⟩ := card_eq_one.mp (show (L \ P).card = 1 by omega)
  obtain ⟨rl,rp⟩ := mem_sdiff.mp (show r ∈ L \ P by rw [e]; simp)
  have cover : P ∪ {r} = L := by rw [← e,union_sdiff_of_subset sub]
  have sep : Disjoint P {r} := by rw [← e]; exact disjoint_sdiff
  have yr : y ≠ r := fun eq => disjoint_left.mp (partsRL B x R L ctx).1 hy (eq ▸ rl)
  have notAdj : ¬ missed B y r :=
    fun h => rp (mem_inter.mpr ⟨rl,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  have one := localCommon B size linear cap x hx y (inR B x R L ctx hy)
    r (subL B x R L ctx rl) yr notAdj
  rw [ctx.low r rl] at one
  have low : edge B P {r} ≤ 1 := by
    rw [swap,edge,sum_singleton]
    exact (card_le_card (inter_subset_inter
      (inter_subset_inter (subL B x R L ctx) (Subset.refl _)) (Subset.refl _))).trans one
  have pp := edgeBound B P P _ (degBound B degree P)
  have rr := edgeBound B {r} {r} _ (degBound B degree {r})
  rw [hp] at pp
  rw [card_singleton] at rr
  have eq := parts B L P {r} sep cover
  exact ⟨by omega,fun h => twoClique B degree P hp (by omega)⟩


structure Matched (B : Blocks) (R : Finset Pt) (a b c : Pt) : Prop where
  ha : a ∈ R
  hb : b ∈ R
  hc : c ∈ R
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  adj : missed B a b
  eq : R = {a,b,c}

include size linear degree ctx in
theorem matched : ∃ a b c, Matched B R a b c := by
  obtain ⟨a,ha,b,hb,ab,adj⟩ :=
    findPair B size linear degree x R L ctx.rdef (subL B x R L ctx)
      (by have := ctx.lower; rw [ctx.cardL]; omega)
  have sub : ({a,b} : Finset Pt) ⊆ R := insert_subset ha (singleton_subset_iff.mpr hb)
  have cnt := card_sdiff_add_card_eq_card sub
  rw [card_pair ab,ctx.cardR] at cnt
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (R \ {a,b}).card by omega)
  obtain ⟨cr,ne⟩ := mem_sdiff.mp hc
  simp only [mem_insert,mem_singleton,not_or] at ne
  have ac := Ne.symm ne.1
  have bc := Ne.symm ne.2
  refine ⟨a,b,c,ha,hb,cr,ab,ac,bc,adj,?_⟩
  exact (eq_of_subset_of_card_le
    (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr cr))) (by
      rw [ctx.cardR]; simp [ab,ac,bc])).symm

variable (a b c : Pt) (abc : Matched B R a b c)

theorem adjMem {y z : Pt} (m : missed B y z) : z ∈ neighborhood B y :=
  mem_filter.mpr ⟨mem_univ _,m⟩

include size linear degree no ctx in
theorem notTogether (d e f : Pt) (hd : d ∈ R) (he : e ∈ R) (hf : f ∈ R)
    (ef : e ≠ f) (m : missed B d e) : ¬ missed B d f := by
  intro bad
  have lim := matching B size linear degree x no d (inR B x R L ctx hd)
  rw [← ctx.rdef] at lim
  exact ef (card_le_one.mp lim e (mem_inter.mpr ⟨he,adjMem B m⟩)
    f (mem_inter.mpr ⟨hf,adjMem B bad⟩))

include size linear degree no ctx abc in
theorem lone : ¬ missed B a c ∧ ¬ missed B b c := by
  exact ⟨notTogether B size linear degree x no R L ctx a b c abc.ha abc.hb abc.hc
      abc.bc abc.adj,
    notTogether B size linear degree x no R L ctx b a c abc.hb abc.ha abc.hc
      abc.ac (missSym B _ _ abc.adj)⟩

include size linear degree no ctx abc in
theorem regEdges : edge B R R ≤ 2 := by
  obtain ⟨ac,bc⟩ := lone B size linear degree x no R L ctx a b c abc
  have none : (R ∩ neighborhood B c).card = 0 := by
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨yr,yc⟩ := mem_inter.mp hy
    rw [abc.eq] at yr
    simp only [mem_insert,mem_singleton] at yr
    rcases yr with rfl | rfl | rfl
    · exact ac (mem_filter.mp (reverse B yc)).2
    · exact bc (mem_filter.mp (reverse B yc)).2
    · exact noSelf B degree _ yc
  have lim := sum_le_card_nsmul (R.erase c) (fun y => (R ∩ neighborhood B y).card) 1 (by
    intro y hy
    have le := matching B size linear degree x no y (inR B x R L ctx (mem_erase.mp hy).2)
    rw [← ctx.rdef] at le
    exact le)
  rw [card_erase_of_mem abc.hc,ctx.cardR] at lim
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one] at lim
  rw [edge,← add_sum_erase _ _ abc.hc,none,zero_add]
  exact lim


include size linear degree ctx in
theorem apart (d e : Pt) (hd : d ∈ R) (he : e ∈ R) (de : d ≠ e)
    (bad : ¬ missed B d e) :
    Disjoint (L ∩ neighborhood B d) (L ∩ neighborhood B e) := by
  apply disjoint_left.mpr
  intro y yd ye
  exact bad (forced B size linear degree x d e (inR B x R L ctx hd) (inR B x R L ctx he)
    de y (subL B x R L ctx (mem_inter.mp yd).1)
    (reverse B (mem_inter.mp yd).2) (reverse B (mem_inter.mp ye).2))

include ctx sp in
theorem pairBound (d e : Pt) (hd : d ∈ R) (he : e ∈ R) (m : missed B d e) :
    (L ∩ neighborhood B d).card ≤ 2 := by
  obtain ⟨dr,dn⟩ := mem_inter.mp (inR B x R L ctx hd)
  have N := sp d dr (mem_filter.mp dn).2
  have bound : 1 ≤ (R ∩ neighborhood B d).card := one_le_card.mpr
    ⟨e,mem_inter.mpr ⟨he,adjMem B m⟩⟩
  obtain ⟨sep,cov⟩ := partsRL B x R L ctx
  rw [← cov,union_inter_distrib_right,card_union_of_disjoint
    (Disjoint.mono inter_subset_left inter_subset_left sep)] at N
  omega

include abc in
theorem mixedSplit :
    edge B R L = (L ∩ neighborhood B a).card +
      (L ∩ neighborhood B b).card + (L ∩ neighborhood B c).card := by
  rw [edge,abc.eq,sum_insert (by simp [abc.ab,abc.ac]),sum_insert (by simp [abc.bc]),
    sum_singleton,Nat.add_assoc]


include size linear cap degree hx no sp ctx abc in
theorem shape :
    edge B (neighborhood B x) (neighborhood B x) ≤ 16 ∧
    (L ∩ neighborhood B a).card = 2 ∧ (L ∩ neighborhood B b).card = 2 ∧
    (L ∩ neighborhood B c).card = 1 ∧ 4 ≤ edge B L L := by
  obtain ⟨ac,bc⟩ := lone B size linear degree x no R L ctx a b c abc
  have disjA := apart B size linear degree x R L ctx a c abc.ha abc.hc abc.ac ac
  have disjB := apart B size linear degree x R L ctx b c abc.hb abc.hc abc.bc bc
  have apartCount (u : Pt) (dis : Disjoint (L ∩ neighborhood B u) (L ∩ neighborhood B c)) :
      (L ∩ neighborhood B u).card + (L ∩ neighborhood B c).card ≤ 3 := by
    rw [← card_union_of_disjoint dis,← ctx.cardL]
    exact card_le_card (union_subset inter_subset_left inter_subset_left)
  have ac3 := apartCount a disjA
  have bc3 := apartCount b disjB
  have a2 := pairBound B x sp R L ctx a b abc.ha abc.hb abc.adj
  have b2 := pairBound B x sp R L ctx b a abc.hb abc.ha (missSym B _ _ abc.adj)
  have sum := mixedSplit B R L a b c abc
  have lo := ctx.lower
  have upper : edge B L L ≤ 4 := by
    have existsTwo : ∃ y ∈ R, (L ∩ neighborhood B y).card = 2 := by
      by_contra h
      have na : (L ∩ neighborhood B a).card ≠ 2 := fun e => h ⟨a,abc.ha,e⟩
      have nb : (L ∩ neighborhood B b).card ≠ 2 := fun e => h ⟨b,abc.hb,e⟩
      have nc : (L ∩ neighborhood B c).card ≠ 2 := fun e => h ⟨c,abc.hc,e⟩
      omega
    obtain ⟨y,hy,e⟩ := existsTwo
    exact (gap B size linear cap degree x hx R L ctx y hy e).1
  have mass := ctx.mass
  have rr := regEdges B size linear degree x no R L ctx a b c abc
  obtain ⟨sep,cov⟩ := partsRL B x R L ctx
  have split := parts B _ R L sep cov
  omega


theorem cliqueAdd (P : Finset Pt)
    (clique : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → missed B u v)
    (d : Pt) (all : P ⊆ neighborhood B d) :
    ∀ u ∈ insert d P, ∀ v ∈ insert d P, u ≠ v → missed B u v := by
  intro u hu v hv ne
  rcases mem_insert.mp hu with rfl | hup <;> rcases mem_insert.mp hv with rfl | hv
  · exact (ne rfl).elim
  · exact (mem_filter.mp (all hv)).2
  · exact missSym B _ _ (mem_filter.mp (all hup)).2
  · exact clique u hup v hv ne

theorem cliqueBlock (P : Finset Pt)
    (clique : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → missed B u v) (i : Ix) :
    (P ∩ B i).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨yp,yi⟩ := mem_inter.mp hy
  obtain ⟨zp,zi⟩ := mem_inter.mp hz
  by_contra yz
  exact (card_ne_zero.mpr ⟨i,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,yi⟩,
    mem_filter.mpr ⟨mem_univ _,zi⟩⟩⟩) (clique y yp z zp yz)

include size linear cap degree hx no sp ctx abc in
theorem noTriple (i : Ix) : (neighborhood B x ∩ B i).card ≤ 2 := by
  obtain ⟨_,cardA,cardB,cardQ,low⟩ := shape B size linear cap degree x hx no sp R L ctx a b c abc
  let A := L ∩ neighborhood B a
  let Q := L ∩ neighborhood B c
  have clA := (gap B size linear cap degree x hx R L ctx a abc.ha cardA).2 low
  have clQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → missed B u v := by
    intro u hu v hv uv
    exact (uv (card_le_one.mp cardQ.le u hu v hv)).elim
  obtain ⟨ac,bc⟩ := lone B size linear degree x no R L ctx a b c abc
  have complement (u : Pt) (hu : u ∈ R) (uc : u ≠ c) (nu : ¬ missed B u c)
      (two : (L ∩ neighborhood B u).card = 2) :
      L ∩ neighborhood B u = L \ Q := by
    have dis := apart B size linear degree x R L ctx u c hu abc.hc uc nu
    apply eq_of_subset_of_card_le
    · intro y hy
      exact mem_sdiff.mpr ⟨(mem_inter.mp hy).1,disjoint_left.mp dis hy⟩
    · rw [card_sdiff_of_subset (show Q ⊆ L from inter_subset_left),ctx.cardL,two]
      change 3 - (L ∩ neighborhood B c).card ≤ 2
      omega
  have eqA : A = L \ Q := complement a abc.ha abc.ac ac cardA
  have eqB := complement b abc.hb abc.bc bc cardB
  have ab : A ⊆ neighborhood B b := by rw [eqA,← eqB]; exact inter_subset_right
  have clBA := cliqueAdd B A clA b ab
  have clABA := cliqueAdd B _ clBA a (insert_subset (adjMem B abc.adj) inter_subset_right)
  have clCQ := cliqueAdd B Q clQ c inter_subset_right
  let U := insert a (insert b A)
  let V := insert c Q
  have cov : neighborhood B x ⊆ U ∪ V := by
    rw [← (partsRL B x R L ctx).2,abc.eq]
    intro y hy
    rcases mem_union.mp hy with hr | hl
    · simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> simp [U,V]
    by_cases yq : y ∈ Q
    · exact mem_union_right _ (mem_insert_of_mem yq)
    have ya : y ∈ A := by rw [eqA]; exact mem_sdiff.mpr ⟨hl,yq⟩
    exact mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem ya))
  have le := card_le_card (inter_subset_inter cov (Subset.refl (B i)))
  rw [union_inter_distrib_right] at le
  exact le.trans ((card_union_le _ _).trans
    (Nat.add_le_add (cliqueBlock B _ clABA i) (cliqueBlock B _ clCQ i)))


end HThree

theorem excludeH3Small (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (cap : ∀ y, (pencil B y).card ≤ 6)
    (few : defect B ≤ 2)
    (x : Pt) (hx : x ∈ reg B) (three : h B x = 3)
    (num : (kept B x).card ≤ 22) (no : ¬ regTriAt B x)
    (sp : ∀ y ∈ reg B, missed B x y → (neighborhood B x ∩ neighborhood B y).card ≤ 3) :
    False := by
  have degree (y : Pt) : 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6 := by
    have small : (deficit B y).choose 2 ≤ 2 :=
      (single_le_sum (f := fun z => (deficit B z).choose 2)
        (fun _ _ => Nat.zero_le _) (mem_univ y)).trans few
    have tab : ∀ n : Fin 7, (6 - n.val).choose 2 ≤ 2 → 4 ≤ n.val := by decide
    exact ⟨tab ⟨_,Nat.lt_succ_of_le (cap y)⟩ small,cap y⟩
  have pos (y : Pt) : 1 ≤ (pencil B y).card := by have := degree y; omega
  have card := keptCard B size linear cap x hx
  have small : delta B x ≤ 1 := by omega
  have choose := chooseDelta B x (by omega)
  rw [ite_eq_right (show delta B x ≠ 2 by omega)] at choose
  have eq := weakPairIdentity B size linear cap pos x hx
  let N := neighborhood B x
  let R := reg B ∩ N
  let L := N \ R
  change 2 * (6 + h B x) = HThree.edge B N N + 2 * ∑ i, (j B x i).choose 2 at eq
  have mass : 16 ≤ HThree.edge B N N := by omega
  have ctx : HThree.Context B x R L := HThree.reduce B size linear degree x hx no three mass
  obtain ⟨a,b,c,abc⟩ := HThree.matched B size linear degree x R L ctx
  have upper : HThree.edge B N N ≤ 16 :=
    (HThree.shape B size linear cap degree x hx no sp R L ctx a b c abc).1
  obtain ⟨i,hi⟩ := deltaOne B x (by omega)
  have tiny := HThree.noTriple B size linear cap degree x hx no sp R L ctx a b c abc i
  unfold j at hi
  omega

end Packing43
#print axioms Packing43.excludeH3Small

