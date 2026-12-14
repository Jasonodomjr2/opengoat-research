import WeakMoment

/- Jasonodomjr2 with ChatGPT. Low-weight neighborhoods.
   All induced edge totals and cut counts below use ordered pairs. -/
namespace Packing43
open Finset
namespace Low
variable (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (degree : ∀ y, 4 ≤ (pencil B y).card ∧ (pencil B y).card ≤ 6)
    (few : (exc B).card ≤ 2)
    (x : Pt) (hx : x ∈ reg B)
    (tri : ¬ regTriAt B x)

def cut (S T : Finset Pt) : ℕ := ∑ y ∈ S, (T ∩ neighborhood B y).card

theorem swapCut (S T : Finset Pt) : cut B S T = cut B T S := by
  simp only [cut, ← filterMiss, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  exact if_congr ⟨missSym B _ _, missSym B _ _⟩ rfl rfl

theorem cutSum (S P Q : Finset Pt) (d : Disjoint P Q) (c : P ∪ Q = S) (T : Finset Pt) :
    cut B S T = cut B P T + cut B Q T := by
  rw [← c, cut, sum_union d]
  rfl

theorem cutSplit (S P Q : Finset Pt) (d : Disjoint P Q) (c : P ∪ Q = S) :
    cut B S S = cut B P P + 2*cut B P Q + cut B Q Q := by
  rw [cutSum B S P Q d c, swapCut B P S, swapCut B Q S, cutSum B S P Q d c,
    cutSum B S P Q d c, swapCut B Q P]
  omega

include degree in
theorem cutSingle (a : Pt) : cut B {a} {a} = 0 := by
  simp [cut, neighborhood, missIrr B degree]

include degree in
theorem cutErase (S : Finset Pt) (a : Pt) (ha : a ∈ S) :
    cut B S S = cut B (S.erase a) (S.erase a) + 2*(S ∩ neighborhood B a).card := by
  have d : Disjoint ({a} : Finset Pt) (S.erase a) := by simp
  have t : ({a} : Finset Pt) ∪ S.erase a = S := by simp [ha]
  have e : S.erase a ∩ neighborhood B a = S ∩ neighborhood B a := by
    ext b
    simp only [mem_inter, mem_erase]
    refine ⟨fun q => ⟨q.1.2,q.2⟩, fun q => ⟨⟨?_,q.1⟩,q.2⟩⟩
    exact fun eq => missIrr B degree a (eq ▸ (mem_filter.mp q.2).2)
  have h : cut B {a} (S.erase a) = (S ∩ neighborhood B a).card := by rw [cut, sum_singleton, e]
  rw [cutSplit B S _ _ d t, cutSingle B degree, h]
  omega

theorem cutBound (S T : Finset Pt) (k : ℕ)
    (p : ∀ y ∈ S, (T ∩ neighborhood B y).card ≤ k) : cut B S T ≤ S.card * k := by
  simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using! sum_le_sum p

include degree in
theorem cutSimple (S : Finset Pt) : cut B S S ≤ S.card * (S.card - 1) := by
  refine cutBound B S S _ ?_
  intro y hy
  rw [← card_erase_of_mem hy]
  apply card_le_card
  intro z hz
  obtain ⟨hz, hm⟩ := mem_inter.mp hz
  exact mem_erase.mpr ⟨fun eq => missIrr B degree y (eq ▸ (mem_filter.mp hm).2), hz⟩

theorem meeting (i : Ix) {a b : Pt} (ha : a ∈ B i) (hb : b ∈ B i) :
    ¬ missed B a b := card_ne_zero.mpr ⟨i, mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,mem_filter.mpr ⟨mem_univ _,hb⟩⟩⟩

set_option quotPrecheck false
local notation "N" => neighborhood B x
local notation "A" => (reg B ∩ N)
local notation "L" => (N \ A)


include size linear degree in
theorem localLink (y : Pt) (hy : y ∈ N) (a : Pt) (ha : a ∈ A) (b : Pt) (hb : b ∈ A)
    (ne : a ≠ b) (ya : missed B y a) (yb : missed B y b) : missed B a b := by
  obtain ⟨ar, an⟩ := mem_inter.mp ha
  obtain ⟨br, bn⟩ := mem_inter.mp hb
  exact commonMiss B size linear a ar b br ne x y
    (fun e => missIrr B degree x (e ▸ (mem_filter.mp hy).2))
    (mem_filter.mp an).2 (mem_filter.mp bn).2 ya yb

include size linear degree tri in
theorem localMatch (y : Pt) (hy : y ∈ A) : (A ∩ neighborhood B y).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha, na⟩ := mem_inter.mp ha
  obtain ⟨hb, nb⟩ := mem_inter.mp hb
  by_contra ne
  have ya := (mem_filter.mp na).2
  have yb := (mem_filter.mp nb).2
  exact tri ⟨y,hy,a,ha,b,hb,ya,yb,localLink B size linear degree x y
    (mem_inter.mp hy).2 a ha b hb ne ya yb⟩

include size linear degree tri in
theorem localTwo (y : Pt) (hy : y ∈ N) : (A ∩ neighborhood B y).card ≤ 2 := by
  let S := A ∩ neighborhood B y
  by_cases h : S.Nonempty
  · obtain ⟨a, ha⟩ := h
    obtain ⟨aa, na⟩ := mem_inter.mp ha
    have sub : S.erase a ⊆ A ∩ neighborhood B a := by
      intro b hb
      obtain ⟨ne, h⟩ := mem_erase.mp hb
      obtain ⟨ba, bn⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨ba, mem_filter.mpr ⟨mem_univ _,
        localLink B size linear degree x y hy a aa b ba ne.symm
          (mem_filter.mp na).2 (mem_filter.mp bn).2⟩⟩
    have v := (card_le_card sub).trans (localMatch B size linear degree x tri a aa)
    rw [card_erase_of_mem ha] at v
    change S.card ≤ 2
    omega
  · change S.card ≤ 2
    rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    decide


include size linear degree hx in
theorem lowCount : (L).card + (A).card = 6 ∧ (L).card + (exc B ∩ N).card = h B x := by
  have s := sizeSix B size linear x hx
  have de := degreeEquation B degree N
  have di := deficitIncidences B (fun y => (degree y).2) N
  have p := card_sdiff_add_card_eq_card (show A ⊆ N from inter_subset_right)
  unfold h
  simp only [Pt] at de di ⊢
  omega

include size linear degree hx in
theorem pairEq : 2*(6 + h B x) = cut B N N + 2*∑ i, (j B x i).choose 2 :=
  weakPairIdentity B size linear (fun y => (degree y).2)
    (fun y => (show 1 ≤ 4 by decide).trans (degree y).1) x hx

include size linear hx in
theorem rowLow (i : Ix) :
    (N ∩ B i).card ≤ (A ∩ B i).card + (L).card ∧
    j B x i ≤ disjointCount B i := by
  constructor
  · have sub : N ∩ B i ⊆ A ∩ B i ∪ L := by
      intro y hy
      obtain ⟨hn, hi⟩ := mem_inter.mp hy
      by_cases ha : y ∈ A
      · exact mem_union_left _ (mem_inter.mpr ⟨ha, hi⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hn, ha⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  · by_cases ho : i ∈ off B x
    · rw [jCount B size linear x hx i ho]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    · rw [outsideZero B x i ho]
      exact Nat.zero_le _

include size linear degree few hx in
theorem rowCap (small : h B x ≤ 2) (i : Ix) :
    (N ∩ B i).card ≤ 4 ∧ (j B x i = 3 → 2 ≤ (A ∩ B i).card) := by
  obtain ⟨s, h⟩ := lowCount B size linear degree x hx
  obtain ⟨p, q⟩ := rowLow B size linear x hx i
  have r : (A ∩ B i).card ≤ (reg B ∩ B i).card :=
    card_le_card (inter_subset_inter inter_subset_left (Subset.refl _))
  have z : (exc B ∩ B i).card ≤ 2 := (card_le_card inter_subset_left).trans few
  have bal := blockBalance B size linear degree i
  unfold j at *
  omega


include size linear hx in
theorem exceptionalSum (y : Pt) (ey : y ∈ exc B) (ny : y ∉ N) :
    (∑ i ∈ pencil B y, j B x i) ≤ 3 := by
  have dy : (pencil B y).card = 4 := (mem_filter.mp ey).2
  have ne : y ≠ x := by
    intro eq
    have : (pencil B y).card = 6 := (mem_filter.mp (show y ∈ reg B from eq ▸ hx)).2
    omega
  have bound : (∑ z ∈ N, ((pencil B y).filter fun i => z ∈ B i).card) ≤
      ∑ _z ∈ N, (1 : ℕ) := by
    refine sum_le_sum ?_
    intro z hz
    have c : ((pencil B y).filter fun i => z ∈ B i) = pencil B y ∩ pencil B z := by
      ext i
      simp [pencil]
    rw [c]
    exact dualLinear B linear y z fun e => ny (e ▸ hz)
  have db := weightedIncidences N (pencil B y) B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, sizeSix B size linear x hx] at db bound
  rw [db] at bound
  have main : (∑ i ∈ pencil B y, (j B x i + 1)) ≤
      ∑ i ∈ pencil B y, ((N ∩ B i).card + if i ∈ pencil B x then 1 else 0) := by
    refine sum_le_sum ?_
    intro i _
    unfold j
    by_cases ho : i ∈ pencil B x
    · rw [ite_eq_left ho]; omega
    · have := offPencil B size linear x hx i (fun h => ho (mem_filter.mpr ⟨mem_univ _,h⟩))
      omega
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem _ _ (fun _ => 1)] at main
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, dy] at main bound ⊢
  have := dualLinear B linear y x ne
  omega


include size linear degree few hx tri in
theorem notAllRegular (small : h B x ≤ 2) : 1 ≤ (L).card := by
  by_contra bad
  have l : (L).card = 0 := by omega
  have all : N ⊆ reg B := by
    intro y hy
    by_contra m
    have t : y ∈ L := mem_sdiff.mpr ⟨hy, fun h => m (mem_inter.mp h).1⟩
    rw [card_eq_zero.mp l] at t
    exact notMem_empty _ t
  have e (y : Pt) (hy : y ∈ exc B) : y ∉ N := by
    intro h
    have six : (pencil B y).card = 6 := (mem_filter.mp (all h)).2
    have four : (pencil B y).card = 4 := (mem_filter.mp hy).2
    omega
  let J := univ.filter (fun i => 2 ≤ j B x i)
  have le (y : Pt) (hy : y ∈ exc B) : (J.filter fun i => y ∈ B i).card ≤ 1 := by
    have total := exceptionalSum B size linear x hx y hy (e y hy)
    have lower : (∑ _i ∈ J.filter (fun i => y ∈ B i), (2 : ℕ)) ≤
        ∑ i ∈ pencil B y, j B x i := by
      refine le_trans (sum_le_sum (g := fun i => j B x i)
          (fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2)) ?_
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ J))
        (fun _ _ _ => Nat.zero_le _)
    rw [sum_const, nsmul_eq_mul, Nat.cast_id] at lower
    omega
  have upper := sum_le_sum le
  have incid := weightedIncidences (exc B) J B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at upper incid
  rw [incid] at upper
  have price (i : Ix) (hi : i ∈ J) : (j B x i).choose 2 ≤ (exc B ∩ B i).card := by
    have p : (N ∩ B i).card ≤ (reg B ∩ B i).card :=
      card_le_card (inter_subset_inter all (Subset.refl _))
    have z : (exc B ∩ B i).card ≤ 2 := (card_le_card inter_subset_left).trans few
    have g := (rowLow B size linear x hx i).2
    have bal := blockBalance B size linear degree i
    have high : 2 ≤ j B x i := (mem_filter.mp hi).2
    unfold j at g high ⊢
    rw [show (N ∩ B i).card = 3 by omega]
    exact (show (3-1 : ℕ).choose 2 = 1 by decide).le.trans (by omega)
  have eq : (∑ i ∈ J, (j B x i).choose 2) = ∑ i, (j B x i).choose 2 :=
    sum_subset (subset_univ _) fun i hi out => Nat.choose_eq_zero_of_lt
      (lt_of_not_ge fun e => out (mem_filter.mpr ⟨hi,e⟩))
  have v := (sum_le_sum price).trans (upper.trans few)
  rw [eq] at v
  have ua : cut B N N ≤ 6 := by
    have q : A = N := inter_eq_right.mpr all
    have b := cutBound B A A 1 (localMatch B size linear degree x tri)
    rwa [q, sizeSix B size linear x hx, Nat.mul_one] at b
  have := pairEq B size linear degree x hx
  omega


theorem chooseSmall (small : ∀ i, j B x i ≤ 2) :
    (∑ i, (j B x i).choose 2) = delta B x := by
  rw [deltaAll]
  refine sum_congr rfl ?_
  intro i _
  have t : ∀ n : Fin 3, n.val.choose 2 = n.val - 1 := by decide
  exact t ⟨_, Nat.lt_succ_of_le (small i)⟩

include size linear degree hx tri in
theorem getTriangle (low : h B x ≤ 2) (nz : 1 ≤ (L).card)
    (tight : h B x + delta B x ≤ 4) (small : ∀ i, j B x i ≤ 2) :
    ∃ c ∈ L, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ missed B a b ∧ missed B c a ∧ missed B c b := by
  have pos : ∃ c ∈ L, 1 < (A ∩ neighborhood B c).card := by
    by_contra bad
    have le : cut B L A ≤ (L).card * 1 := by
      refine cutBound B L A 1 ?_
      intro y hy
      exact le_of_not_gt fun m => bad ⟨y,hy,m⟩
    have w := cutBound B A A 1 (localMatch B size linear degree x tri)
    have u := cutSimple B degree L
    have d := cutSplit B N L A sdiff_disjoint (sdiff_union_of_subset inter_subset_right)
    have v := pairEq B size linear degree x hx
    rw [chooseSmall B x small] at v
    obtain ⟨s,h⟩ := lowCount B size linear degree x hx
    have q : (L).card = 1 ∨ (L).card = 2 := by omega
    rcases q with q | q <;> rw [q] at u <;> omega
  obtain ⟨c, hc, m⟩ := pos
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp m
  obtain ⟨ha, na⟩ := mem_inter.mp ha
  obtain ⟨hb, nb⟩ := mem_inter.mp hb
  have ca := (mem_filter.mp na).2
  have cb := (mem_filter.mp nb).2
  exact ⟨c,hc,a,ha,b,hb,ne,localLink B size linear degree x c (mem_sdiff.mp hc).1
    a ha b hb ne ca cb,ca,cb⟩

structure Triangle (B : Blocks) (x a b c : Pt) : Prop where
  ar : a ∈ reg B ∩ neighborhood B x
  br : b ∈ reg B ∩ neighborhood B x
  cl : c ∈ neighborhood B x \ (reg B ∩ neighborhood B x)
  ab : missed B a b
  ca : missed B c a
  cb : missed B c b

variable (a b c : Pt) (t : Triangle B x a b c)
local notation "Q" => ({a,b,c} : Finset Pt)
local notation "R" => (N \ Q)
include t in
theorem qsub : Q ⊆ N := insert_subset (mem_inter.mp t.ar).2 (insert_subset (mem_inter.mp t.br).2
  (singleton_subset_iff.mpr (mem_sdiff.mp t.cl).1))

include degree t in
theorem qcard : (Q).card = 3 := by
  have ab : a ≠ b := fun e => missIrr B degree b (e ▸ t.ab)
  have ac : a ≠ c := fun e => missIrr B degree a (e ▸ t.ca)
  have bc : b ≠ c := fun e => missIrr B degree b (e ▸ t.cb)
  simp [ab,ac,bc]

include t in
theorem qone (i : Ix) : (Q ∩ B i).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy, yi⟩ := mem_inter.mp hy
  obtain ⟨hz, zi⟩ := mem_inter.mp hz
  simp only [mem_insert,mem_singleton] at hy hz
  have m := meeting B i yi zi
  have r := meeting B i zi yi
  rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    first | rfl | exact (m t.ab).elim | exact (r t.ab).elim | exact (m t.ca).elim |
      exact (r t.ca).elim | exact (m t.cb).elim | exact (r t.cb).elim


include size linear degree hx t in
theorem crossBound : h B x ≤ cut B R Q := by
  have cs := qsub B x a b c t
  have eq := qcard B degree x a b c t
  have rc : (R).card = 3 := by
    rw [card_sdiff_of_subset cs,sizeSix B size linear x hx,eq]
  have cv : R ∪ Q = N := sdiff_union_of_subset cs
  have sep : Disjoint R Q := sdiff_disjoint
  have low : (∑ i, (j B x i).choose 2) ≤ ∑ i, (R ∩ B i).card.choose 2 := by
    refine sum_le_sum ?_
    intro i _
    have u := card_union_le (R ∩ B i) (Q ∩ B i)
    rw [← union_inter_distrib_right, cv] at u
    have one := qone B x a b c t i
    apply Nat.choose_le_choose
    unfold j
    omega
  have paar := weakPairs B size linear (fun y => (show 1 ≤ 4 by decide).trans (degree y).1) R
  change cut B R R + 2 * (∑ i, (R ∩ B i).card.choose 2) + (R).card = (R).card*(R).card at paar
  rw [rc] at paar
  have val := pairEq B size linear degree x hx
  rw [cutSplit B N R Q sep cv] at val
  have qb := cutSimple B degree Q
  rw [eq] at qb
  omega

include size linear degree tri t in
theorem outsideReg (v : Pt) (vr : v ∈ R) (va : v ∈ A) :
    (Q ∩ neighborhood B v).card = 0 := by
  have vn := (mem_sdiff.mp vr).1
  have vq := (mem_sdiff.mp vr).2
  simp only [mem_insert, mem_singleton, not_or] at vq
  have na : ¬ missed B v a := fun m =>
    vq.2.1 (card_le_one.mp (localMatch B size linear degree x tri a t.ar)
      v (mem_inter.mpr ⟨va, mem_filter.mpr ⟨mem_univ _, missSym B _ _ m⟩⟩)
      b (mem_inter.mpr ⟨t.br, mem_filter.mpr ⟨mem_univ _, t.ab⟩⟩))
  have nb : ¬ missed B v b := fun m =>
    vq.1 (card_le_one.mp (localMatch B size linear degree x tri b t.br)
      v (mem_inter.mpr ⟨va, mem_filter.mpr ⟨mem_univ _, missSym B _ _ m⟩⟩)
      a (mem_inter.mpr ⟨t.ar, mem_filter.mpr ⟨mem_univ _, missSym B _ _ t.ab⟩⟩))
  have nc : ¬ missed B v c := fun m =>
    na (localLink B size linear degree x c (mem_sdiff.mp t.cl).1 v va a t.ar vq.1
      (missSym B _ _ m) t.ca)
  simp [neighborhood,na,nb,nc]


include size linear degree hx tri t in
theorem outsider (low : h B x ≤ 2) (nz : 1 ≤ (L).card) :
    ∃ w ∈ R, w ∈ L ∧ h B x = 2 ∧ cut B R Q = (Q ∩ neighborhood B w).card ∧
      ((R).erase w ∩ neighborhood B w).card = 0 := by
  have cross := crossBound B size linear degree x hx a b c t
  have bnd := (lowCount B size linear degree x hx).2
  have e : ∃ w ∈ R, w ∈ L := by
    by_contra none
    have eq : cut B R Q = 0 := by
      apply sum_eq_zero
      intro v hv
      apply outsideReg B size linear degree x tri a b c t v hv
      by_contra bad
      exact none ⟨v, hv, mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, bad⟩⟩
    omega
  obtain ⟨w, wr, wl⟩ := e
  have wc : w ≠ c := fun e => (mem_sdiff.mp wr).2 (by simp [e])
  have dl : ({w,c} : Finset Pt) = L := by
    apply eq_of_subset_of_card_le (insert_subset wl (singleton_subset_iff.mpr t.cl))
    rw [card_pair wc]
    omega
  have l2 : (L).card = 2 := by rw [← dl, card_pair wc]
  have vr (v : Pt) (hv : v ∈ (R).erase w) : v ∈ A := by
    obtain ⟨vw, hv⟩ := mem_erase.mp hv
    obtain ⟨vn, vq⟩ := mem_sdiff.mp hv
    by_contra va
    have vl : v ∈ L := mem_sdiff.mpr ⟨vn,va⟩
    rw [← dl] at vl
    have e := mem_singleton.mp ((mem_insert.mp vl).resolve_left vw)
    exact vq (by simp [e])
  have zero : cut B ((R).erase w) Q = 0 :=
    sum_eq_zero fun v hv => outsideReg B size linear degree x tri a b c t v (mem_erase.mp hv).2 (vr v hv)
  have eq : cut B R Q = (Q ∩ neighborhood B w).card := by
    unfold cut at zero ⊢
    rw [← sum_erase_add _ _ wr, zero, zero_add]
  refine ⟨w, wr, wl, by omega, eq, ?_⟩
  rw [card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨hv,vw⟩ := mem_inter.mp hv
  have pos : 1 < (Q ∩ neighborhood B w).card := by omega
  obtain ⟨d, hd, dc⟩ := exists_mem_ne pos c
  obtain ⟨dq, dw⟩ := mem_inter.mp hd


  have da : d ∈ A := by
    have h : d = a ∨ d = b ∨ d = c := by simpa only [mem_insert,mem_singleton] using dq
    rcases h with e | e | e
    · exact e ▸ t.ar
    · exact e ▸ t.br
    · exact (dc e).elim
  have vd : v ≠ d := fun e => (mem_sdiff.mp (mem_erase.mp hv).2).2 (e ▸ dq)
  have link := localLink B size linear degree x w (mem_sdiff.mp wl).1
    v (vr v hv) d da vd (mem_filter.mp vw).2 (mem_filter.mp dw).2
  have notv := outsideReg B size linear degree x tri a b c t v (mem_erase.mp hv).2 (vr v hv)
  exact card_ne_zero.mpr ⟨d, mem_inter.mpr ⟨dq, mem_filter.mpr ⟨mem_univ _,link⟩⟩⟩ notv


end Low
end Packing43
