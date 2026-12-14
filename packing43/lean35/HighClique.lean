import Four
import WeakDefs

/- Jasonodomjr2 with ChatGPT. Exclude any weight-three regular point
inside a four-clique without imposing a lower bound on all degrees. -/
namespace Packing43
open Finset
namespace HighClique

variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
  (cap : ∀ x, (pencil B x).card ≤ 6)
  (spare : ∀ x ∈ reg B, 21 ≤ (kept B x).card → ∀ y ∈ reg B, missed B x y →
      (neighborhood B x ∩ neighborhood B y).card ≤ 3)

theorem irr (x : Pt) (hx : x ∈ reg B) : ¬ missed B x x := by
  have := (mem_filter.mp hx).2
  simp [missed,this]

private def partialClique (B : Blocks) (T : Finset Pt) : Prop :=
  T ⊆ reg B ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → missed B x y

private theorem addClique {T : Finset Pt} (weak : partialClique B T)
    {y : Pt} (regy : y ∈ reg B) (all : ∀ x ∈ T, missed B x y) :
    partialClique B (insert y T) := by
  refine ⟨insert_subset regy weak.1, ?_⟩
  intro a ha b hb ab
  rcases mem_insert.mp ha with rfl | ha1 <;> rcases mem_insert.mp hb with rfl | hb
  · exact (ab rfl).elim
  · exact missSym B _ _ (all b hb)
  · exact all _ ha1
  · exact weak.2 _ ha1 _ hb ab

private theorem maximalClique (T : Finset Pt) (weak : partialClique B T) :
    ∃ C : Finset Pt, Clique B C ∧ T ⊆ C ∧ T.card ≤ C.card := by
  classical
  let family := (univ : Finset (Finset Pt)).filter (fun C => partialClique B C ∧ T ⊆ C)
  have tm : T ∈ family := mem_filter.mpr ⟨mem_univ _, weak, Subset.refl _⟩
  obtain ⟨C, hc, hm⟩ := exists_max_image family card ⟨T, tm⟩
  obtain ⟨pc,tc⟩ := (mem_filter.mp hc).2
  refine ⟨C, ⟨pc.1, pc.2, ?_⟩, tc, hm T tm⟩
  intro y hyr hy
  by_contra h
  have all : ∀ x ∈ C, missed B x y := by
    intro x hx
    by_contra m
    exact h ⟨x, hx, m⟩
  have le := hm (insert y C) (mem_filter.mpr ⟨mem_univ _, addClique B pc hyr all, tc.trans (subset_insert y _)⟩)
  rw [card_insert_of_notMem hy] at le
  omega

theorem large (x : Pt) (hx : x ∈ reg B) (tri : regTriAt B x) :
    ∃ C : Finset Pt, Clique B C ∧ x ∈ C ∧ 4 ≤ C.card ∧ C.card ≤ 5 := by
  obtain ⟨y,hy,z,hz,w,hw,yz,yw,zw⟩ := tri
  obtain ⟨hy,yn⟩ := mem_inter.mp hy
  obtain ⟨hz,zn⟩ := mem_inter.mp hz
  obtain ⟨hw,wn⟩ := mem_inter.mp hw
  have xy := (mem_filter.mp yn).2
  have xz := (mem_filter.mp zn).2
  have xw := (mem_filter.mp wn).2
  have ne (a b : Pt) (ar : a ∈ reg B) (m : missed B a b) : a ≠ b :=
    fun eq => irr B a ar (eq ▸ m)
  have h : partialClique B {x,y,z,w} := by
    refine addClique B ?_ hx ?_
    · refine addClique B ?_ hy ?_
      · refine addClique B ?_ hz ?_
        · exact ⟨singleton_subset_iff.mpr hw, by
            intro a ha b hb ab
            exact (ab ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim⟩
        · simpa only [mem_singleton, forall_eq] using missSym B _ _ zw
      · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨missSym B _ _ yz, missSym B _ _ yw⟩
    · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨missSym B _ _ xy, missSym B _ _ xz, missSym B _ _ xw⟩
  obtain ⟨C, hc, inc, le⟩ := maximalClique B _ h
  have e : ({x,y,z,w} : Finset Pt).card = 4 := by
    simp [ne x y hx xy, ne x z hx xz, ne x w hx xw, ne y z hy yz, ne y w hy yw, ne z w hz zw]
  have := exteriorCard B C hc
  exact ⟨C, hc, inc (mem_insert_self _ _), e ▸ le, by omega⟩


variable (C : Finset Pt) (cl : Clique B C)
include size linear cl in
theorem cardW (x : Pt) (hx : x ∈ C) : (wSet B C x).card + C.card = 7 := by
  have h : neighborhood B x ∩ C = C.erase x := by
    ext y
    rw [mem_inter, mem_erase]
    constructor
    · rintro ⟨hy, hc⟩
      exact ⟨fun e => irr B x (cl.reg hx) (e ▸ (mem_filter.mp hy).2), hc⟩
    · rintro ⟨hn, hc⟩
      exact ⟨mem_filter.mpr ⟨mem_univ _, cl.miss x hx y hc hn.symm⟩, hc⟩
  have h2 := card_sdiff_add_card_inter (neighborhood B x) C
  rw [h, sizeSix B size linear x (cl.reg hx), card_erase_of_mem hx] at h2
  have := card_pos.mpr ⟨x, hx⟩
  unfold wSet
  omega


include size linear cap spare in
theorem broad (x : Pt) (hx : x ∈ reg B) (y : Pt) (hy : y ∈ reg B)
    (m : missed B x y) (big : 3 ≤ h B x) :
    (neighborhood B x ∩ neighborhood B y).card ≤ 3 :=
  spare x hx (by rw [keptCard B size linear cap x hx]; omega) y hy m

include size linear cap spare cl in
theorem shared (x y : Pt) (hx : x ∈ C) (hy : y ∈ C) (xy : x ≠ y)
    (big : 3 ≤ h B x) : (wSet B C x ∩ wSet B C y).card + C.card ≤ 5 := by
  have bound := broad B size linear cap spare x (cl.reg hx) y (cl.reg hy) (cl.miss x hx y hy xy) big
  let T := (C.erase x).erase y
  have ct : T.card = C.card - 1 - 1 := by
    rw [show T = (C.erase x).erase y from rfl, card_erase_of_mem (mem_erase.mpr ⟨xy.symm, hy⟩),
      card_erase_of_mem hx]
  let N := neighborhood B x ∩ neighborhood B y
  have sub : T ⊆ N ∩ C := by
    intro t ht
    obtain ⟨ny, hh⟩ := mem_erase.mp ht
    obtain ⟨nx, ct⟩ := mem_erase.mp hh
    exact mem_inter.mpr ⟨mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, cl.miss x hx t ct nx.symm⟩,
       mem_filter.mpr ⟨mem_univ _, cl.miss y hy t ct ny.symm⟩⟩, ct⟩
  have hsub := card_le_card sub
  have heq : wSet B C x ∩ wSet B C y = N \ C := by
    ext z
    simp only [wSet, N, mem_inter, mem_sdiff]
    exact ⟨fun a => ⟨⟨a.1.1, a.2.1⟩, a.1.2⟩, fun a => ⟨⟨a.1.1, a.2⟩, a.1.2, a.2⟩⟩
  rw [heq]
  have := card_sdiff_add_card_inter N C
  change N.card ≤ 3 at bound
  omega


include size linear cap cl in
theorem needed (x : Pt) (hx : x ∈ C) (three : h B x = 3)
    (lo : 4 ≤ C.card) (hi : C.card ≤ 5) :
    ∃ y ∈ C, x ≠ y ∧ 1 ≤ (wSet B C x ∩ wSet B C y).card := by
  by_contra none
  let W := wSet B C x
  have le (t : Pt) (ht : t ∈ W) :
      (exterior B C ∩ pencil B t).card + deficit B t + C.card ≤ 7 := by
    have tc := (mem_sdiff.mp ht).2
    have one : insideMiss B C t ≤ 1 := by
      apply le_trans (b := ({x} : Finset Pt).card) _ (card_singleton _).le
      apply card_le_card
      intro y hy
      obtain ⟨yc,ty⟩ := mem_inter.mp hy
      apply mem_singleton.mpr
      by_contra yx
      exact none ⟨y,yc,Ne.symm yx,one_le_card.mpr ⟨t,mem_inter.mpr ⟨ht,
        (memWSet B C y t).mpr ⟨tc,(mem_filter.mp ty).2⟩⟩⟩⟩
    have eq := outsideDegreeEq B linear C cl t tc
    have := cap t
    unfold deficit
    unfold outsideDegree at eq
    omega
  have sum := sum_le_card_nsmul W
    (fun t => (exterior B C ∩ pencil B t).card + deficit B t + C.card) 7 le
  rw [sum_add_distrib,sum_add_distrib,sum_const] at sum
  simp only [nsmul_eq_mul,Nat.cast_id] at sum
  have weight : (∑ t ∈ W, deficit B t) = 3 := (wSetWeight B C cl x).trans three
  have need : (exterior B C).card ≤ ∑ t ∈ W, (exterior B C ∩ pencil B t).card :=
    Four.cover B (Four.hits B size linear C cl x hx)
  have eq : W.card + C.card = 7 := cardW B size linear C cl x hx
  have e := exteriorCard B C cl
  have cases : C.card = 4 ∨ C.card = 5 := by omega
  rcases cases with c | c <;> rw [c] at sum <;> omega


include size linear cap spare cl in
theorem different (four : C.card = 4)
    (i j : Pt) (hi : i ∈ C) (hj : j ∈ C) (ij : i ≠ j) :
    (wSet B C i ∩ wSet B C j).card ≤ 2 := by
  by_contra bad
  have ti : (wSet B C i).card = 3 := by have := cardW B size linear C cl i hi; omega
  have left : wSet B C i ∩ wSet B C j = wSet B C i :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  have low (t : Pt) (ht : t ∈ wSet B C i) : 1 ≤ deficit B t := by
    have tj : t ∈ wSet B C j :=
      (mem_inter.mp (show t ∈ wSet B C i ∩ wSet B C j by rw [left]; exact ht)).2
    have notReg := Four.sharedLow B size linear C cl i j hi hj ij t ht tj
    have small : (pencil B t).card ≠ 6 := fun e => notReg (mem_filter.mpr ⟨mem_univ _,e⟩)
    have := cap t
    unfold deficit
    omega
  have high := card_nsmul_le_sum (wSet B C i) (deficit B) 1 low
  rw [ti,wSetWeight B C cl] at high
  have up := shared B size linear cap spare C cl i j hi hj ij
    (by simpa using high)
  omega


/- For either triples on nine blocks or pairs on four blocks, if
distinct sets intersect then some point belongs to all the sets. -/
include linear in
theorem commonPoint (X : Finset Ix) (P : Pt → Finset Pt) (n : ℕ)
    (range : n = 2 ∨ n = 3) (large : n * n ≤ X.card)
    (sz : ∀ i ∈ C, (P i).card = n) (hit : ∀ i ∈ C, Four.Hits B X (P i))
    (i j : Pt) (hi : i ∈ C) (hj : j ∈ C)
    (lower : 1 ≤ (P i ∩ P j).card) (upper : (P i ∩ P j).card < n) :
    ∃ y, ∀ k ∈ C, y ∈ P k := by
  by_contra none
  let S := P i ∩ P j
  have le : ∀ y ∈ S, (X ∩ pencil B y).card ≤ n := by
    intro y _
    by_contra bad
    apply none
    refine ⟨y,?_⟩
    intro k hk
    by_contra absent
    have bound := Four.pointBound B linear (hit k hk) absent
    rw [sz k hk] at bound
    exact bad bound
  have t := Four.overlapBound B linear (hit i hi) (hit j hj)
  rw [sz i hi, sz j hj] at t
  have h := sum_le_card_nsmul S (fun y => (X ∩ pencil B y).card) n le
  simp only [nsmul_eq_mul,Nat.cast_id] at h
  have lo : n * n ≤ S.card * n + (n - S.card) * (n - S.card) :=
    large.trans (t.trans (Nat.add_le_add_right h _))
  change 1 ≤ S.card at lower
  change S.card < n at upper
  have cases : S.card = 1 ∨ S.card = 2 := by omega
  rcases cases with e | e <;> rcases range with f | f <;> rw [e,f] at lo <;> omega


include size linear cap spare cl in
theorem contradiction (i j : Pt) (hi : i ∈ C) (hj : j ∈ C) (ij : i ≠ j)
    (three : h B i = 3) (ov : 1 ≤ (wSet B C i ∩ wSet B C j).card)
    (lo : 4 ≤ C.card) : False := by
  have bound := shared B size linear cap spare C cl i j hi hj ij three.ge
  have four : C.card = 4 := by omega
  have triple (t : Pt) (ht : t ∈ C) : (wSet B C t).card = 3 := by
    have := cardW B size linear C cl t ht
    omega
  obtain ⟨w,hw⟩ := one_le_card.mp ov
  obtain ⟨wi,wj⟩ := mem_inter.mp hw
  have nine := Four.nine B C cl four
  have over := one_le_card.mpr (show (wSet B C i ∩ wSet B C j).Nonempty from
    ⟨w,mem_inter.mpr ⟨wi,wj⟩⟩)
  obtain ⟨y,all⟩ := commonPoint B linear C (exterior B C) (wSet B C) 3 (Or.inr rfl)
    (by omega) (triple) (Four.hits B size linear C cl)
    i j hi hj over (Nat.lt_succ_of_le (different B size linear cap spare C cl four i j hi hj ij))
  let X := Four.avoid B (exterior B C) y
  let P := fun k => (wSet B C k).erase y
  have large : 4 ≤ X.card := by
    have eq : X.card + (exterior B C ∩ pencil B y).card = (exterior B C).card :=
      Four.avoidCard B (exterior B C) y
    have deg := Four.universalDegree B linear C cl y all ⟨i,hi⟩
    have low := Four.sharedLow B size linear C cl i j hi hj ij y (all i hi) (all j hj)
    have ne : (pencil B y).card ≠ 6 := fun e => low (mem_filter.mpr ⟨mem_univ _,e⟩)
    have le := cap y
    omega
  have two (k : Pt) (hk : k ∈ C) : (P k).card = 2 := by
    unfold P
    rw [card_erase_of_mem (all k hk), triple k hk]
  have hit (k : Pt) (hk : k ∈ C) : Four.Hits B X (P k) :=
    Four.avoidHits B (Four.hits B size linear C cl k hk) y
  have sep : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint (P a) (P b) := by
    intro a ha b hb ab
    apply disjoint_left.mpr
    intro z za zb
    have sub : P a ∩ P b ⊆ (wSet B C a ∩ wSet B C b).erase y := by
      intro v hv
      obtain ⟨va,vb⟩ := mem_inter.mp hv
      exact mem_erase.mpr ⟨(mem_erase.mp va).1,mem_inter.mpr
        ⟨(mem_erase.mp va).2,(mem_erase.mp vb).2⟩⟩
    have ud := card_le_card sub
    rw [card_erase_of_mem (mem_inter.mpr ⟨all a ha,all b hb⟩)] at ud
    have up := different B size linear cap spare C cl four a b ha hb ab
    obtain ⟨v,hv⟩ := commonPoint B linear C X P 2 (Or.inl rfl) large two hit a b ha hb
      (one_le_card.mpr ⟨z,mem_inter.mpr ⟨za,zb⟩⟩) (by omega)
    have low2 : 1 < (wSet B C i ∩ wSet B C j).card :=
      one_lt_card_iff.mpr ⟨v,y,
        mem_inter.mpr ⟨(mem_erase.mp (hv i hi)).2,(mem_erase.mp (hv j hj)).2⟩,
        mem_inter.mpr ⟨all i hi,all j hj⟩,(mem_erase.mp (hv i hi)).1⟩
    omega
  exact (Nat.not_lt_of_ge large) (Four.binaryBound B linear C four X P two hit sep)

end HighClique

theorem excludeHighClique (B : Blocks)
    (size : ∀ i, (B i).card = 7)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (cap : ∀ x, (pencil B x).card ≤ 6)
    (spare : ∀ x ∈ reg B, 21 ≤ (kept B x).card → ∀ y ∈ reg B, missed B x y →
      (neighborhood B x ∩ neighborhood B y).card ≤ 3)
    (x : Pt) (hx : x ∈ reg B) (three : h B x = 3) (tri : regTriAt B x) : False := by
  obtain ⟨C,cl,xc,lo,hi⟩ := HighClique.large B x hx tri
  obtain ⟨y,yc,xy,over⟩ := HighClique.needed B size linear cap C cl x xc three lo hi
  exact HighClique.contradiction B size linear cap spare C cl x y xc yc xy three over lo

end Packing43
#print axioms Packing43.excludeHighClique
