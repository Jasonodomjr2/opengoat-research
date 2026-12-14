import WeakGraph
import WeakLow

/- Jasonodomjr2 with ChatGPT.
   A cut through the six missed points bounds each local degree. -/
namespace Packing43
open Finset Low

namespace High
variable (B : Blocks)
  (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ x, (pencil B x).card ≤ 6)
  (x : Pt) (hx : x ∈ reg B)
  (sp : ∀ y ∈ reg B, missed B x y →
     (neighborhood B x ∩ neighborhood B y).card ≤ 3)
  (tiny : ∀ i, j B x i ≤ 2)

set_option quotPrecheck false
local notation "N" => neighborhood B x
local notation "R" => (reg B ∩ N)

private theorem pointCut (S : Finset Pt) (z : Pt) :
    S.card ≤ (S ∩ neighborhood B z).card + ∑ i ∈ pencil B z, (S ∩ B i).card := by
  have t := weightedIncidences S (pencil B z) B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at t
  have hi : (∑ _v ∈ S, (1 : ℕ)) ≤ ∑ v ∈ S,
      ((if missed B z v then 1 else 0) + ((pencil B z).filter fun i => v ∈ B i).card) := by
    refine sum_le_sum ?_
    intro v _
    have eq : (pencil B z).filter (fun i => v ∈ B i) = pencil B z ∩ pencil B v := by
      ext i
      simp [pencil]
    rw [eq]
    unfold missed
    split <;> omega
  rw [sum_add_distrib, t, ← card_filter, filterMiss, sum_const,
    nsmul_eq_mul, Nat.cast_id, mul_one] at hi
  exact hi


/- A block cuts off up to three of these points. It can account for
at most j pairs with one point in each side of the cut. -/
include size linear cap hx tiny in
theorem cross (S T : Finset Pt) (dis : Disjoint S T) (uni : S ∪ T = N) :
    S.card * T.card + h B x ≤ cut B S T + 9 := by
  have hi := sum_le_sum (s := S) fun z _ => pointCut B T z
  have eq : (∑ z ∈ S, ∑ i ∈ pencil B z, (T ∩ B i).card) =
      ∑ i, (S ∩ B i).card * (T ∩ B i).card :=
    weightedIncidences S univ B (fun i => (T ∩ B i).card)
  rw [sum_add_distrib, eq, sum_const, nsmul_eq_mul, Nat.cast_id] at hi
  have charge : (∑ i, (S ∩ B i).card * (T ∩ B i).card) ≤ ∑ i, j B x i := by
    refine sum_le_sum ?_
    intro i _
    have e : (S ∩ B i).card + (T ∩ B i).card = (N ∩ B i).card := by
      have t : N ∩ B i = S ∩ B i ∪ T ∩ B i := by ext y; simp [← uni, or_and_right]
      rw [t, card_union_of_disjoint
        (dis.mono inter_subset_left inter_subset_left)]
    have li := tiny i
    unfold j at li ⊢
    have ar : ∀ p q : Fin 4, p.val + q.val ≤ 3 →
        p.val * q.val ≤ p.val + q.val - 1 := by decide
    rw [← e]
    exact ar ⟨(S ∩ B i).card, by omega⟩ ⟨(T ∩ B i).card, by omega⟩ (by simp only; omega)
  have sj := sumJ B size linear cap x hx
  have tot : ∑ i ∈ off B x, j B x i = ∑ i, j B x i :=
    sum_subset (subset_univ _) (fun i _ hi => outsideZero B x i hi)
  rw [tot] at sj
  unfold cut
  omega


include cap in
theorem regDef (P : Finset Pt) : P.card ≤ (P ∩ reg B).card + ∑ v ∈ P, deficit B v := by
  have t : (∑ _v ∈ P, (1 : ℕ)) ≤ ∑ v ∈ P,
      ((if v ∈ reg B then 1 else 0) + deficit B v) := by
    refine sum_le_sum ?_
    intro v _
    have ht := cap v
    unfold deficit
    split
    · omega
    · rename_i h
      simp [reg] at h
      omega
  rw [sum_add_distrib, sum_ite_mem _ _ (fun _ => 1)] at t
  simpa using t

include size linear cap hx tiny sp in
theorem triangle (y : Pt) (hy : y ∈ R) (big : 2 ≤ (N ∩ neighborhood B y).card) :
    regTriAt B x := by
  let A := N ∩ neighborhood B y
  let P := insert y A
  let Q := N \ P
  obtain ⟨yr, yn⟩ := mem_inter.mp hy
  have sub : P ⊆ N := insert_subset yn inter_subset_left
  have pc : P.card = A.card + 1 :=
    card_insert_of_notMem (fun he => Large.selfNotMissed B y yr (mem_inter.mp he).2)
  have dc : A.card ≤ 3 := sp y yr (mem_filter.mp yn).2
  have qc : Q.card + P.card = 6 :=
    (card_sdiff_add_card_eq_card sub).trans (sizeSix B size linear x hx)
  have t := cross B size linear cap x hx tiny Q P sdiff_disjoint (sdiff_union_of_subset sub)
  have bd : cut B Q P ≤ ∑ v ∈ Q, deficit B v := by
    refine sum_le_sum ?_
    intro z hz
    obtain ⟨zn, zp⟩ := mem_sdiff.mp hz
    have ne : y ≠ z := by rintro rfl; exact zp (mem_insert_self _ _)
    have cov : ¬ missed B y z :=
      fun m => zp (mem_insert_of_mem (mem_inter.mpr ⟨zn, mem_filter.mpr ⟨mem_univ _,m⟩⟩))
    have eq : P ∩ neighborhood B z = A ∩ neighborhood B z := by
      ext v
      by_cases vy : v = y
      · subst v
        simp [neighborhood, show ¬missed B z y from fun m => cov (missSym B _ _ m)]
      · simp [P, vy]
    rw [eq]
    exact localCommon B size linear cap x hx y hy z zn ne cov

  have splitSum : (∑ v ∈ Q, deficit B v) + (∑ v ∈ P, deficit B v) = h B x := sum_sdiff sub
  have rp := regDef B cap P
  simp only [Pt] at rp splitSum bd
  have big' : 2 ≤ A.card := big
  have lower : 3 ≤ (P ∩ reg B).card := by
    rcases show A.card = 2 ∨ A.card = 3 by omega with h2 | h3
    · have pq : P.card = 3 := by omega
      have qq : Q.card = 3 := by omega
      rw [pq, qq] at t
      omega
    · have pq : P.card = 4 := by omega
      have qq : Q.card = 2 := by omega
      rw [pq, qq] at t
      omega
  have yp : y ∈ P ∩ reg B := mem_inter.mpr ⟨mem_insert_self _ _, yr⟩
  have er := card_erase_of_mem yp
  obtain ⟨z,w,hz,hw,ne⟩ := one_lt_card_iff.mp
    (show 1 < ((P ∩ reg B).erase y).card by omega)
  have get (u : Pt) (hu : u ∈ (P ∩ reg B).erase y) : u ∈ R ∧ missed B y u := by
    obtain ⟨un, up⟩ := mem_erase.mp hu
    obtain ⟨pu, ur⟩ := mem_inter.mp up
    have au := (mem_insert.mp pu).resolve_left un
    exact ⟨mem_inter.mpr ⟨ur, sub pu⟩, (mem_filter.mp (mem_inter.mp au).2).2⟩
  obtain ⟨zr, yz⟩ := get _ hz
  obtain ⟨wr, yw⟩ := get _ hw
  refine ⟨y,hy,z,zr,w,wr,yz,yw,?_⟩
  by_contra cov
  have hq := localCommon B size linear cap x hx z zr w (mem_inter.mp wr).2 ne cov
  have wp : (pencil B w).card = 6 := (mem_filter.mp (mem_inter.mp wr).1).2
  have p : 0 < ((N ∩ neighborhood B z) ∩ neighborhood B w).card :=
    card_pos.mpr ⟨y,mem_inter.mpr ⟨mem_inter.mpr ⟨yn,
      mem_filter.mpr ⟨mem_univ _,missSym B _ _ yz⟩⟩,
      mem_filter.mpr ⟨mem_univ _,missSym B _ _ yw⟩⟩⟩
  rw [deficit, wp] at hq
  omega


include size linear cap hx sp tiny in
theorem noTri (large : 4 ≤ h B x) : ¬ regTriAt B x := by
  rintro ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩
  have ne (v : Pt) (hv : v ∈ R) (w : Pt) (m : missed B v w) : v ≠ w := by
    rintro rfl
    exact Large.selfNotMissed B v (mem_inter.mp hv).1 (mem_filter.mpr ⟨mem_univ _,m⟩)
  have nab := ne a ha b ab
  have nac := ne a ha c ac
  have nbc := ne b hb c bc
  let P : Finset Pt := {a,b,c}
  let Q := N \ P
  have pr : P ⊆ R := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have pn : P ⊆ N := pr.trans inter_subset_right
  have p3 : P.card = 3 := by simp [P,nab,nac,nbc]
  have qc : Q.card + P.card = 6 :=
    (card_sdiff_add_card_eq_card pn).trans (sizeSix B size linear x hx)
  have t := cross B size linear cap x hx tiny P Q disjoint_sdiff_self_right
    (union_sdiff_of_subset pn)
  have clique : ∀ y ∈ P, P.erase y ⊆ neighborhood B y := by
    intro y hy z hz
    have e (u v : Pt) : u ∈ neighborhood B v ↔ missed B v u := by simp [neighborhood]
    simp [P] at hy hz
    rw [e]
    have ba := missSym B _ _ ab
    have ca := missSym B _ _ ac
    have cb := missSym B _ _ bc
    rcases hy with rfl | rfl | rfl <;> rcases hz.2 with rfl | rfl | rfl <;> first | assumption | exact False.elim (hz.1 rfl)

  have d : Disjoint P Q := disjoint_sdiff_self_right
  have cb : cut B P Q ≤ P.card * 1 := by
    refine cutBound B _ _ _ ?_
    intro y hy
    obtain ⟨yr,yn⟩ := mem_inter.mp (pr hy)
    have hq := sp y yr (mem_filter.mp yn).2
    have ne : P.erase y ∪ (Q ∩ neighborhood B y) ⊆ N ∩ neighborhood B y :=
      union_subset (subset_inter ((erase_subset _ _).trans pn) (clique y hy))
        (inter_subset_inter sdiff_subset (Subset.refl _))
    have v := (card_le_card ne).trans hq
    rw [card_union_of_disjoint (d.mono (erase_subset _ _) inter_subset_left),
      card_erase_of_mem hy] at v
    omega
  have q3 : Q.card = 3 := by omega
  rw [p3,q3] at t
  omega


include size linear cap hx sp tiny in
theorem leaf (large : 4 ≤ h B x) :
    5 ≤ h B x ∧ (R).card ≤ 1 ∧
      ∀ y ∈ R, (N ∩ neighborhood B y).card = 1 := by
  have small (y : Pt) (hy : y ∈ R) : (N ∩ neighborhood B y).card ≤ 1 := by
    by_contra h
    exact noTri B size linear cap x hx sp tiny large
      (triangle B size linear cap x hx sp tiny y hy (by omega))
  have one : (R).card ≤ 1 := by
    by_contra bad
    obtain ⟨P,sub,p⟩ := exists_subset_card_eq (show 2 ≤ (R).card by omega)
    have pn : P ⊆ N := sub.trans inter_subset_right
    have qc : (N \ P).card + P.card = 6 :=
      (card_sdiff_add_card_eq_card pn).trans (sizeSix B size linear x hx)
    have t := cross B size linear cap x hx tiny P (N \ P) disjoint_sdiff_self_right
      (union_sdiff_of_subset pn)
    have bound := cutBound B P (N \ P) 1 fun y hy =>
      (card_le_card (inter_subset_inter sdiff_subset (Subset.refl _))).trans (small y (sub hy))
    rw [p, show (N \ P).card = 4 by omega] at t
    omega
  have cn := regDef B cap N
  rw [inter_comm, sizeSix B size linear x hx] at cn
  change 6 ≤ (R).card + h B x at cn
  refine ⟨by omega, one, ?_⟩
  intro y hy
  have yn := (mem_inter.mp hy).2
  have sub : ({y} : Finset Pt) ⊆ N := singleton_subset_iff.mpr yn
  have t := cross B size linear cap x hx tiny {y} (N \ {y}) disjoint_sdiff_self_right
    (union_sdiff_of_subset sub)
  have qc := card_sdiff_add_card_eq_card sub
  rw [sizeSix B size linear x hx, card_singleton] at qc
  rw [card_singleton, cut, sum_singleton] at t
  have lo : ((N \ {y}) ∩ neighborhood B y).card ≤ (N ∩ neighborhood B y).card :=
    card_le_card (inter_subset_inter sdiff_subset (Subset.refl _))
  have := small y hy
  omega


include size linear cap hx sp tiny in
theorem high (large : 4 ≤ h B x) (pos : ∀ y, 1 ≤ (pencil B y).card)
    (short : delta B x ≤ 1) : nearHi B x := by
  obtain ⟨five,one,pair⟩ := leaf B size linear cap x hx sp tiny large
  have b := weakPairIdentity B size linear cap pos x hx
  have ch := chooseDelta B x (by omega)
  rw [ite_eq_right (show delta B x ≠ 2 by omega)] at ch
  change 2 * (6 + h B x) = cut B N N + 2 * ∑ i, (j B x i).choose 2 at b
  have mass : 20 ≤ cut B N N := by omega
  let L := N \ reg B
  have dis : Disjoint R L := disjoint_left.mpr fun _ hu hv =>
    (mem_sdiff.mp hv).2 (mem_inter.mp hu).1
  have union : R ∪ L = N := by
    ext y
    simp only [L, mem_union, mem_inter, mem_sdiff]
    constructor
    · exact fun h => h.elim And.right And.left
    · intro h; by_cases yr : y ∈ reg B
      · exact Or.inl ⟨yr,h⟩
      · exact Or.inr ⟨h,yr⟩
  have q := cutSplit B N R L dis union
  have r := cutSum B N R L dis union R
  rw [swapCut B N R, swapCut B L R] at r
  have single := cutBound B R N 1 fun y hy => (pair y hy).le
  refine ⟨five,one,pair,?_⟩
  change 18 ≤ cut B L L
  omega

/- If h = 3, no clique is present and all j are at most two, then
every regular neighbor has degree ≤1. Three or fewer other vertices
cannot account for the remaining edges. -/
include size linear cap hx sp tiny in
theorem noThree (three : h B x = 3)
    (pos : ∀ y, 1 ≤ (pencil B y).card)
    (del : delta B x ≤ 2) (no : ¬ regTriAt B x) : False := by
  have small (y : Pt) (hy : y ∈ R) : (N ∩ neighborhood B y).card ≤ 1 := by
    by_contra h
    exact no (triangle B size linear cap x hx sp tiny y hy (by omega))
  have ch : (∑ i, (j B x i).choose 2) ≤ delta B x := by
    rw [deltaAll]
    refine sum_le_sum ?_
    intro i _
    have test : ∀ n : Fin 3, n.val.choose 2 ≤ n.val - 1 := by decide
    exact test ⟨_, Nat.lt_succ_of_le (tiny i)⟩

  have b := weakPairIdentity B size linear cap
    pos x hx
  change 2 * (6 + h B x) = cut B N N + 2 * ∑ i, (j B x i).choose 2 at b
  have mass : 14 ≤ cut B N N := by omega
  let L := N \ (R)
  have dis : Disjoint R L := disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hv).2 hu
  have sub : R ⊆ N := inter_subset_right
  have union : R ∪ L = N := union_sdiff_of_subset sub
  have q := cutSplit B N R L dis union
  have r := cutSum B N R L dis union R
  rw [swapCut B N R, swapCut B L R] at r
  have single := cutBound B R N 1 small
  have count : L.card + (R).card = 6 :=
    (card_sdiff_add_card_eq_card sub).trans (sizeSix B size linear x hx)
  have low := weakPairs B size linear pos L
  change cut B L L + _ + L.card = L.card * L.card at low
  have rg := regDef B cap N
  rw [inter_comm, sizeSix B size linear x hx] at rg
  change 6 ≤ (R).card + h B x at rg
  rcases show L.card = 0 ∨ L.card = 1 ∨ L.card = 2 ∨ L.card = 3 by omega with u|u|u|u <;>
    rw [u] at low <;> omega

end High
end Packing43

