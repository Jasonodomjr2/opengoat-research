import NormalDefs
import High
import Retained

/- Jasonodomjr2 with ChatGPT. Two concrete finite statements on a 7 by 6 grid.
   No hypothesis in either search quantifies over a packing on 43 points. -/
namespace Packing43.Normal
open Finset

/-- The off-pencil blocks, including the retained rows. For each column other
than spare, a six-point group has already been used by a pencil block. -/
structure Lift (a : Table) (S T : Finset Ix) (spare : Fin 7)
    (D : Ix → Finset Cell) : Prop where
  sub : S ⊆ T
  total : T.card = 27
  extra : (T \ S).card = 6
  givenRows : ∀ i ∈ S, D i = graph (a i)
  sizes : ∀ i ∈ T, (D i).card = 7
  linear : ∀ i ∈ T, ∀ k ∈ T, i ≠ k → (D i ∩ D k).card ≤ 1
  columns : ∀ i ∈ T, ∀ c : Fin 7, c ≠ spare → ((D i).filter fun u => u.1 = c).card ≤ 1
  degrees : ∀ u : Cell, (T.filter fun i => u ∈ D i).card + (if u.1 = spare then 0 else 1) ≤ 6

/-- No 23-row normalized array with 11 or fewer unordered misses and the specified
permutation count. The disjoint-pair sum counts both orders. -/
def SearchA : Prop :=
  ∀ (a : Table) (S : Finset Ix), S.card = 23 → Normalized a S →
    11 ≤ (permutations a S).card → leave a S ≤ 22 → False

/-- No extension of 21 sparse rows with 12 or fewer unordered misses and
at least 10 outside permutations, for any omitted group. -/
def SearchB : Prop :=
  ∀ (a : Table) (S : Finset Ix), S.card = 21 → Normalized a S →
    10 ≤ (permutations a S).card → leave a S ≤ 24 →
    ∀ (T : Finset Ix) (spare : Fin 7) (D : Ix → Finset Cell), Lift a S T spare D → False

variable (B : Blocks) (size : ∀ i, (B i).card = 7)
  (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (cap : ∀ y, (pencil B y).card ≤ 6)
  (S : Finset Ix) (x y : Pt) (col : Pt → Fin 7) (a : Table) (lab : Pt → Cell)
  (enc : Encoding B S x y col a lab)

private theorem offAvoids (i : Ix) (hi : i ∈ off B x) : x ∉ B i := by
  exact fun m => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, m⟩)

include enc in
private theorem same (i : Ix) (hi : i ∈ off B x) (z : Pt) (hz : z ≠ x) :
    lab z ∈ (B i).image lab ↔ z ∈ B i := by
  refine ⟨?_, fun h => mem_image_of_mem lab h⟩
  intro hm
  obtain ⟨v, hv, e⟩ := mem_image.mp hm
  have vx : v ≠ x := fun eq => offAvoids B x i hi (eq ▸ hv)
  have h := enc.inj (mem_erase.mpr ⟨vx, mem_univ _⟩) (mem_erase.mpr ⟨hz, mem_univ _⟩) e
  exact h ▸ hv

include enc linear in
theorem imageLinear (i : Ix) (hi : i ∈ off B x) (k : Ix) (hk : k ∈ off B x) (ne : i ≠ k) :
    ((B i).image lab ∩ (B k).image lab).card ≤ 1 := by
  have sub : (B i).image lab ∩ (B k).image lab ⊆ (B i ∩ B k).image lab := by
    intro u hu
    obtain ⟨a₁,a₂⟩ := mem_inter.mp hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp a₁
    have vx : v ≠ x := fun eq => offAvoids B x i hi (eq ▸ hv)
    exact mem_image_of_mem _ (mem_inter.mpr ⟨hv, (same B S x y col a lab enc k hk v vx).mp a₂⟩)
  exact (card_le_card sub).trans (card_image_le.trans (linear i k ne))

include enc size linear cap in
theorem restore (hx : x ∈ reg B) (sub : S ⊆ off B x) (rows : S.card = 21)
    (columns : ∀ c : Fin 7, c ≠ Fin.last 6 → ∃ i ∈ pencil B x,
      ∀ z : Pt, z ≠ x → col z = c → z ∈ B i) :
    ∃ spare, Lift a S (off B x) spare (fun i => (B i).image lab) := by
  obtain ⟨e, label⟩ := enc.colEq
  let o := e (Fin.last 6)
  have fromPencil (c : Fin 7) (hne : c ≠ o) : ∃ k ∈ pencil B x,
      ∀ z : Pt, z ≠ x → (lab z).1 = c → z ∈ B k := by
    obtain ⟨k,hk,mem⟩ := columns (e.symm c) (by
      intro h; exact hne (by unfold o; rw [← h, Equiv.apply_symm_apply]))
    refine ⟨k,hk,fun z hz he => mem z hz ?_⟩
    exact e.injective (by rw [← label z hz, he, Equiv.apply_symm_apply])
  refine ⟨o, sub, offCard B x hx, ?_, enc.rows, ?_, imageLinear B linear S x y col a lab enc, ?_, ?_⟩
  · rw [card_sdiff_of_subset sub, offCard B x hx, rows]
  · intro i hi
    rw [card_image_of_injOn, size]
    apply enc.inj.mono
    intro z hz
    exact mem_erase.mpr ⟨fun e => offAvoids B x i hi (e ▸ hz), mem_univ _⟩
  · intro i hi c hne
    obtain ⟨k,hk,hp⟩ := fromPencil c hne
    have ne : i ≠ k := by rintro rfl; exact (mem_sdiff.mp hi).2 hk
    have s : ((B i).image lab).filter (fun u => u.1 = c) ⊆ (B i ∩ B k).image lab := by
      intro u hu
      obtain ⟨hm, he⟩ := mem_filter.mp hu
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hm
      have vx : v ≠ x := fun eq => offAvoids B x i hi (eq ▸ hv)
      exact mem_image_of_mem _ (mem_inter.mpr ⟨hv,hp v vx he⟩)
    exact (card_le_card s).trans (card_image_le.trans (linear i k ne))
  · intro u
    let F := (off B x).filter fun i => u ∈ (B i).image lab
    change F.card + (if u.1 = o then 0 else 1) ≤ 6
    rcases F.eq_empty_or_nonempty with hF | ⟨i,hi⟩
    · rw [hF,card_empty]; split <;> decide
    obtain ⟨hi', hm⟩ := mem_filter.mp hi
    obtain ⟨v, hv, he⟩ := mem_image.mp hm
    have vx : v ≠ x := fun eq => offAvoids B x i hi' (eq ▸ hv)
    have subF : F ⊆ pencil B v := by
      intro k hk
      obtain ⟨ho,huk⟩ := mem_filter.mp hk
      rw [← he] at huk
      exact mem_filter.mpr ⟨mem_univ _, (same B S x y col a lab enc k ho v vx).mp huk⟩
    split
    · exact (card_le_card subF).trans (cap v)
    · rename_i hno
      obtain ⟨k,hk,hp⟩ := fromPencil u.1 hno
      have ne : k ∉ F := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hk
      have kpv : k ∈ pencil B v := mem_filter.mpr ⟨mem_univ _,hp v vx (by rw [he])⟩
      have t := card_le_card (insert_subset kpv subF)
      rw [card_insert_of_notMem ne] at t
      exact t.trans (cap v)

include size in
theorem leaveEven (U : Finset Ix) : ∃ n, edges2 B U = 2 * n := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · exact ⟨0, by simp [edges2]⟩
    obtain ⟨n, hn⟩ := ih (U.erase i) (erase_ssubset hi)
    exact ⟨n + (U.filter fun k => (B i ∩ B k).card = 0).card, by
      rw [mul_add, ← hn, eraseEdges B size U i hi]⟩

include linear in
theorem atMostSix (arr : arrayAt B S x) : (cls B S y).card ≤ 6 := by
  obtain ⟨avoid, f, width, cover⟩ := arr
  let c : Fin 7 := if f y = 0 then 1 else 0
  have ne : f y ≠ c := by unfold c; split <;> omega
  let F := univ.filter fun z => z ≠ x ∧ f z = c
  let C := cls B S y
  have t := weightedIncidences F C B (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at t
  have point : ∀ z ∈ F, (C.filter (fun i => z ∈ B i)).card ≤ 1 := by
    intro z hz
    have zy : y ≠ z := fun eq => ne (by rw [eq, (mem_filter.mp hz).2.2])
    have sub : C.filter (fun i => z ∈ B i) ⊆ pencil B y ∩ pencil B z := by
      intro i hi
      obtain ⟨hm,hz⟩ := mem_filter.mp hi
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2⟩,
        mem_filter.mpr ⟨mem_univ _, hz⟩⟩
    exact (card_le_card sub).trans (dualLinear B linear y z zy)
  have row : ∀ i ∈ C, (F ∩ B i).card = 1 := by
    intro i hi
    have hs := (mem_filter.mp hi).1
    have he : F ∩ B i = (B i).filter (fun z => f z = c) := by
      ext z
      simp only [F, mem_filter, mem_inter, mem_univ, true_and]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨fun eq => avoid i hs (eq ▸ h.1), h.2⟩, h.1⟩⟩
    rw [he, cover _ hs]
  have u := sum_le_sum point
  rw [t, sum_congr rfl row] at u
  have hf : F.card = 6 := width c
  simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, hf] using u

theorem fromSearchA (encode : CanEncode) (run : SearchA) : lemmaA := by
  intro B S x sz lin n arr
  by_contra bad
  obtain ⟨m, he⟩ := leaveEven B sz S
  have small : edges2 B S ≤ 22 := by omega
  obtain ⟨y,hc⟩ := highClass22 B S x sz lin n arr small
  have cap := atMostSix B lin S x y arr
  have h56 : (cls B S y).card = 6 ∨ (cls B S y).card = 5 := by omega
  obtain ⟨avoid,col,width,cover⟩ := arr
  obtain ⟨a,lab,enc⟩ := encode B lin S x y col avoid width cover h56
  refine run a S n enc.norm ?_ (by rw [enc.cost]; exact small)
  rcases hc with hs | hf
  · have six : (markSet a S).card = 6 := by rw [enc.marks]; omega
    rw [enc.norm.full six, card_sdiff_of_subset (show markSet a S ⊆ S from filter_subset _ _), n, six]
    decide
  · rw [enc.complete]; exact hf.2

theorem fromSearchB (encode : CanEncode) (run : SearchB) : lemmaB := by
  intro B S x sz lin cap hx sub n bd y key
  obtain ⟨avoid,col,width,cover,_,columns⟩ := columnsAtKept B sz lin x hx
  have le : (cls B S y).card ≤ 6 :=
    (card_le_card (show cls B S y ⊆ pencil B y from filter_subset_filter _ (subset_univ _))).trans (cap y)
  unfold keyClass at key
  have h56 : (cls B S y).card = 6 ∨ (cls B S y).card = 5 := by omega
  obtain ⟨a,lab,enc⟩ := encode B lin S x y col (fun i hi => avoid i (sub hi)) width
    (fun i hi => cover i (sub hi)) h56
  have offSub : S ⊆ off B x := sub.trans (filter_subset _ _)
  obtain ⟨o,lift⟩ := restore B sz lin cap S x y col a lab enc hx offSub n columns
  refine run a S n enc.norm ?_ (by rw [enc.cost]; exact bd) _ o _ lift
  rcases key with hs | hf
  · have six : (markSet a S).card = 6 := by rw [enc.marks]; omega
    rw [enc.norm.full six, card_sdiff_of_subset (show markSet a S ⊆ S from filter_subset _ _), n, six]
    decide
  · rw [enc.complete]; exact hf.2

end Packing43.Normal
#print axioms Packing43.Normal.fromSearchA
#print axioms Packing43.Normal.fromSearchB
