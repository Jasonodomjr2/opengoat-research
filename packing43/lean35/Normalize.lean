import NormalDefs

/- Jasonodomjr2 with ChatGPT. Normalize a class in a packing array.
   Reorder the columns, then name the symbols in each noninitial column
   by the marked rows that use them. A five-row class leaves zero spare. -/
namespace Packing43.Normal
open Finset

theorem mem_graph_iff {w : Word} {c : Fin 7} {z : Fin 6} :
    (c, z) ∈ graph w ↔ w c = z := by
  simp [graph]

theorem graph_overlap (u v : Word) :
    agreements u v = (graph u ∩ graph v).card := by
  apply card_bij (fun c _ => (c, u c))
  · intro c hc
    exact mem_inter.mpr ⟨mem_graph_iff.mpr rfl, mem_graph_iff.mpr (mem_filter.mp hc).2.symm⟩
  · exact fun _ _ _ _ eq => congrArg Prod.fst eq
  · rintro ⟨c, z⟩ h
    obtain ⟨hu, hv⟩ := mem_inter.mp h
    have eq := mem_graph_iff.mp hu
    exact ⟨c, mem_filter.mpr ⟨mem_univ _, eq.trans (mem_graph_iff.mp hv).symm⟩, by simp [eq]⟩

theorem agreements_pos_iff {u v : Word} : agreements u v ≠ 0 ↔ ∃ c, u c = v c := by
  rw [agreements, card_ne_zero]
  simp [Finset.Nonempty]

theorem agree_unique {u v : Word} (h : agreements u v ≤ 1)
    {c d : Fin 7} (hc : u c = v c) (hd : u d = v d) : c = d :=
  card_le_one.mp h c (mem_filter.mpr ⟨mem_univ _, hc⟩) d (mem_filter.mpr ⟨mem_univ _, hd⟩)

private theorem chooseMarks (M : Finset Ix) (count : M.card = 6 ∨ M.card = 5) :
    ∃ u : Ix → Fin 6, Set.InjOn u ↑M ∧
      (M.card = 5 → ∀ i ∈ M, u i ≠ 0) ∧
      (∀ z : Fin 6, (z ≠ 0 ∨ M.card = 6) → ∃ i ∈ M, u i = z) := by
  let A := (univ : Finset (Fin 6)).filter (fun z => z ≠ 0 ∨ M.card = 6)
  have eq : M.card = A.card := by
    rcases count with n | n
    · simp [A, n]
    · have t : A = univ.erase 0 := by ext z; simp [A, n]
      rw [t, card_erase_of_mem (mem_univ _), card_fin, n]
  let e := equivOfCardEq eq
  let u := fun i => if hi : i ∈ M then (e ⟨i, hi⟩).val else (0 : Fin 6)
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i hi k hk he
    simp only [u, dite_true, show i ∈ M from hi, show k ∈ M from hk] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  · intro n i hi
    have m := (mem_filter.mp (e ⟨i, hi⟩).property).2
    simp only [u, hi, dite_true]
    exact m.resolve_right (by omega)
  · intro z hz
    let z' : ↥A := ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
    refine ⟨(e.symm z').val, (e.symm z').property, ?_⟩
    simp [u, z']

/- In a noninitial column, the marked symbols are all distinct. Assign them
   their row labels. At most one point remains, and it receives zero. -/
private theorem nameColumn (M : Finset Ix) (count : M.card = 6 ∨ M.card = 5)
    (u : Ix → Fin 6) (injU : Set.InjOn u ↑M) (nz : M.card = 5 → ∀ i ∈ M, u i ≠ 0)
    (P : Finset Pt) (six : P.card = 6)
    (f : Ix → Pt) (maps : ∀ i ∈ M, f i ∈ P) (injF : Set.InjOn f ↑M) :
    ∃ b : Pt → Fin 6, Set.InjOn b ↑P ∧ ∀ i ∈ M, b (f i) = u i := by
  let g := fun i : ↥M => f i.val
  let v := fun i : ↥M => u i.val
  have ig : Function.Injective g := fun i k h => Subtype.ext (injF i.property k.property h)
  let b := Function.extend g v (fun _ => 0)
  have label : ∀ i ∈ M, b (f i) = u i := fun i hi => ig.extend_apply v _ ⟨i, hi⟩
  have sub := image_subset_iff.mpr maps
  have left := card_sdiff_add_card_eq_card sub
  rw [card_image_of_injOn injF] at left
  have other : ∀ z ∈ P \ M.image f, b z = 0 ∧ M.card = 5 := by
    intro z hz
    have p := card_pos.mpr ⟨z, hz⟩
    refine ⟨Function.extend_apply' v _ _ ?_, by omega⟩
    rintro ⟨i, hi⟩
    exact (mem_sdiff.mp hz).2 (mem_image.mpr ⟨i.val, i.property, hi⟩)
  refine ⟨b, ?_, label⟩
  intro z hz w hw eq
  by_cases mz : z ∈ M.image f
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp mz
    rw [label i hi] at eq
    by_cases mw : w ∈ M.image f
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp mw
      rw [label k hk] at eq
      exact congrArg f (injU hi hk eq)
    · obtain ⟨zero, five⟩ := other w (mem_sdiff.mpr ⟨hw, mw⟩)
      exact (nz five i hi (eq.trans zero)).elim
  · have lz := mem_sdiff.mpr ⟨show z ∈ P from hz, mz⟩
    obtain ⟨zero, five⟩ := other z lz
    by_cases mw : w ∈ M.image f
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp mw
      rw [label k hk] at eq
      exact (nz five k hk (eq.symm.trans zero)).elim
    · exact card_le_one.mp (show (P \ M.image f).card ≤ 1 by omega)
        z lz w (mem_sdiff.mpr ⟨hw, mw⟩)

private theorem nameFirst (P : Finset Pt) (six : P.card = 6) (y : Pt) (hy : y ∈ P) :
    ∃ b : Pt → Fin 6, Set.InjOn b ↑P ∧ b y = 0 := by
  let e := equivFinOfCardEq six
  let r := Equiv.swap (e ⟨y, hy⟩) 0
  let b := fun z => if h : z ∈ P then r (e ⟨z, h⟩) else (0 : Fin 6)
  refine ⟨b, ?_, by simp [b, hy, r]⟩
  intro z hz w hw h
  simp only [b, show z ∈ P from hz, show w ∈ P from hw, dite_true] at h
  exact congrArg Subtype.val (e.injective (r.injective h))

variable (B : Blocks) (linear : ∀ i k, i ≠ k → (B i ∩ B k).card ≤ 1)
  (S : Finset Ix) (x y : Pt) (col : Pt → Fin 7)
  (avoid : ∀ i ∈ S, x ∉ B i)
  (width : ∀ c, (univ.filter fun z => z ≠ x ∧ col z = c).card = 6)
  (cover : ∀ i ∈ S, ∀ c, ((B i).filter fun z => col z = c).card = 1)
  (count : (cls B S y).card = 6 ∨ (cls B S y).card = 5)

private def group (c : Fin 7) : Finset Pt := univ.filter fun z => z ≠ x ∧ col z = c

include cover in
private theorem representatives :
    ∃ p : Ix → Fin 7 → Pt, ∀ i ∈ S, ∀ c, ∀ z, z ∈ B i ∧ col z = c ↔ z = p i c := by
  have existsRep : ∀ i : Ix, ∃ f : Fin 7 → Pt,
      i ∈ S → ∀ c, ∀ z, z ∈ B i ∧ col z = c ↔ z = f c := by
    intro i
    by_cases hi : i ∈ S
    · have h := fun c => card_eq_one.mp (cover i hi c)
      choose f hf using h
      refine ⟨f, fun _ c z => ?_⟩
      have eq := congrArg (fun P : Finset Pt => z ∈ P) (hf c)
      simpa only [mem_filter, mem_singleton] using (iff_of_eq eq)
    · exact ⟨fun _ => 0, fun h => (hi h).elim⟩
  choose p hp using existsRep
  exact ⟨p, hp⟩

variable (p : Ix → Fin 7 → Pt)
  (rep : ∀ i ∈ S, ∀ c, ∀ z, z ∈ B i ∧ col z = c ↔ z = p i c)

include linear rep in
private theorem markedInjective (zero : col y = 0) (c : Fin 7) (hc : c ≠ 0) :
    Set.InjOn (fun i => p i c) ↑(cls B S y) := by
  intro i hi k hk eq
  obtain ⟨hi, iy⟩ := mem_filter.mp hi
  obtain ⟨hk, ky⟩ := mem_filter.mp hk
  have u := (rep i hi c _).mpr rfl
  have v := (rep k hk c (p i c)).mpr eq
  by_contra ne
  have same := card_le_one.mp (linear i k ne) (p i c) (mem_inter.mpr ⟨u.1, v.1⟩)
    y (mem_inter.mpr ⟨iy, ky⟩)
  exact hc (u.2.symm.trans ((congrArg col same).trans zero))

include linear avoid width count rep in
private theorem labelColumns (yx : y ≠ x) (zero : col y = 0) :
    ∃ b : Fin 7 → Pt → Fin 6, (∀ c, Set.InjOn (b c) ↑(group x col c)) ∧ b 0 y = 0 ∧
      (∀ i ∈ cls B S y, ∀ c : Fin 6, b c.succ (p i c.succ) = b (Fin.succ 0) (p i (Fin.succ 0))) ∧
      (∀ z : Fin 6, z ≠ 0 ∨ (cls B S y).card = 6 →
        ∃ i ∈ cls B S y, b (Fin.succ 0) (p i (Fin.succ 0)) = z) := by
  obtain ⟨u, inj, nz, all⟩ := chooseMarks (cls B S y) count
  have ex : ∀ c : Fin 7, ∃ f : Pt → Fin 6, Set.InjOn f ↑(group x col c) ∧
      (c = 0 → f y = 0) ∧ (c ≠ 0 → ∀ i ∈ cls B S y, f (p i c) = u i) := by
    intro c
    by_cases h : c = 0
    · subst c
      obtain ⟨b, bi, by0⟩ := nameFirst (group x col 0) (width 0) y
        (mem_filter.mpr ⟨mem_univ _, yx, zero⟩)
      exact ⟨b, bi, fun _ => by0, fun hn => (hn rfl).elim⟩
    have maps : ∀ i ∈ cls B S y, p i c ∈ group x col c := by
      intro i hi
      have m := (mem_filter.mp hi).1
      have r := (rep i m c _).mpr rfl
      exact mem_filter.mpr ⟨mem_univ _, fun he => avoid i m (he ▸ r.1), r.2⟩
    obtain ⟨b, bi, marks⟩ := nameColumn _ count u inj nz _ (width c)
      (fun i => p i c) maps (markedInjective B linear S y col p rep zero c h)
    exact ⟨b, bi, fun he => (h he).elim, fun _ => marks⟩
  choose b hb using ex
  have marks := fun (c : Fin 6) => (hb c.succ).2.2 c.succ_ne_zero
  refine ⟨b, fun c => (hb c).1, (hb 0).2.1 rfl, ?_, ?_⟩
  · intro i hi c
    exact (marks c i hi).trans (marks 0 i hi).symm
  · intro z hz
    obtain ⟨i, hi, e⟩ := all z hz
    exact ⟨i, hi, (marks 0 i hi).trans e⟩

section Tails
variable (a : Table)
  (sparse : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → agreements (a i) (a k) ≤ 1)
  (num : (markSet a S).card = 6 ∨ (markSet a S).card = 5)
  (constant : ∀ i ∈ markSet a S, ∀ c, tail (a i) c = tail (a i) 0)
  (labels : ∀ z : Fin 6, (z ≠ 0 ∨ (markSet a S).card = 6) →
    ∃ i ∈ markSet a S, tail (a i) 0 = z)

include sparse num constant labels in
private theorem noRepeated :
    ∀ i ∈ S \ markSet a S, ∀ c d, tail (a i) c = tail (a i) d →
      c = d ∨ (tail (a i) c = 0 ∧ (markSet a S).card = 5) := by
  intro i hi c d h
  obtain ⟨si, mi⟩ := mem_sdiff.mp hi
  by_cases hz : tail (a i) c ≠ 0 ∨ (markSet a S).card = 6
  · obtain ⟨k, hk, z⟩ := labels _ hz
    have ne : i ≠ k := by rintro rfl; exact mi hk
    have small := sparse i si k (mem_filter.mp hk).1 ne
    have hc : a i c.succ = a k c.succ := (constant k hk c |>.trans z).symm
    have hd : a i d.succ = a k d.succ := h.symm.trans (constant k hk d |>.trans z).symm
    exact Or.inl (Fin.succ_inj.mp (agree_unique small hc hd))
  · push Not at hz
    exact Or.inr ⟨hz.1, num.resolve_left hz.2⟩

include sparse num constant labels in
private theorem makeNormalized : Normalized a S := by
  have distinct := noRepeated S a sparse num constant labels
  refine ⟨sparse, num, constant, labels, distinct, ?_⟩
  intro six
  apply filter_eq_self.mpr
  intro i hi c d h
  exact (distinct i hi c d h).resolve_right (fun bad => by omega)

/-- An outside row meets every marked row exactly when its tail is a permutation. -/
theorem Normalized.complete_iff (n : Normalized a S) (i : Ix) (hi : i ∈ S \ markSet a S) :
    Function.Injective (tail (a i)) ↔ ∀ k ∈ markSet a S, agreements (a i) (a k) ≠ 0 := by
  constructor
  · intro inj k hk
    obtain ⟨c, hc⟩ := Finite.surjective_of_injective inj (tail (a k) 0)
    exact agreements_pos_iff.mpr ⟨c.succ, hc.trans (n.constant k hk c).symm⟩
  · intro hits
    apply Finite.injective_iff_surjective.mpr
    intro z
    by_contra missing
    have nz : z ≠ 0 := by
      rintro rfl
      have inj : Function.Injective (tail (a i)) := by
        intro c d e
        exact (n.distinct i hi c d e).resolve_right (fun h => missing ⟨c, h.1⟩)
      exact missing (Finite.surjective_of_injective inj _)
    obtain ⟨k, hk, z'⟩ := n.labels z (Or.inl nz)
    obtain ⟨c, hc⟩ := agreements_pos_iff.mp (hits k hk)
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨d, rfl⟩
    · obtain ⟨si, mi⟩ := mem_sdiff.mp hi
      exact mi (mem_filter.mpr ⟨si, hc.trans (mem_filter.mp hk).2⟩)
    · exact missing ⟨d, hc.trans ((n.constant k hk d).trans z')⟩

end Tails

private theorem cellInjective (b : Fin 7 → Pt → Fin 6)
    (inj : ∀ c, Set.InjOn (b c) ↑(group x col c)) :
    Set.InjOn (fun z => (col z, b (col z) z)) ↑(univ.erase x) := by
  intro z hz w hw eq
  have p : col z = col w := congrArg Prod.fst eq
  have q : b (col z) z = b (col w) w := congrArg Prod.snd eq
  rw [← p] at q
  exact inj (col z) (mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hz).1, rfl⟩)
    (mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hw).1, p.symm⟩) q

include rep in
private theorem rowImages (b : Fin 7 → Pt → Fin 6) (i : Ix) (hi : i ∈ S) :
    (B i).image (fun z => (col z, b (col z) z)) = graph (fun c => b c (p i c)) := by
  ext q
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := mem_image.mp h
    apply mem_graph_iff.mpr
    exact congrArg (b (col z)) ((rep i hi _ _).mp ⟨hz, rfl⟩).symm
  · intro h
    obtain ⟨c, _, rfl⟩ := mem_image.mp h
    have t := (rep i hi c _).mpr rfl
    exact mem_image.mpr ⟨p i c, t.1, by simp [t.2]⟩

include avoid in
private theorem sourceSubset (i : Ix) (hi : i ∈ S) : B i ⊆ univ.erase x := by
  intro z hz
  exact mem_erase.mpr ⟨fun e => avoid i hi (e ▸ hz), mem_univ _⟩

variable (a : Table) (lab : Pt → Cell)
  (inj : Set.InjOn lab ↑(univ.erase x)) (marked : lab y = (0, 0))
  (rows : ∀ i ∈ S, (B i).image lab = graph (a i))

include avoid inj rows in
private theorem overlapEq (i : Ix) (hi : i ∈ S) (k : Ix) (hk : k ∈ S) :
    agreements (a i) (a k) = (B i ∩ B k).card := by
  have m := sourceSubset B S x avoid i hi
  have n := sourceSubset B S x avoid k hk
  have union : Set.InjOn lab (↑(B i) ∪ ↑(B k)) := by
    apply inj.mono
    intro z hz
    exact hz.elim (@m z) (@n z)
  have inter : Set.InjOn lab ↑(B i ∩ B k) := by
    apply inj.mono
    intro z hz
    exact m (mem_inter.mp hz).1
  rw [graph_overlap, ← rows i hi, ← rows k hk, ← image_inter_of_injOn _ _ union,
    card_image_of_injOn inter]

include avoid inj rows marked in
private theorem marksEq (yx : y ≠ x) : markSet a S = cls B S y := by
  apply filter_congr
  intro i hi
  rw [← mem_graph_iff, ← rows i hi, ← marked]
  constructor
  · intro h
    obtain ⟨z, hz, eq⟩ := mem_image.mp h
    have zy := inj (sourceSubset B S x avoid i hi hz)
      (mem_erase.mpr ⟨yx, mem_univ _⟩) eq
    exact zy ▸ hz
  · intro hy
    exact mem_image_of_mem _ hy

private theorem completeEq (norm : Normalized a S)
    (overlap : ∀ i ∈ S, ∀ k ∈ S, agreements (a i) (a k) = (B i ∩ B k).card)
    (m : markSet a S = cls B S y) :
    permutations a S = completeRows B S (cls B S y) := by
  rw [← m]
  apply filter_congr
  intro i hi
  rw [norm.complete_iff S a i hi]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  rw [overlap i (mem_sdiff.mp hi).1 k (mem_filter.mp hk).1]

private theorem costEq (overlap : ∀ i ∈ S, ∀ k ∈ S, agreements (a i) (a k) = (B i ∩ B k).card) :
    leave a S = edges2 B S := by
  refine sum_congr rfl ?_
  intro i hi
  congr 1
  refine filter_congr ?_
  intro k hk
  rw [overlap i hi k hk]

/-- The normalization preserves all intersections and the number of complete
   outside rows. A permutation of the original column names is recorded. -/
theorem canEncode : CanEncode := by
  intro B linear S x y col avoid width cover count
  have yx : y ≠ x := by
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (cls B S y).card by omega)
    obtain ⟨hi, m⟩ := mem_filter.mp hi
    exact fun e => avoid i hi (e ▸ m)
  let e := Equiv.swap (col y) 0
  let g := fun z => e (col z)
  have zero : g y = 0 := Equiv.swap_apply_left _ _
  have width' : ∀ c, (univ.filter fun z => z ≠ x ∧ g z = c).card = 6 := by
    intro c
    simp only [g, ← e.eq_symm_apply]
    exact width _
  have cover' : ∀ i ∈ S, ∀ c, ((B i).filter fun z => g z = c).card = 1 := by
    intro i hi c
    simp only [g, ← e.eq_symm_apply]
    exact cover i hi _
  obtain ⟨p, rep⟩ := representatives B S g cover'
  obtain ⟨b, binj, by0, constant, all⟩ :=
    labelColumns B linear S x y g avoid width' count p rep yx zero
  let lab : Pt → Cell := fun z => (g z, b (g z) z)
  let a : Table := fun i c => b c (p i c)
  have inj := cellInjective x g b binj
  have marked : lab y = (0, 0) := by simp [lab, zero, by0]
  have rows := rowImages B S g p rep b
  have overlap := overlapEq B S x avoid a lab inj rows
  have m := marksEq B S x y avoid a lab inj marked rows yx
  have norm : Normalized a S := by
    apply makeNormalized
    · intro i hi k hk ne
      rw [overlap i hi k hk]
      exact linear _ _ ne
    · rwa [m]
    · rw [m]
      exact constant
    · rw [m]
      exact all
  exact ⟨a, lab, norm, inj, ⟨e, fun _ _ => rfl⟩, marked, rows, overlap, m,
    costEq B S a overlap, completeEq B S y a norm overlap m⟩

end Packing43.Normal
