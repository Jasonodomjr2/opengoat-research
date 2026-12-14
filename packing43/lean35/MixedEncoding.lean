import MixedDefs
import MixedChart

/- Jasonodomjr2 with ChatGPT. Encode the non-core part of each
   exterior block as a chart and retain all intersections. -/
namespace Packing43.Mixed
open Finset Seeds
namespace Grid
variable {B : Blocks} {x y u v : Pt} (G : Grid B x y u v)

def code (z : Pt) : Fin 38 :=
  if z = u then 36 else if z = v then 37 else loc (G.pos z).1 (G.pos z).2

def raw (B : Blocks) (x y : Pt) (i : Ix) := B i \ core B x y

def coded (i : Ix) := (raw B x y i).image G.code

@[simp] theorem code_u : G.code u = 36 := by simp [code]
@[simp] theorem code_v : G.code v = 37 := by simp [code,G.spec.ne.symm]

theorem cell_raw {i : Ix} (h : (core B x y ∩ B i).card ≠ 0) :
    cells B x y u i = raw B x y i := ite_eq_right h

theorem raw_full {i : Ix} (h : (core B x y ∩ B i).card = 0) :
    raw B x y i = B i := by
  ext z
  simp only [raw,mem_sdiff,and_iff_left_iff_imp]
  exact fun hz hw => notMem_empty z ((card_eq_zero.mp h) ▸ mem_inter.mpr ⟨hw,hz⟩)

theorem to_cell {i : Ix} {z : Pt} (hz : z ∈ raw B x y i) (ne : z ≠ u) :
    z ∈ cells B x y u i := by
  unfold cells
  split
  · exact mem_erase.mpr ⟨ne,(mem_sdiff.mp hz).1⟩
  · exact hz

theorem same_code {i j : Ix} (hi : i ∈ rows B x y u v) (hj : j ∈ rows B x y u v)
    {z w : Pt} (hz : z ∈ raw B x y i) (hw : w ∈ raw B x y j) (eq : G.code z = G.code w) :
    z = w := by
  have lm := loc_small (G.pos z).1 (G.pos z).2
  have rm := loc_small (G.pos w).1 (G.pos w).2
  by_cases zu : z = u
  · by_cases wu : w = u
    · exact zu.trans wu.symm
    simp only [code,ite_eq_left zu,ite_eq_right wu] at eq
    split at eq <;> omega
  by_cases wu : w = u
  · simp only [code,ite_eq_right zu,ite_eq_left wu] at eq
    split at eq <;> omega
  by_cases zv : z = v
  · by_cases wv : w = v
    · exact zv.trans wv.symm
    simp only [code,ite_eq_right zu,ite_eq_right wu,ite_eq_left zv,ite_eq_right wv] at eq
    omega
  by_cases wv : w = v
  · simp only [code,ite_eq_right zu,ite_eq_right wu,ite_eq_right zv,ite_eq_left wv] at eq
    omega
  simp only [code,ite_eq_right zu,ite_eq_right wu,ite_eq_right zv,ite_eq_right wv] at eq
  have hz' := to_cell (u := u) hz zu
  apply G.inj i hi z hz' j hj w (to_cell hw wu) (Prod.ext (loc_inj eq).1 (loc_inj eq).2)
  exact fun h => ((G.hole i hi z hz').mp h).elim zu zv

theorem coded_inter {i j : Ix} (hi : i ∈ rows B x y u v) (hj : j ∈ rows B x y u v) :
    (G.coded i ∩ G.coded j).card = ((B i ∩ B j) \ core B x y).card := by
  have e : G.coded i ∩ G.coded j = ((B i ∩ B j) \ core B x y).image G.code := by
    ext p
    constructor
    · intro hp
      obtain ⟨ha,hb⟩ := mem_inter.mp hp
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      obtain ⟨w,hw,eq⟩ := mem_image.mp hb
      have zw := G.same_code hi hj hz hw eq.symm
      subst w
      exact mem_image.mpr ⟨z,mem_sdiff.mpr ⟨mem_inter.mpr
        ⟨(mem_sdiff.mp hz).1,(mem_sdiff.mp hw).1⟩,(mem_sdiff.mp hz).2⟩,rfl⟩
    · intro hp
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
      obtain ⟨h,hz⟩ := mem_sdiff.mp hz
      obtain ⟨ha,hb⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨mem_image.mpr ⟨z,mem_sdiff.mpr ⟨ha,hz⟩,rfl⟩,
        mem_image.mpr ⟨z,mem_sdiff.mpr ⟨hb,hz⟩,rfl⟩⟩
  rw [e]
  apply card_image_of_injOn
  intro z hz w hw eq
  exact G.same_code hi hj
    (mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).1,(mem_sdiff.mp hz).2⟩)
    (mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hw).1).2,(mem_sdiff.mp hw).2⟩) eq

theorem select (S : Finset Pt) (a : Pt → Fin 6)
    (h : ∀ c, (S.filter fun z => a z = c).card = 1) :
    ∃ p : Fin 6 → Pt, (∀ k, p k ∈ S) ∧ (∀ k, a (p k) = k) ∧
      ∀ z ∈ S, p (a z) = z := by
  choose p hp using fun c => card_eq_one.mp (h c)
  have pt (k : Fin 6) : p k ∈ S ∧ a (p k) = k := by
    apply (mem_filter (s := S) (p := fun z => a z = k)).mp
    rw [hp]
    exact mem_singleton_self _
  refine ⟨p,fun k => (pt k).1,fun k => (pt k).2,?_⟩
  intro z hz
  have e : z ∈ S.filter (fun w => a w = a z) := mem_filter.mpr ⟨hz,rfl⟩
  rw [hp] at e
  exact (mem_singleton.mp e).symm

theorem split_image (S : Finset Pt) (a : Pt → Fin 6) (p : Fin 6 → Pt)
    (inc : ∀ k, p k ∈ S) (rec : ∀ z ∈ S, p (a z) = z) (f : Fin 6 → Fin 38)
    (rep : ∀ k, k ≠ 0 → G.code (p k) = f k) :
    S.image G.code = insert (G.code (p 0)) ((univ.erase (0 : Fin 6)).image f) := by
  ext z
  constructor
  · intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    by_cases h : a w = 0
    · have e := rec w hw
      rw [h] at e
      exact mem_insert.mpr (.inl (congrArg G.code e.symm))
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨a w,mem_erase.mpr ⟨h,mem_univ _⟩,
      (rep _ h).symm.trans (congrArg G.code (rec w hw))⟩))
  · intro hz
    rcases mem_insert.mp hz with h | h
    · exact mem_image.mpr ⟨_,inc 0,h.symm⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,inc k,rep k (mem_erase.mp hk).1⟩

structure Fit (i : Ix) (r : TRow) : Prop where
  good : allowed r
  rare : (core B x y ∩ B i).card = 0 ↔ r.1 = 0 ∧ r.2 0 = 0
  left : r.1 = 1 ↔ u ∉ B i ∧ v ∈ B i
  right : r.1 = 2 ↔ u ∈ B i ∧ v ∉ B i
  charted : chart r = G.coded i

theorem fitY (i : Ix) (hi : i ∈ rows B x y u v)
    (hn : (core B x y ∩ B i).card ≠ 0) (hu : u ∈ B i) (hv : v ∉ B i) :
    ∃ r : TRow, G.Fit i r := by
  have c : v ∉ cells B x y u i := by
    rw [cell_raw hn]
    exact fun h => hv (mem_sdiff.mp h).1
  have ui : u ∈ cells B x y u i := by
    rw [cell_raw hn]
    exact mem_sdiff.mpr ⟨hu,G.spec.un⟩
  obtain ⟨p,inc,pr,rec⟩ := select _ _ (G.coverY i hi (.inl c))
  let w : Tail := fun j => (G.pos (p j)).1
  have center := (G.hole i hi u ui).mpr (.inl rfl)
  have p0 : p 0 = u := by simpa [center] using rec u ui
  have side (k : Fin 6) (hk : k ≠ 0) : p k ≠ u ∧ p k ≠ v := by
    refine ⟨fun e => hk ?_, fun e => c (e ▸ inc k)⟩
    simpa [e, center] using (pr k).symm
  have im : (cells B x y u i).image G.code = insert (G.code (p 0)) (transpose w) := by
    apply G.split_image _ _ p inc rec
    intro k hk
    have e : (G.pos (p k)).2 = k := pr k
    simp only [code,ite_eq_right (side k hk).1,ite_eq_right (side k hk).2,e,w]
  refine ⟨(2,w),⟨?_,by simp [hn],by simp [hu],by simp [hu,hv],?_⟩⟩
  · change w 0 = 0 ∧ _
    refine ⟨by simp [w,p0,center],?_⟩
    intro a b ha hb eq
    have e := G.first i hi _ (inc a) (side a ha).1 (side a ha).2
      _ (inc b) (side b hb).1 (side b hb).2 eq
    exact (pr a).symm.trans ((congrArg (fun z => (G.pos z).2) e).trans (pr b))
  · rw [cell_raw hn,p0,G.code_u] at im
    exact im.symm

theorem fit (i : Ix) (hi : i ∈ rows B x y u v) : ∃ r : TRow, G.Fit i r := by
  have uif (h : u ∈ B i) (q : (core B x y ∩ B i).card ≠ 0) : v ∉ B i :=
    fun hv => ((mem_filter.mp hi).2.resolve_left q).2 ⟨h,hv⟩
  by_cases excl : u ∈ B i ∧ (core B x y ∩ B i).card ≠ 0
  · exact G.fitY i hi excl.2 excl.1 (uif excl.1 excl.2)
  have c : u ∉ cells B x y u i := by
    intro h
    unfold cells at h
    split at h
    · exact (mem_erase.mp h).1 rfl
    · exact excl ⟨(mem_sdiff.mp h).1,by assumption⟩
  have vc : v ∈ cells B x y u i ↔ v ∈ B i := by
    unfold cells
    split <;> simp [G.spec.ne.symm,G.spec.vn]
  obtain ⟨p,inc,pr,rec⟩ := select _ _ (G.coverX i hi c)
  let w : Tail := fun j => (G.pos (p j)).2
  have vw (hv : v ∈ B i) : p 0 = v ∧ w 0 = 0 := by
    have center := (G.hole i hi v (vc.mpr hv)).mpr (.inr rfl)
    have p0 : p 0 = v := by simpa [center] using rec v (vc.mpr hv)
    exact ⟨p0,by simp [w,p0,center]⟩
  have side (k : Fin 6) (hk : k ≠ 0) : p k ≠ u ∧ p k ≠ v := by
    refine ⟨fun e => c (e ▸ inc k),fun h => hk ?_⟩
    have pos := (G.hole i hi _ (inc k)).mpr (.inr h)
    simpa [pos] using (pr k).symm
  have im : (cells B x y u i).image G.code = insert (G.code (p 0)) (direct w) := by
    apply G.split_image _ _ p inc rec
    intro k hk
    have e : (G.pos (p k)).1 = k := pr k
    simp only [code,ite_eq_right (side k hk).1,ite_eq_right (side k hk).2,e,w]
  have full (h : v ∉ B i ∨ (core B x y ∩ B i).card = 0) : Function.Injective w := by
    obtain ⟨q,_,_,rec'⟩ := select _ _ (G.coverY i hi (h.imp_left vc.not.mpr))
    intro a b eq
    have e : p a = p b := by
      calc
        p a = q (w a) := (rec' _ (inc a)).symm
        _ = q (w b) := congrArg q eq
        _ = p b := rec' _ (inc b)
    exact (pr a).symm.trans ((congrArg (fun z => (G.pos z).1) e).trans (pr b))
  by_cases rare : (core B x y ∩ B i).card = 0
  · obtain ⟨hu,hv⟩ := G.rare i hi rare
    obtain ⟨p0,w0⟩ := vw hv
    refine ⟨(0,w),⟨full (.inr rare),by simp [rare,w0],by simp [hu],by simp [hv],?_⟩⟩
    have h : raw B x y i = insert u (cells B x y u i) := by
      rw [raw_full rare,cells,ite_eq_left rare,insert_erase hu]
    simp only [chart,ite_true,ite_eq_left w0,coded,h,image_insert,im,p0,G.code_u,G.code_v]
  have hu : u ∉ B i := fun h => excl ⟨h,rare⟩
  rw [cell_raw rare] at im
  by_cases hv : v ∈ B i
  · obtain ⟨p0,w0⟩ := vw hv
    refine ⟨(1,w),⟨?_,by simp [rare],by simp [hu,hv],by simp [hu],?_⟩⟩
    · change w 0 = 0 ∧ _
      refine ⟨w0,?_⟩
      intro a b ha hb eq
      have e := G.second i hi _ (inc a) (side a ha).1 (side a ha).2
        _ (inc b) (side b hb).1 (side b hb).2 eq
      exact (pr a).symm.trans ((congrArg (fun z => (G.pos z).1) e).trans (pr b))
    · rw [p0,G.code_v] at im
      exact im.symm
  have notu : p 0 ≠ u := fun h => c (h ▸ inc 0)
  have notv : p 0 ≠ v := fun h => hv (vc.mp (h ▸ inc 0))
  have p0 : (G.pos (p 0)).1 = 0 := pr 0
  have w0 : w 0 ≠ 0 := fun e =>
    ((G.hole i hi _ (inc 0)).mp (Prod.ext p0 e)).elim notu notv
  refine ⟨(0,w),⟨full (.inl hv),by simp [rare,w0],by simp [hv],by simp [hu],?_⟩⟩
  have pz : G.code (p 0) = loc 0 (w 0) := by simp [code,notu,notv,p0,w]
  simp only [chart,ite_true,ite_eq_right w0,coded,im,pz]

end Grid

structure Encoding (B : Blocks) (x y u v : Pt) (f : Ix → TRow) (g : Ix → Fin 5) : Prop where
  inject : Set.InjOn f (rows B x y u v)
  good : ∀ i ∈ rows B x y u v, allowed (f i)
  rare : ∀ i ∈ rows B x y u v, g i = 4 ↔ (f i).1 = 0 ∧ (f i).2 0 = 0
  noCore : ∀ i ∈ rows B x y u v, g i = 4 ↔ (core B x y ∩ B i).card = 0
  left : ∀ i ∈ rows B x y u v, (f i).1 = 1 ↔ u ∉ B i ∧ v ∈ B i
  right : ∀ i ∈ rows B x y u v, (f i).1 = 2 ↔ u ∈ B i ∧ v ∉ B i
  labels : ∃ tag : Pt → Fin 5, Set.InjOn tag (core B x y) ∧
    ∀ z ∈ core B x y, tag z ≠ 4 ∧ ∀ i ∈ rows B x y u v, g i = tag z ↔ z ∈ B i
  same : ∀ i ∈ rows B x y u v, ∀ j ∈ rows B x y u v, i ≠ j →
    (g i = g j ↔ ∃ z ∈ core B x y, z ∈ B i ∧ z ∈ B j)
  count : ∀ i ∈ rows B x y u v, ∀ j ∈ rows B x y u v, i ≠ j →
    (B i ∩ B j).card = (chart (f i) ∩ chart (f j)).card + if g i = g j then 1 else 0
end Packing43.Mixed
