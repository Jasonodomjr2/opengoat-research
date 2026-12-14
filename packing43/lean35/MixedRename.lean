import MixedOrbitDefs

/- Jasonodomjr2 with ChatGPT. Relabel the two pencils of a regular pair.
   The action on grid cells fixes the two points at the missing intersection. -/
namespace Packing43.Mixed
open Finset Seeds

variable (f p : Perm) (fz : f 0 = 0) (pz : p 0 = 0)

def permLoc (z : Fin 38) : Fin 38 :=
  if h : z.val < 36 then
    loc (p ⟨z.val / 6,by omega⟩) (f ⟨z.val % 6,by omega⟩)
  else z

theorem permLoc_apply (i j : Fin 6) : permLoc f p (loc i j) = loc (p i) (f j) := by
  rw [permLoc,dite_eq_left (loc_small i j)]
  congr 2 <;> apply Fin.ext <;> simp only [loc] <;> omega

theorem permLoc_inj : Function.Injective (permLoc f p) := by
  refine Function.LeftInverse.injective (g:=permLoc f.symm p.symm) ?_
  intro z
  by_cases h : z.val < 36
  · let i : Fin 6 := ⟨z.val/6,by omega⟩
    let j : Fin 6 := ⟨z.val%6,by omega⟩
    have e : z = loc i j := Fin.ext (by simp only [loc,i,j];omega)
    rw [e,permLoc_apply,permLoc_apply,f.symm_apply_apply,p.symm_apply_apply]
  simp only [permLoc,dite_eq_right h]

@[simp] theorem permLoc36 : permLoc f p 36 = 36 := rfl
@[simp] theorem permLoc37 : permLoc f p 37 = 37 := rfl

private theorem reindex (q : Perm) (qz : q 0 = 0)
    (a b : Fin 6 → Fin 38) (step : ∀ i, a (q i) = permLoc f p (b i)) :
    (univ.erase (0 : Fin 6)).image a =
      ((univ.erase (0 : Fin 6)).image b).image (permLoc f p) := by
  rw [image_image]
  ext z
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨i,rfl⟩ := q.surjective j
    exact mem_image.mpr ⟨i,mem_erase.mpr ⟨fun e => (mem_erase.mp hj).1
      ((congrArg q e).trans qz),mem_univ _⟩,(step i).symm⟩
  intro h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨q i,mem_erase.mpr ⟨fun e => (mem_erase.mp hi).1
    (q.injective (e.trans qz.symm)),mem_univ _⟩,step i⟩

include pz in
theorem rename_direct (w : Tail) :
    direct (rename f p w) = (direct w).image (permLoc f p) := by
  apply reindex f p p pz
  intro i
  rw [renameApply,permLoc_apply]

include fz in
theorem rename_transpose (w : Tail) :
    transpose (rename p f w) = (transpose w).image (permLoc f p) := by
  apply reindex f p f fz
  intro i
  rw [renameApply,permLoc_apply]

include pz in
theorem rename_zero (w : Tail) : rename f p w 0 = f (w 0) :=
  by simpa only [pz] using renameApply f p w 0

include fz pz in
theorem rename_zero_iff (w : Tail) : rename f p w 0 = 0 ↔ w 0 = 0 := by
  rw [rename_zero f p pz]
  exact ⟨fun e => f.injective (e.trans fz.symm), fun e => (congrArg f e).trans fz⟩

include fz pz in
theorem rename_chart (r : TRow) :
    chart (renameT f p r) = (chart r).image (permLoc f p) := by
  rcases r with ⟨t,w⟩
  fin_cases t <;> simp [renameT,chart,rename_direct f p pz,
    rename_transpose f p fz,rename_zero_iff f p fz pz]
  split <;> simp [*,rename_zero f p pz,permLoc_apply]


include fz pz in
theorem rename_inter (r s : TRow) :
    (chart (renameT f p r) ∩ chart (renameT f p s)).card =
      (chart r ∩ chart s).card := by
  rw [rename_chart f p fz pz,rename_chart f p fz pz,
    ← image_inter _ _ (permLoc_inj f p),card_image_of_injective _ (permLoc_inj f p)]

include fz pz in
private theorem partialRename {w : Tail}
    (h : w 0 = 0 ∧ ∀ i j, i ≠ 0 → j ≠ 0 → w i = w j → i = j) :
    rename f p w 0 = 0 ∧
      ∀ i j, i ≠ 0 → j ≠ 0 → rename f p w i = rename f p w j → i = j := by
  refine ⟨(rename_zero_iff f p fz pz w).mpr h.1,?_⟩
  intro i j ni nj eq
  obtain ⟨a,rfl⟩ := p.surjective i
  obtain ⟨b,rfl⟩ := p.surjective j
  rw [renameApply,renameApply] at eq
  exact congrArg p (h.2 a b (fun e => ni ((congrArg p e).trans pz))
    (fun e => nj ((congrArg p e).trans pz)) (f.injective eq))

include fz pz in
theorem rename_allowed {r : TRow} (h : allowed r) : allowed (renameT f p r) := by
  rcases r with ⟨t,w⟩
  fin_cases t <;> simp [allowed,renameT] at h ⊢
  · exact (renamePerm f p w).mpr h
  · exact partialRename f p fz pz h
  · exact partialRename p f pz fz h

include fz pz in
theorem rename_nonrare {r : TRow} (h : Orbit.Nonrare r) : Orbit.Nonrare (renameT f p r) := by
  intro type
  rw [renameT_type] at type
  rw [renameT,ite_eq_right (show r.1 ≠ 2 by omega)]
  exact fun e => h type ((rename_zero_iff f p fz pz _).mp e)

include fz pz in
theorem rename_disjoint {r s : TRow} (h : Disjoint (chart r) (chart s)) :
    Disjoint (chart (renameT f p r)) (chart (renameT f p s)) := by
  rw [disjoint_iff_inter_eq_empty,←card_eq_zero,rename_inter f p fz pz,card_eq_zero]
  exact disjoint_iff_inter_eq_empty.mp h

theorem Orbit.Good.rename {D : Finset TRow} (h : Orbit.Good D)
    (f p : Perm) (fz : f 0 = 0) (pz : p 0 = 0) :
    Orbit.Good (D.image (renameT f p)) := by
  constructor
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    exact rename_allowed f p fz pz (h.rows _ hu)
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    exact rename_nonrare f p fz pz (h.nr _ hu)
  intro w hw v hv ne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  exact rename_disjoint f p fz pz (h.dis a ha b hb (fun e => ne (congrArg _ e)))

end Packing43.Mixed
#print axioms Packing43.Mixed.Orbit.Good.rename
