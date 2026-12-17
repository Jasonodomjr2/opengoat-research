import CatCheck41
import TableFinal41
import EngineDSound41
/-
  FullRow41: a partial row which meets all eight grid blocks is a catalogue row; the point masks of
  the catalogue are pairwise different.  (Jasonodomjr2 / Claude.)
-/
namespace C41

/-- The point set meets every listed block. -/
def hitsAll (pm : Nat) : List Nat → Bool
  | [] => true
  | g :: gs => !(Nat.beq (Nat.land pm g) 0) && hitsAll pm gs

/-- If partial row `t` meets all grid blocks, it is in the catalogue of full rows. -/
noncomputable def fullOK (t : Nat) : Bool := force (extPts t) fun pm => !(hitsAll pm GRIDM) || inCat pm

noncomputable def fullOKs : Nat → Nat → Bool
  | _, 0 => true
  | s, n+1 => fullOK s && force (Nat.add s 1) fun s' => fullOKs s' n

theorem fullOKs_spec : ∀ (n s : Nat), fullOKs s n = true → ∀ v, s ≤ v → v < s + n → fullOK v = true
  | 0, s, _, v, h1, h2 => by omega
  | n+1, s, h, v, h1, h2 => by
    simp only [fullOKs, force_eq, Bool.and_eq_true] at h
    by_cases hv : v = s
    · subst hv; exact h.1
    · exact fullOKs_spec n (s+1) h.2 v (by omega) (by omega)

theorem fo_0 : fullOKs 0 4096 = true := by decide +kernel
theorem fo_1 : fullOKs 4096 4096 = true := by decide +kernel
theorem fo_2 : fullOKs 8192 4096 = true := by decide +kernel
theorem fo_3 : fullOKs 12288 4096 = true := by decide +kernel
theorem fo_4 : fullOKs 16384 4096 = true := by decide +kernel
theorem fo_5 : fullOKs 20480 4096 = true := by decide +kernel
theorem fo_6 : fullOKs 24576 3896 = true := by decide +kernel

theorem fullOK_all (v : Nat) (hv : v < 28472) : fullOK v = true := by
  by_cases h0 : v < 4096
  · exact fullOKs_spec _ _ fo_0 v (Nat.zero_le v) (by omega)
  by_cases h1 : v < 8192
  · exact fullOKs_spec _ _ fo_1 v (by omega) (by omega)
  by_cases h2 : v < 12288
  · exact fullOKs_spec _ _ fo_2 v (by omega) (by omega)
  by_cases h3 : v < 16384
  · exact fullOKs_spec _ _ fo_3 v (by omega) (by omega)
  by_cases h4 : v < 20480
  · exact fullOKs_spec _ _ fo_4 v (by omega) (by omega)
  by_cases h5 : v < 24576
  · exact fullOKs_spec _ _ fo_5 v (by omega) (by omega)
  · exact fullOKs_spec _ _ fo_6 v (by omega) (by omega)

theorem hitsAll_of (pm : Nat) : ∀ gs : List Nat, (∀ g ∈ gs, pm &&& g ≠ 0) → hitsAll pm gs = true
  | [], _ => rfl
  | g :: gs, h => by
    simp only [hitsAll, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, hitsAll_of pm gs fun g' hg' => h g' (List.mem_cons_of_mem _ hg')⟩
    cases hb : Nat.beq (Nat.land pm g) 0 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) (h g List.mem_cons_self)

/-- **Full rows are catalogue rows**: six chart points, one on each of the eight grid blocks. -/
theorem full_complete (T : Nat) (hb : ∀ i, bits T i → i < 34) (hc : Card6 T)
    (hg : ∀ g ∈ GRIDM, Single (T &&& g)) : ∃ v, v < 1944 ∧ ptsOf v = T := by
  obtain ⟨t, ht, hte⟩ := ext_complete T hb hc (fun g hg' => Or.inr (hg g hg'))
  have h := fullOK_all t ht
  unfold fullOK at h
  simp only [force_eq] at h
  rw [hte] at h
  have hh : hitsAll T GRIDM = true := hitsAll_of T GRIDM (fun g hg' => (hg g hg').1)
  rw [hh] at h
  exact inCat_spec (by simpa using h)

/-- The list is strictly increasing. -/
def incrOK : List Nat → Bool
  | a :: b :: l => Nat.blt a b && incrOK (b :: l)
  | _ => true

theorem pts_incr : incrOK PTS = true := by decide +kernel

theorem incr_lt : ∀ (l : List Nat) (a : Nat), incrOK (a :: l) = true → ∀ x ∈ l, a < x
  | [], _, _, x, hx => by cases hx
  | b :: l, a, h, x, hx => by
    simp only [incrOK, Bool.and_eq_true] at h
    have hab : a < b := by simpa [Nat.blt_eq] using h.1
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hab
    · exact lt_trans hab (incr_lt l b h.2 x hx)

theorem incr_tail : ∀ (l : List Nat) (a : Nat), incrOK (a :: l) = true → incrOK l = true
  | [], _, _ => rfl
  | b :: l, a, h => by
    simp only [incrOK, Bool.and_eq_true] at h
    exact h.2

theorem incr_pairwise : ∀ l : List Nat, incrOK l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | a :: l, h => List.Pairwise.cons (incr_lt l a h) (incr_pairwise l (incr_tail l a h))

theorem ptsOf_lt {u v : Nat} (huv : u < v) (hv : v < 1944) : ptsOf u < ptsOf v := by
  have hp := incr_pairwise PTS pts_incr
  have hlu : u < PTS.length := by rw [PTS_length]; omega
  have hlv : v < PTS.length := by rw [PTS_length]; exact hv
  have h := List.pairwise_iff_getElem.mp hp u v hlu hlv huv
  have eu : PTS[u] = ptsOf u := by
    have := ptsOf_eq u (by omega)
    rw [List.getElem?_eq_getElem hlu] at this
    exact Option.some.inj this
  have ev : PTS[v] = ptsOf v := by
    have := ptsOf_eq v hv
    rw [List.getElem?_eq_getElem hlv] at this
    exact Option.some.inj this
  rw [eu, ev] at h
  exact h

theorem ptsOf_inj {u v : Nat} (hu : u < 1944) (hv : v < 1944) (h : ptsOf u = ptsOf v) : u = v := by
  rcases Nat.lt_trichotomy u v with h1 | h1 | h1
  · have := ptsOf_lt h1 hv; omega
  · exact h1
  · have := ptsOf_lt h1 hu; omega

end C41
