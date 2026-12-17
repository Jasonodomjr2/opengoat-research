import Cfg41
import PlaceOf41
/-
  CfgPlace41: a configuration whose five classes are listed explicitly is placeable for its own cap
  assignment; hence it contradicts a successful deleted-block check.  (Jasonodomjr2 / Claude.)
-/
namespace C41
open Finset

theorem mem_clsOf {l : List Nat} {r : Row3} (h : r ∈ clsOf l) : ∃ q ∈ l, r = row3 (ptsOf q) := by
  unfold clsOf at h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
  exact ⟨q, hq, rfl⟩

theorem clsOf_length (l : List Nat) : (clsOf l).length = l.length := by
  simp [clsOf]

theorem caps_mem_roles {a0 a1 a2 a3 a4 : Nat} (h0 : a0 = 3 ∨ a0 = 4) (h1 : a1 = 3 ∨ a1 = 4)
    (h2 : a2 = 3 ∨ a2 = 4) (h3 : a3 = 3 ∨ a3 = 4) (h4 : a4 = 3 ∨ a4 = 4)
    (hs : a0 + a1 + a2 + a3 + a4 = 18) : [a0, a1, a2, a3, a4] ∈ ROLES := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;>
    first | omega | (simp [ROLES])

theorem slotsOf_five (a0 a1 a2 a3 a4 : Nat) (C0 C1 C2 C3 C4 : List Row3)
    (h0 : C0.length ≤ a0) (h1 : C1.length ≤ a1) (h2 : C2.length ≤ a2) (h3 : C3.length ≤ a3)
    (h4 : C4.length ≤ a4) :
    slotsOf [a0, a1, a2, a3, a4] [C0, C1, C2, C3, C4] 0 =
      some (List.replicate (a0 - C0.length) 0 ++ (List.replicate (a1 - C1.length) 1 ++
        (List.replicate (a2 - C2.length) 2 ++ (List.replicate (a3 - C3.length) 3 ++
          (List.replicate (a4 - C4.length) 4 ++ []))))) := by
  simp only [slotsOf, Nat.ble_eq_true_of_le h0, Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2,
    Nat.ble_eq_true_of_le h3, Nat.ble_eq_true_of_le h4, Bool.cond_true]
  rfl

theorem map_fst_pairs (j : Nat) : ∀ l : List Nat, (l.map fun T => (j, T)).map Prod.fst = List.replicate l.length j
  | [] => rfl
  | T :: l => by
    rw [List.map_cons, List.map_cons, map_fst_pairs j l, List.length_cons, List.replicate_succ]

theorem map_miss_pairs (c : Cfg) (CL : List (List Row3)) (jn : Nat) (k : Fin 5)
    (hk : ∀ T, missCount T (othersOf CL 0 jn) 0 = c.miss k T) :
    (((c.D k).map fun T => (jn, T)).map fun a => missCount a.2 (othersOf CL 0 a.1) 0) =
      (c.D k).map (c.miss k) := by
  rw [List.map_map]
  exact List.map_congr_left fun T _ => hk T

theorem explicit_false (c : Cfg) (hc : CfgOK c) (L0 L1 L2 L3 L4 : List Nat)
    (e0 : L0.toFinset = c.R 0) (n0 : L0.Nodup) (e1 : L1.toFinset = c.R 1) (n1 : L1.Nodup)
    (e2 : L2.toFinset = c.R 2) (n2 : L2.Nodup) (e3 : L3.toFinset = c.R 3) (n3 : L3.Nodup)
    (e4 : L4.toFinset = c.R 4) (n4 : L4.Nodup)
    (hno : ∀ caps ∈ ROLES, ∀ slots,
      slotsOf caps [clsOf L0, clsOf L1, clsOf L2, clsOf L3, clsOf L4] 0 = some slots →
      ¬ Placeable [clsOf L0, clsOf L1, clsOf L2, clsOf L3, clsOf L4] slots
        [clsOf L0, clsOf L1, clsOf L2, clsOf L3, clsOf L4] 5) : False := by
  -- sizes
  have c0 : L0.length = (c.R 0).card := by rw [← e0, List.toFinset_card_of_nodup n0]
  have c1 : L1.length = (c.R 1).card := by rw [← e1, List.toFinset_card_of_nodup n1]
  have c2 : L2.length = (c.R 2).card := by rw [← e2, List.toFinset_card_of_nodup n2]
  have c3 : L3.length = (c.R 3).card := by rw [← e3, List.toFinset_card_of_nodup n3]
  have c4 : L4.length = (c.R 4).card := by rw [← e4, List.toFinset_card_of_nodup n4]
  have q0 := hc.cap_eq 0
  have q1 := hc.cap_eq 1
  have q2 := hc.cap_eq 2
  have q3 := hc.cap_eq 3
  have q4 := hc.cap_eq 4
  have hsum := hc.cap_sum
  rw [Fin.sum_univ_five] at hsum
  have hcaps : [c.cap 0, c.cap 1, c.cap 2, c.cap 3, c.cap 4] ∈ ROLES :=
    caps_mem_roles (hc.cap34 0) (hc.cap34 1) (hc.cap34 2) (hc.cap34 3) (hc.cap34 4) hsum
  have hslots := slotsOf_five (c.cap 0) (c.cap 1) (c.cap 2) (c.cap 3) (c.cap 4)
    (clsOf L0) (clsOf L1) (clsOf L2) (clsOf L3) (clsOf L4)
    (by rw [clsOf_length]; omega) (by rw [clsOf_length]; omega) (by rw [clsOf_length]; omega)
    (by rw [clsOf_length]; omega) (by rw [clsOf_length]; omega)
  refine hno _ hcaps _ hslots ?_
  -- the deleted blocks in the order of the slots
  have d0 : c.cap 0 - (clsOf L0).length = (c.D 0).length := by rw [clsOf_length]; omega
  have d1 : c.cap 1 - (clsOf L1).length = (c.D 1).length := by rw [clsOf_length]; omega
  have d2 : c.cap 2 - (clsOf L2).length = (c.D 2).length := by rw [clsOf_length]; omega
  have d3 : c.cap 3 - (clsOf L3).length = (c.D 3).length := by rw [clsOf_length]; omega
  have d4 : c.cap 4 - (clsOf L4).length = (c.D 4).length := by rw [clsOf_length]; omega
  rw [d0, d1, d2, d3, d4]
  have hpend : (List.replicate (c.D 0).length 0 ++ (List.replicate (c.D 1).length 1 ++
      (List.replicate (c.D 2).length 2 ++ (List.replicate (c.D 3).length 3 ++
        (List.replicate (c.D 4).length 4 ++ []))))) =
      (((c.D 0).map fun T => ((0 : Nat), T)) ++ (((c.D 1).map fun T => ((1 : Nat), T)) ++
        (((c.D 2).map fun T => ((2 : Nat), T)) ++ (((c.D 3).map fun T => ((3 : Nat), T)) ++
          ((c.D 4).map fun T => ((4 : Nat), T)))))).map Prod.fst := by
    simp only [List.map_append, map_fst_pairs, List.append_nil]
  rw [hpend]
  -- membership in the classes
  have m0 : ∀ r ∈ clsOf L0, ∃ q ∈ c.R 0, r = row3 (ptsOf q) := fun r hr => by
    obtain ⟨q, hq, rfl⟩ := mem_clsOf hr
    exact ⟨q, by rw [← e0]; exact List.mem_toFinset.mpr hq, rfl⟩
  have m1 : ∀ r ∈ clsOf L1, ∃ q ∈ c.R 1, r = row3 (ptsOf q) := fun r hr => by
    obtain ⟨q, hq, rfl⟩ := mem_clsOf hr
    exact ⟨q, by rw [← e1]; exact List.mem_toFinset.mpr hq, rfl⟩
  have m2 : ∀ r ∈ clsOf L2, ∃ q ∈ c.R 2, r = row3 (ptsOf q) := fun r hr => by
    obtain ⟨q, hq, rfl⟩ := mem_clsOf hr
    exact ⟨q, by rw [← e2]; exact List.mem_toFinset.mpr hq, rfl⟩
  have m3 : ∀ r ∈ clsOf L3, ∃ q ∈ c.R 3, r = row3 (ptsOf q) := fun r hr => by
    obtain ⟨q, hq, rfl⟩ := mem_clsOf hr
    exact ⟨q, by rw [← e3]; exact List.mem_toFinset.mpr hq, rfl⟩
  have m4 : ∀ r ∈ clsOf L4, ∃ q ∈ c.R 4, r = row3 (ptsOf q) := fun r hr => by
    obtain ⟨q, hq, rfl⟩ := mem_clsOf hr
    exact ⟨q, by rw [← e4]; exact List.mem_toFinset.mpr hq, rfl⟩
  have mg : ∀ r ∈ GRIDR, ∃ g ∈ GRIDM, r.1 = g := fun r hr => by
    obtain ⟨g, hg, rfl⟩ := gridR_mem hr
    exact ⟨g, hg, rfl⟩
  -- the engine's count is `miss`
  have k0 : ∀ T, missCount T (othersOf [clsOf L0, clsOf L1, clsOf L2, clsOf L3, clsOf L4] 0 0) 0 =
      c.miss 0 T := by
    intro T
    simp [othersOf, missCount_app0, missCount_clsOf, n1, n2, n3, n4, missCount_grid, Cfg.miss,
      Fin.sum_univ_five, e1, e2, e3, e4]
    omega
  have k1 : ∀ T, missCount T (othersOf [clsOf L0, clsOf L1, clsOf L2, clsOf L3, clsOf L4] 0 1) 0 =
      c.miss 1 T := by
    intro T
    simp [othersOf, missCount_app0, missCount_clsOf, n0, n2, n3, n4, missCount_grid, Cfg.miss,
      Fin.sum_univ_five, e0, e2, e3, e4]
    omega
  have k2 : ∀ T, missCount T (othersOf [clsOf L0, clsOf L1, clsOf L2, clsOf L3, clsOf L4] 0 2) 0 =
      c.miss 2 T := by
    intro T
    simp [othersOf, missCount_app0, missCount_clsOf, n0, n1, n3, n4, missCount_grid, Cfg.miss,
      Fin.sum_univ_five, e0, e1, e3, e4]
    omega
  have k3 : ∀ T, missCount T (othersOf [clsOf L0, clsOf L1, clsOf L2, clsOf L3, clsOf L4] 0 3) 0 =
      c.miss 3 T := by
    intro T
    simp [othersOf, missCount_app0, missCount_clsOf, n0, n1, n2, n4, missCount_grid, Cfg.miss,
      Fin.sum_univ_five, e0, e1, e2, e4]
    omega
  have k4 : ∀ T, missCount T (othersOf [clsOf L0, clsOf L1, clsOf L2, clsOf L3, clsOf L4] 0 4) 0 =
      c.miss 4 T := by
    intro T
    simp [othersOf, missCount_app0, missCount_clsOf, n0, n1, n2, n3, missCount_grid, Cfg.miss,
      Fin.sum_univ_five, e0, e1, e2, e3]
    omega
  refine placeable_of _ _ _ 5 ?_ ?_ ?_ ?_ ?_ ?_
  · -- H1
    intro a ha
    simp only [List.mem_append, List.mem_map] at ha
    rcases ha with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
    · exact ⟨(hc.dpart 0 T hT).1, (hc.dpart 0 T hT).2.1⟩
    · exact ⟨(hc.dpart 1 T hT).1, (hc.dpart 1 T hT).2.1⟩
    · exact ⟨(hc.dpart 2 T hT).1, (hc.dpart 2 T hT).2.1⟩
    · exact ⟨(hc.dpart 3 T hT).1, (hc.dpart 3 T hT).2.1⟩
    · exact ⟨(hc.dpart 4 T hT).1, (hc.dpart 4 T hT).2.1⟩
  · -- H2
    intro a ha r hr
    simp only [List.mem_append, List.mem_map] at ha
    rcases ha with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := m0 r (by simpa [ownOf] using hr)
      exact hc.down 0 T hT q hq
    · obtain ⟨q, hq, rfl⟩ := m1 r (by simpa [ownOf] using hr)
      exact hc.down 1 T hT q hq
    · obtain ⟨q, hq, rfl⟩ := m2 r (by simpa [ownOf] using hr)
      exact hc.down 2 T hT q hq
    · obtain ⟨q, hq, rfl⟩ := m3 r (by simpa [ownOf] using hr)
      exact hc.down 3 T hT q hq
    · obtain ⟨q, hq, rfl⟩ := m4 r (by simpa [ownOf] using hr)
      exact hc.down 4 T hT q hq
  · -- H3
    intro a ha r hr
    simp only [List.mem_append, List.mem_map] at ha
    rcases ha with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
    · have hr' : r ∈ clsOf L1 ∨ r ∈ clsOf L2 ∨ r ∈ clsOf L3 ∨ r ∈ clsOf L4 ∨ r ∈ GRIDR := by
        simpa [othersOf] using hr
      rcases hr' with h | h | h | h | h
      · obtain ⟨q, hq, rfl⟩ := m1 r h; exact hc.doth 0 1 (by decide) T hT q hq
      · obtain ⟨q, hq, rfl⟩ := m2 r h; exact hc.doth 0 2 (by decide) T hT q hq
      · obtain ⟨q, hq, rfl⟩ := m3 r h; exact hc.doth 0 3 (by decide) T hT q hq
      · obtain ⟨q, hq, rfl⟩ := m4 r h; exact hc.doth 0 4 (by decide) T hT q hq
      · obtain ⟨g, hg, he⟩ := mg r h; rw [he]; exact (hc.dpart 0 T hT).2.2 g hg
    · have hr' : r ∈ clsOf L0 ∨ r ∈ clsOf L2 ∨ r ∈ clsOf L3 ∨ r ∈ clsOf L4 ∨ r ∈ GRIDR := by
        simpa [othersOf] using hr
      rcases hr' with h | h | h | h | h
      · obtain ⟨q, hq, rfl⟩ := m0 r h; exact hc.doth 1 0 (by decide) T hT q hq
      · obtain ⟨q, hq, rfl⟩ := m2 r h; exact hc.doth 1 2 (by decide) T hT q hq
      · obtain ⟨q, hq, rfl⟩ := m3 r h; exact hc.doth 1 3 (by decide) T hT q hq
      · obtain ⟨q, hq, rfl⟩ := m4 r h; exact hc.doth 1 4 (by decide) T hT q hq
      · obtain ⟨g, hg, he⟩ := mg r h; rw [he]; exact (hc.dpart 1 T hT).2.2 g hg
    · have hr' : r ∈ clsOf L0 ∨ r ∈ clsOf L1 ∨ r ∈ clsOf L3 ∨ r ∈ clsOf L4 ∨ r ∈ GRIDR := by
        simpa [othersOf] using hr
      rcases hr' with h | h | h | h | h
      · obtain ⟨q, hq, rfl⟩ := m0 r h; exact hc.doth 2 0 (by decide) T hT q hq
      · obtain ⟨q, hq, rfl⟩ := m1 r h; exact hc.doth 2 1 (by decide) T hT q hq
      · obtain ⟨q, hq, rfl⟩ := m3 r h; exact hc.doth 2 3 (by decide) T hT q hq
      · obtain ⟨q, hq, rfl⟩ := m4 r h; exact hc.doth 2 4 (by decide) T hT q hq
      · obtain ⟨g, hg, he⟩ := mg r h; rw [he]; exact (hc.dpart 2 T hT).2.2 g hg
    · have hr' : r ∈ clsOf L0 ∨ r ∈ clsOf L1 ∨ r ∈ clsOf L2 ∨ r ∈ clsOf L4 ∨ r ∈ GRIDR := by
        simpa [othersOf] using hr
      rcases hr' with h | h | h | h | h
      · obtain ⟨q, hq, rfl⟩ := m0 r h; exact hc.doth 3 0 (by decide) T hT q hq
      · obtain ⟨q, hq, rfl⟩ := m1 r h; exact hc.doth 3 1 (by decide) T hT q hq
      · obtain ⟨q, hq, rfl⟩ := m2 r h; exact hc.doth 3 2 (by decide) T hT q hq
      · obtain ⟨q, hq, rfl⟩ := m4 r h; exact hc.doth 3 4 (by decide) T hT q hq
      · obtain ⟨g, hg, he⟩ := mg r h; rw [he]; exact (hc.dpart 3 T hT).2.2 g hg
    · have hr' : r ∈ clsOf L0 ∨ r ∈ clsOf L1 ∨ r ∈ clsOf L2 ∨ r ∈ clsOf L3 ∨ r ∈ GRIDR := by
        simpa [othersOf] using hr
      rcases hr' with h | h | h | h | h
      · obtain ⟨q, hq, rfl⟩ := m0 r h; exact hc.doth 4 0 (by decide) T hT q hq
      · obtain ⟨q, hq, rfl⟩ := m1 r h; exact hc.doth 4 1 (by decide) T hT q hq
      · obtain ⟨q, hq, rfl⟩ := m2 r h; exact hc.doth 4 2 (by decide) T hT q hq
      · obtain ⟨q, hq, rfl⟩ := m3 r h; exact hc.doth 4 3 (by decide) T hT q hq
      · obtain ⟨g, hg, he⟩ := mg r h; rw [he]; exact (hc.dpart 4 T hT).2.2 g hg
  · -- H4
    have same : ∀ (j : Nat) (l : List Nat), l.Pairwise (fun T T' => T &&& T' = 0) →
        (l.map fun T => (j, T)).Pairwise (fun a b => (a.1 = b.1 → a.2 &&& b.2 = 0) ∧
          (a.1 ≠ b.1 → (a.2 &&& b.2 = 0 ∨ Single (a.2 &&& b.2)))) := by
      intro j l hl
      rw [List.pairwise_map]
      exact hl.imp fun h => ⟨fun _ => h, fun hne => absurd rfl hne⟩
    have cross : ∀ (j j' : Nat) (k k' : Fin 5), j ≠ j' → k ≠ k' →
        ∀ a ∈ (c.D k).map (fun T => (j, T)), ∀ b ∈ (c.D k').map (fun T => (j', T)),
          (a.1 = b.1 → a.2 &&& b.2 = 0) ∧ (a.1 ≠ b.1 → (a.2 &&& b.2 = 0 ∨ Single (a.2 &&& b.2))) := by
      intro j j' k k' hj hk a ha b hb
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp ha
      obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hb
      exact ⟨fun he => absurd he hj, fun _ => hc.ddel k k' hk T hT T' hT'⟩
    simp only [List.pairwise_append, List.mem_append]
    refine ⟨same 0 _ (hc.dpair 0), ⟨same 1 _ (hc.dpair 1), ⟨same 2 _ (hc.dpair 2),
      ⟨same 3 _ (hc.dpair 3), same 4 _ (hc.dpair 4), ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact cross 3 4 3 4 (by decide) (by decide)
    · intro a ha b hb
      rcases hb with hb | hb
      · exact cross 2 3 2 3 (by decide) (by decide) a ha b hb
      · exact cross 2 4 2 4 (by decide) (by decide) a ha b hb
    · intro a ha b hb
      rcases hb with hb | hb | hb
      · exact cross 1 2 1 2 (by decide) (by decide) a ha b hb
      · exact cross 1 3 1 3 (by decide) (by decide) a ha b hb
      · exact cross 1 4 1 4 (by decide) (by decide) a ha b hb
    · intro a ha b hb
      rcases hb with hb | hb | hb | hb
      · exact cross 0 1 0 1 (by decide) (by decide) a ha b hb
      · exact cross 0 2 0 2 (by decide) (by decide) a ha b hb
      · exact cross 0 3 0 3 (by decide) (by decide) a ha b hb
      · exact cross 0 4 0 4 (by decide) (by decide) a ha b hb
  · -- H5
    intro a ha
    simp only [List.mem_append, List.mem_map] at ha
    rcases ha with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
    · show 1 ≤ missCount T (othersOf _ 0 0) 0
      rw [k0]; exact hc.miss1 0 T hT
    · show 1 ≤ missCount T (othersOf _ 0 1) 0
      rw [k1]; exact hc.miss1 1 T hT
    · show 1 ≤ missCount T (othersOf _ 0 2) 0
      rw [k2]; exact hc.miss1 2 T hT
    · show 1 ≤ missCount T (othersOf _ 0 3) 0
      rw [k3]; exact hc.miss1 3 T hT
    · show 1 ≤ missCount T (othersOf _ 0 4) 0
      rw [k4]; exact hc.miss1 4 T hT
  · -- H6
    have hb := hc.budget
    rw [Fin.sum_univ_five] at hb
    simp only [List.map_append, List.sum_append]
    rw [map_miss_pairs c _ 0 0 k0, map_miss_pairs c _ 1 1 k1, map_miss_pairs c _ 2 2 k2,
      map_miss_pairs c _ 3 3 k3, map_miss_pairs c _ 4 4 k4]
    omega

end C41
