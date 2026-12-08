import WalkBridge

namespace OpenGoat.ColoringWalks
open OpenGoat.CompactColoring
open PEqualNP.Outside.L_lib_27714_aux (g g_cast g_pm g_neg)

/-- A diamond is a four-clique with the edge between its tips removed. -/
def diamond (i : Nat) : EdgeList :=
  [(3*i,3*i+1), (3*i,3*i+2), (3*i+1,3*i+2),
   (3*i+1,3*(i+1)), (3*i+2,3*(i+1))]

/-- Glue k diamonds tip to tip, then join the two outside tips. -/
def chain (k : Nat) : EdgeList := (0,3*k) :: (List.range k).flatMap diamond

theorem chain_bounds {k : Nat} (hk : 0 < k) : ∀ e ∈ chain k, e.1 < e.2 ∧ e.2 < 3*k+1 := by
  rintro ⟨u,v⟩ h
  simp only [chain, List.mem_cons, List.mem_flatMap, List.mem_range] at h
  rcases h with h | ⟨i,hi,h⟩
  · simp_all
  · simp [diamond] at h
    rcases h with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> dsimp <;> omega

private theorem commonTip : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    b ≠ d → c ≠ d → a = d := by decide

theorem noColor (k : Nat) : ¬ ∃ c : Nat → Fin 3, ∀ e ∈ chain k, c e.1 ≠ c e.2 := by
  rintro ⟨c, hc⟩
  have htip : ∀ i ≤ k, c (3*i) = c 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro h
      have sub (e) (he : e ∈ diamond i) : c e.1 ≠ c e.2 :=
        hc e (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),he⟩))
      have ht := commonTip (c (3*i)) (c (3*i+1)) (c (3*i+2)) (c (3*(i+1)))
        (sub (_,_) (by simp [diamond])) (sub (_,_) (by simp [diamond]))
        (sub (_,_) (by simp [diamond])) (sub (_,_) (by simp [diamond])) (sub (_,_) (by simp [diamond]))
      exact ht.symm.trans (ih (by omega))
  exact hc (0,3*k) (List.mem_cons_self) (htip k le_rfl).symm

/-- Count the oriented crossings of the closing edge. -/
private def flux (k u v : Nat) : ℤ :=
  if u = 0 ∧ v = 3*k then 1 else if v = 0 ∧ u = 3*k then -1 else 0

/-- The tips have even height. The two interior vertices share the height between them. -/
private def height (u : Nat) : ℤ := 2 * ((u/3 : Nat) : ℤ) + (if u%3 = 0 then 0 else 1)

private def residue (u : Nat) : ZMod 3 := u
private def base (u v : Nat) : ℤ := g (residue v - residue u)
private def signing (k u v : Nat) : ℤ := base u v + flux k u v
private def displacement (k u v : Nat) : ℤ :=
  height v - height u - (2*(k:ℤ)+1) * flux k u v

private theorem flux_swap {k : Nat} (hk : 0 < k) (u v : Nat) :
    flux k v u = -flux k u v := by
  unfold flux
  split_ifs <;> omega

private theorem disp_swap {k : Nat} (hk : 0 < k) (u v : Nat) :
    displacement k v u = -displacement k u v := by
  simp only [displacement, flux_swap hk u v]
  ring

private theorem internal {i k u v : Nat} (_hi : i < k) (h : (u,v) ∈ diamond i) :
    flux k u v = 0 ∧ residue v ≠ residue u ∧
    -1 ≤ height v - height u ∧ height v - height u ≤ 1 := by
  have z : (3 : ZMod 3) = 0 := by decide
  simp [diamond] at h
  have zero (a b : Nat) (h₁ : ¬(a = 0 ∧ b = 3*k)) (h₂ : ¬(b = 0 ∧ a = 3*k)) :
      flux k a b = 0 := by simp [flux,h₁,h₂]
  rcases h with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;>
    refine ⟨zero _ _ (by rintro ⟨h1,h2⟩; omega) (by rintro ⟨h1,h2⟩; omega),?_,?_,?_⟩
  all_goals first
    | (simp [residue, Nat.cast_add, Nat.cast_mul,z]; all_goals decide)
    | (unfold height; split_ifs <;> omega)

private theorem ends {k : Nat} (_hk : 0 < k) :
    flux k 0 (3*k) = 1 ∧ base 0 (3*k) = 0 ∧ height (3*k) = 2*(k:ℤ) := by
  have z : (3 : ZMod 3) = 0 := by decide
  simp [flux, base, residue, height, g, z]

theorem chain_signs {k : Nat} (hk : 0 < k) : Signs (chain k) (signing k) := by
  rintro ⟨u,v⟩ he
  constructor
  · simp only [chain,List.mem_cons,List.mem_flatMap,List.mem_range] at he
    rcases he with h | ⟨i,hi,h⟩
    · cases h
      simp [signing,(ends hk).1,(ends hk).2.1]
    · obtain ⟨hf,hr,_⟩ := internal hi h
      simpa [signing,base,hf] using g_pm (residue v - residue u) (sub_ne_zero.mpr hr)
  · dsimp only
    have h := g_neg (residue v - residue u)
    rw [neg_sub] at h
    simp only [signing, base, flux_swap hk u v,h,neg_add_rev]
    omega

private theorem shortStep {k : Nat} (hk : 0 < k) {u v : Nat} (h : Step (chain k) u v) :
    -1 ≤ displacement k u v ∧ displacement k u v ≤ 1 := by
  have forward {a b : Nat} (he : (a,b) ∈ chain k) :
      -1 ≤ displacement k a b ∧ displacement k a b ≤ 1 := by
    simp only [chain,List.mem_cons,List.mem_flatMap,List.mem_range] at he
    rcases he with he | ⟨i,hi,he⟩
    · cases he
      simp [displacement,(ends hk).1,height]
    · obtain ⟨f,_,l,r⟩ := internal hi he
      simpa [displacement,f] using And.intro l r
  rcases h with h|h
  · exact forward h
  · rw [disp_swap hk v u]
    obtain ⟨l,r⟩ := forward h
    omega

private theorem base_balanced (s : Nat) (p : Nat → Nat) (hp : p s = p 0) :
    (3 : ℤ) ∣ ∑ i ∈ Finset.range s, base (p i) (p (i+1)) := by
  have h : ((∑ i ∈ Finset.range s, base (p i) (p (i+1)) : ℤ) : ZMod 3) = 0 := by
    push_cast
    simp only [base, g_cast, Finset.sum_range_sub (fun i => residue (p i)) s, hp, sub_self]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h

theorem short_balanced {k s : Nat} (hk : 0 < k) (hs : s ≤ 2*k) :
    Balanced (chain k) (signing k) s := by
  intro p hp step
  let F := ∑ i ∈ Finset.range s, flux k (p i) (p (i+1))
  let D := ∑ i ∈ Finset.range s, displacement k (p i) (p (i+1))
  have eqD : D = -(2*(k:ℤ)+1)*F := by
    simp only [D,F,displacement,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_range_sub (fun i => height (p i)) s, hp, sub_self]
    ring
  have lower : -(s:ℤ) ≤ D := by
    have := Finset.sum_le_sum (s := Finset.range s) (f := fun _ => (-1:ℤ))
      (g := fun i => displacement k (p i) (p (i+1))) (fun i hi => (shortStep hk (step i (Finset.mem_range.mp hi))).1)
    simpa [D] using this
  have upper : D ≤ (s:ℤ) := by
    have := Finset.sum_le_sum (s := Finset.range s)
      (f := fun i => displacement k (p i) (p (i+1))) (g := fun _ => (1:ℤ))
      (fun i hi => (shortStep hk (step i (Finset.mem_range.mp hi))).2)
    simpa [D] using this
  have F0 : F = 0 := by
    have hs' : (s:ℤ) ≤ 2*(k:ℤ) := by exact_mod_cast hs
    have M : 0 ≤ 2*(k:ℤ)+1 := by omega
    rcases lt_trichotomy F 0 with h|h|h
    · have := mul_nonneg M (show 0 ≤ -F-1 by omega)
      nlinarith
    · exact h
    · have := mul_nonneg M (show 0 ≤ F-1 by omega)
      nlinarith
  simp only [signing,Finset.sum_add_distrib,show (∑ i ∈ Finset.range s, flux k (p i) (p (i+1))) = 0 from F0,add_zero]
  exact base_balanced s p hp

theorem chain_counterexample {k : Nat} (hk : 0 < k) :
    LocalSigns (chain k) (2*k) ∧ compactOfEdges (3*k+1) (chain k) ∉ graphLanguage := by
  refine ⟨⟨signing k,chain_signs hk,fun _ => short_balanced hk⟩, ?_⟩
  rw [compactOfEdges_iff _ _ (chain_bounds hk), signs_iff]
  exact noColor k

/-- Any fixed length cap admits a false positive with one signing for all short walks. -/
theorem no_fixed_cap (cap : Nat) : ∃ n E, LocalSigns E cap ∧ compactOfEdges n E ∉ graphLanguage := by
  let k := cap/2+1
  have hk : 0 < k := by dsimp [k]; omega
  obtain ⟨⟨d,hd,hw⟩,hno⟩ := chain_counterexample hk
  exact ⟨3*k+1,chain k,⟨d,hd,fun s hs => hw s (by dsimp [k]; omega)⟩,hno⟩

end OpenGoat.ColoringWalks
