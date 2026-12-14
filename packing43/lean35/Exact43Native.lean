import RunCollect
import RunCase00
import RunCase01
import RunCase02
import RunCase03
import RunCase04
import RunCase05
import RunCase06
import RunCase07
import RunCase08
import RunCase09
import RunCase10
import RunCase11
import RunCase12
import RunCase13
import RunCase14
import RunCase15
import RunCase16
import RunCase17
import RunCase18
import RunCase19
import RunCase20
import RunCase21
import RunCase22
import RunCase23
import RunCase24
import RunCase25
import RunCase26
import RunCase27
import RunCase28
import RunCase29
import RunCase30
import RunCase31
import RunCase32
import RunCase33
import RunCase34
import RunCase35
import RunCase36
import RunCase37
import RunCase38
import RunCase39

/- Jasonodomjr2 with ChatGPT. Compiler-assisted Lean result, with all
   native evaluations exposed by #print axioms. -/
namespace Packing43
open Finset Seeds Run
set_option maxRecDepth 8192

theorem fortyCheckedNative : ∀ E ∈ stage53, Run.check E = true :=
  Run.collect
    case00 case01 case02 case03 case04 case05 case06 case07
    case08 case09 case10 case11 case12 case13 case14 case15
    case16 case17 case18 case19 case20 case21 case22 case23
    case24 case25 case26 case27 case28 case29 case30 case31
    case32 case33 case34 case35 case36 case37 case38 case39

theorem minimalNative : Sparse.CheckMinimal :=
  Run.close Run.sound fortyCheckedNative

theorem exact32Native : HasBlocks 32 ∧ ¬ HasBlocks 33 ∧ Bound 32 ∧ ¬ Bound 31 :=
  exact32_of_minimal minimalNative

theorem packing43_le32_native :
    ∀ B : Fin 33 → Finset (Fin 43), (∀ i, (B i).card = 7) →
      (∀ i j, i ≠ j → ((B i).filter fun t => t ∈ B j).card ≤ 1) → False := by
  intro B sz lin
  apply exact32Native.2.1
  refine ⟨B,sz,fun i j h => ?_⟩
  have t : (B i).filter (fun z => z ∈ B j) = B i ∩ B j := by ext z; simp
  rw [← t]
  exact lin i j h

theorem maximumNative : IsGreatest {m : ℕ | HasBlocks m} 32 := by
  refine ⟨exact32Native.1,?_⟩
  rintro n ⟨B,sz,lin⟩
  by_contra! bigger
  let e : Fin 33 ↪ Fin n := Fin.castLEEmb (by omega)
  exact exact32Native.2.1 ⟨fun i => B (e i),fun i => sz (e i),
    fun i j h => lin _ _ (e.injective.ne h)⟩

end Packing43
#check Packing43.exact32Native
#check Packing43.packing43_le32_native
#check Packing43.maximumNative
#print axioms Packing43.exact32Native
#print axioms Packing43.packing43_le32_native
#print axioms Packing43.maximumNative
