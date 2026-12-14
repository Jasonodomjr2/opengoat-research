import OrbitCover
/- Jasonodomjr2 with ChatGPT. Extend the all-permutation
   representatives to full label classes of size five and six. -/
namespace Packing43.Seeds
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def stage6_5_0 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 3 4 5 0 1), (word6 3 2 5 4 1 0), (word6 4 5 0 1 2 3)]
def stage6_5_1 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 3 4 5 0 1), (word6 3 2 5 4 1 0), (word6 4 5 0 1 3 2)]
def stage6_5_2 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 3 4 5 0 1), (word6 3 4 5 0 1 2), (word6 4 5 0 1 2 3)]
def stage6_5_3 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 3 4 5 0 1), (word6 3 4 5 0 1 2), (word6 5 2 1 4 3 0)]
def stage6_5_4 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 3 4 5 0 1), (word6 3 4 5 1 2 0), (word6 4 5 1 0 3 2)]
def stage6_5_5 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 3 4 5 0 1), (word6 3 4 5 1 2 0), (word6 5 2 0 4 1 3)]
def stage6_5_6 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 1 3), (word6 3 5 1 4 0 2), (word6 4 2 5 0 3 1)]
def stage6_5_7 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 1 3), (word6 3 5 1 4 0 2), (word6 4 2 5 1 3 0)]
def stage6_5_8 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 1 3), (word6 3 5 1 4 2 0), (word6 4 3 5 1 0 2)]
def stage6_5_9 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 1 3), (word6 3 5 1 4 2 0), (word6 5 2 4 0 3 1)]
def stage6_5_10 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 1 3), (word6 3 5 1 4 2 0), (word6 5 3 4 1 0 2)]
def stage6_5_11 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 1 3), (word6 3 5 4 0 2 1), (word6 4 3 5 1 0 2)]
def stage6_5_12 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 3 1), (word6 3 5 1 4 2 0), (word6 4 2 5 1 0 3)]
def stage6_5_13 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 3 1), (word6 3 5 4 0 1 2), (word6 4 2 5 1 0 3)]
def stage6_5_14 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 3 1), (word6 3 5 4 0 1 2), (word6 4 3 5 1 2 0)]
def stage6_5_15 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 3 1), (word6 3 5 4 1 0 2), (word6 4 2 5 0 1 3)]
def stage6_5_16 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 0 5 1 4), (word6 3 4 5 0 2 1), (word6 4 5 1 2 0 3)]
def stage6_5_17 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 0 5 1 4), (word6 3 4 5 0 2 1), (word6 4 5 1 2 3 0)]
def stage6_5_18 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 0 5 1 4), (word6 3 4 5 1 2 0), (word6 5 2 4 0 3 1)]
def stage6_5_19 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 0 5 1 4), (word6 3 5 4 1 2 0), (word6 4 2 5 0 3 1)]
def stage6_5_20 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 1 5 0 4), (word6 3 4 5 1 2 0), (word6 4 5 0 2 3 1)]
def stage6_5_21 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 1 5 0 4), (word6 3 4 5 2 1 0), (word6 4 5 0 1 2 3)]
def stage6_5_22 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 1 5 0 4), (word6 3 5 4 1 2 0), (word6 4 2 5 0 1 3)]
def stage6_5_23 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 1 5 0 4), (word6 3 5 4 1 2 0), (word6 4 2 5 0 3 1)]
def stage6_5_24 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 1 5 0 4), (word6 3 5 4 1 2 0), (word6 5 4 0 2 3 1)]
def stage6_5_25 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 4 5 0 1), (word6 3 2 5 0 1 4), (word6 4 5 0 1 2 3)]
def stage6_5_26 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 4 5 0 1), (word6 3 2 5 0 1 4), (word6 4 5 1 2 3 0)]
def stage6_5_27 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 4 5 0 1), (word6 3 4 5 2 1 0), (word6 4 5 0 1 2 3)]
def stage6_5_28 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 4 5 0 1), (word6 3 5 0 1 2 4), (word6 4 2 5 0 1 3)]
def stage6_5_29 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 4 5 0 1), (word6 3 5 0 2 1 4), (word6 5 4 1 0 2 3)]
def stage6_5_30 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 4 5 1 0), (word6 3 5 1 0 2 4), (word6 4 2 5 1 0 3)]
def stage6_5_31 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 4 5 1 0), (word6 3 5 1 0 2 4), (word6 5 4 0 2 3 1)]
def stage6_5_32 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 4 5 1 0), (word6 4 2 5 0 3 1), (word6 5 4 0 1 2 3)]
def stage6_5_33 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 4 0 5 3 1), (word6 3 5 1 0 2 4), (word6 4 2 5 1 0 3)]
def stage6_5_34 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 4 1 5 0 3), (word6 3 5 0 2 1 4), (word6 4 2 5 0 3 1)]
def stage6_5_35 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 2 0 4 5 3), (word6 2 0 1 5 3 4), (word6 3 5 4 1 0 2), (word6 4 3 5 0 2 1)]
def stage6_5_36 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 2 0 4 5 3), (word6 2 0 1 5 3 4), (word6 3 5 4 1 0 2), (word6 4 3 5 2 1 0)]
def stage6_5_37 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 2 0 4 5 3), (word6 2 0 3 5 1 4), (word6 3 5 4 1 0 2), (word6 4 3 5 0 2 1)]
def stage6_5_38 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 2 0 4 5 3), (word6 2 3 4 5 0 1), (word6 3 0 5 1 2 4), (word6 4 5 1 0 3 2)]
def stage6_5_39 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 2 0 4 5 3), (word6 2 3 4 5 0 1), (word6 3 0 5 1 2 4), (word6 4 5 1 2 3 0)]
def stage65 : Array (List Tail) := #[stage6_5_0, stage6_5_1, stage6_5_2, stage6_5_3, stage6_5_4, stage6_5_5, stage6_5_6, stage6_5_7, stage6_5_8, stage6_5_9, stage6_5_10, stage6_5_11, stage6_5_12, stage6_5_13, stage6_5_14, stage6_5_15, stage6_5_16, stage6_5_17, stage6_5_18, stage6_5_19, stage6_5_20, stage6_5_21, stage6_5_22, stage6_5_23, stage6_5_24, stage6_5_25, stage6_5_26, stage6_5_27, stage6_5_28, stage6_5_29, stage6_5_30, stage6_5_31, stage6_5_32, stage6_5_33, stage6_5_34, stage6_5_35, stage6_5_36, stage6_5_37, stage6_5_38, stage6_5_39]
def cert64_0 : List SymCert := [
    ⟨(word6 4 5 0 1 2 3), 0, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 4 5 0 1 3 2), 1, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 4 5 1 0 2 3), 1, (word6 2 3 4 5 0 1), (word6 2 3 4 5 0 1)⟩,
    ⟨(word6 4 5 1 0 3 2), 1, (word6 4 5 0 1 2 3), (word6 5 4 1 0 3 2)⟩,
    ⟨(word6 5 4 0 1 2 3), 1, (word6 4 5 0 1 2 3), (word6 4 5 0 1 2 3)⟩,
    ⟨(word6 5 4 0 1 3 2), 1, (word6 2 3 4 5 0 1), (word6 3 2 5 4 1 0)⟩,
    ⟨(word6 5 4 1 0 2 3), 1, (word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4)⟩,
    ⟨(word6 5 4 1 0 3 2), 0, (word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4)⟩]
theorem checked64_0 : checkStep false false seed6_0 stage65 cert64_0 = true := by decide +kernel
def cert64_1 : List SymCert := [
    ⟨(word6 4 5 0 1 2 3), 2, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 2 1 4 3 0), 3, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked64_1 : checkStep false false seed6_1 stage65 cert64_1 = true := by decide +kernel
def cert64_2 : List SymCert := [
    ⟨(word6 4 5 1 0 3 2), 4, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 2 0 4 1 3), 5, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked64_2 : checkStep false false seed6_2 stage65 cert64_2 = true := by decide +kernel
def cert64_3 : List SymCert := [
    ⟨(word6 3 2 5 4 1 0), 0, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 3 4 5 0 1 2), 2, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 2 1 4 3 0), 2, (word6 0 1 4 5 2 3), (word6 0 1 4 5 2 3)⟩,
    ⟨(word6 5 4 1 0 3 2), 0, (word6 0 1 4 5 2 3), (word6 0 1 4 5 2 3)⟩]
theorem checked64_3 : checkStep false false seed6_3 stage65 cert64_3 = true := by decide +kernel
def cert64_4 : List SymCert := [
    ⟨(word6 3 2 5 4 1 0), 1, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 4 1 0 2 3), 1, (word6 0 1 5 4 3 2), (word6 1 0 4 5 2 3)⟩]
theorem checked64_4 : checkStep false false seed6_4 stage65 cert64_4 = true := by decide +kernel
def cert64_5 : List SymCert := [
    ⟨(word6 3 2 5 4 1 0), 1, (word6 4 5 0 1 2 3), (word6 5 4 1 0 3 2)⟩,
    ⟨(word6 3 4 5 1 2 0), 4, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 2 0 4 1 3), 4, (word6 1 0 3 2 5 4), (word6 1 0 3 2 5 4)⟩,
    ⟨(word6 5 4 0 1 2 3), 1, (word6 3 2 0 1 5 4), (word6 2 3 1 0 4 5)⟩]
theorem checked64_5 : checkStep false false seed6_5 stage65 cert64_5 = true := by decide +kernel
def cert64_6 : List SymCert := [
    ⟨(word6 3 2 5 4 1 0), 0, (word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4)⟩,
    ⟨(word6 4 5 0 1 2 3), 0, (word6 0 1 4 5 2 3), (word6 0 1 4 5 2 3)⟩]
theorem checked64_6 : checkStep false false seed6_6 stage65 cert64_6 = true := by decide +kernel
def cert64_7 : List SymCert := [
    ⟨(word6 4 2 5 0 3 1), 6, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 4 2 5 1 3 0), 7, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 4 3 5 0 2 1), 7, (word6 2 3 0 1 5 4), (word6 2 3 0 1 5 4)⟩,
    ⟨(word6 4 3 5 1 2 0), 7, (word6 4 5 2 3 0 1), (word6 5 4 3 2 1 0)⟩,
    ⟨(word6 5 2 4 0 3 1), 7, (word6 3 2 5 4 0 1), (word6 3 2 5 4 0 1)⟩,
    ⟨(word6 5 2 4 1 3 0), 7, (word6 5 4 0 1 2 3), (word6 4 5 1 0 3 2)⟩,
    ⟨(word6 5 3 4 0 2 1), 7, (word6 0 1 5 4 3 2), (word6 1 0 4 5 2 3)⟩,
    ⟨(word6 5 3 4 1 2 0), 6, (word6 0 1 5 4 3 2), (word6 1 0 4 5 2 3)⟩]
theorem checked64_7 : checkStep false false seed6_7 stage65 cert64_7 = true := by decide +kernel
def cert64_8 : List SymCert := [
    ⟨(word6 4 2 5 0 3 1), 7, (word6 0 2 1 4 3 5), (word6 0 2 1 4 3 5)⟩,
    ⟨(word6 4 3 5 1 0 2), 8, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 2 4 0 3 1), 9, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 3 4 1 0 2), 10, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked64_8 : checkStep false false seed6_8 stage65 cert64_8 = true := by decide +kernel
def cert64_9 : List SymCert := [
    ⟨(word6 4 2 5 1 3 0), 8, (word6 0 2 1 4 3 5), (word6 0 2 1 4 3 5)⟩,
    ⟨(word6 4 3 5 1 0 2), 11, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 2 1 4 3 0), 11, (word6 0 1 3 2 5 4), (word6 0 1 3 2 5 4)⟩,
    ⟨(word6 5 3 1 4 0 2), 8, (word6 0 2 4 1 5 3), (word6 0 2 4 1 5 3)⟩]
theorem checked64_9 : checkStep false false seed6_9 stage65 cert64_9 = true := by decide +kernel
def cert64_10 : List SymCert := [
    ⟨(word6 4 2 5 0 3 1), 7, (word6 4 2 5 0 3 1), (word6 5 3 4 1 2 0)⟩,
    ⟨(word6 5 3 1 4 0 2), 10, (word6 4 5 1 0 3 2), (word6 4 5 1 0 3 2)⟩]
theorem checked64_10 : checkStep false false seed6_10 stage65 cert64_10 = true := by decide +kernel
def cert64_11 : List SymCert := [
    ⟨(word6 3 2 5 4 0 1), 3, (word6 0 1 3 2 4 5), (word6 0 1 3 2 4 5)⟩,
    ⟨(word6 3 5 1 4 0 2), 6, (word6 0 1 5 4 3 2), (word6 1 0 4 5 2 3)⟩,
    ⟨(word6 4 2 5 0 3 1), 6, (word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4)⟩,
    ⟨(word6 4 5 1 0 3 2), 3, (word6 0 1 5 4 2 3), (word6 0 1 5 4 2 3)⟩]
theorem checked64_11 : checkStep false false seed6_11 stage65 cert64_11 = true := by decide +kernel
def cert64_12 : List SymCert := [
    ⟨(word6 4 2 5 0 1 3), 10, (word6 3 5 1 4 0 2), (word6 1 0 3 2 4 5)⟩,
    ⟨(word6 4 2 5 1 0 3), 12, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 4 3 5 0 1 2), 12, (word6 2 3 0 1 5 4), (word6 2 3 0 1 5 4)⟩,
    ⟨(word6 4 3 5 1 0 2), 10, (word6 1 4 3 5 0 2), (word6 1 4 3 5 0 2)⟩,
    ⟨(word6 5 2 4 0 1 3), 10, (word6 5 3 4 1 0 2), (word6 3 5 1 4 2 0)⟩,
    ⟨(word6 5 2 4 1 0 3), 12, (word6 3 2 1 0 4 5), (word6 2 3 0 1 5 4)⟩,
    ⟨(word6 5 3 4 0 1 2), 12, (word6 1 0 3 2 5 4), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 3 4 1 0 2), 10, (word6 4 1 5 3 0 2), (word6 3 2 1 0 5 4)⟩]
theorem checked64_12 : checkStep false false seed6_12 stage65 cert64_12 = true := by decide +kernel
def cert64_13 : List SymCert := [
    ⟨(word6 4 2 5 1 0 3), 13, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 4 3 5 1 2 0), 14, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 2 1 4 0 3), 14, (word6 0 1 3 2 5 4), (word6 0 1 3 2 5 4)⟩,
    ⟨(word6 5 3 1 4 2 0), 13, (word6 0 1 3 2 5 4), (word6 0 1 3 2 5 4)⟩]
theorem checked64_13 : checkStep false false seed6_13 stage65 cert64_13 = true := by decide +kernel
def cert64_14 : List SymCert := [
    ⟨(word6 4 2 5 0 1 3), 15, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 3 1 4 2 0), 15, (word6 0 1 5 4 3 2), (word6 1 0 4 5 2 3)⟩]
theorem checked64_14 : checkStep false false seed6_14 stage65 cert64_14 = true := by decide +kernel
def cert64_15 : List SymCert := [
    ⟨(word6 4 2 5 0 1 3), 15, (word6 2 3 0 1 5 4), (word6 3 2 1 0 4 5)⟩,
    ⟨(word6 4 3 5 0 1 2), 13, (word6 4 5 0 1 3 2), (word6 4 5 0 1 3 2)⟩,
    ⟨(word6 5 2 1 4 0 3), 13, (word6 3 2 0 1 4 5), (word6 3 2 0 1 4 5)⟩,
    ⟨(word6 5 3 1 4 0 2), 15, (word6 5 4 0 1 2 3), (word6 4 5 1 0 3 2)⟩]
theorem checked64_15 : checkStep false false seed6_15 stage65 cert64_15 = true := by decide +kernel
def cert64_16 : List SymCert := [
    ⟨(word6 3 5 1 4 0 2), 10, (word6 1 0 3 2 5 4), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 3 5 1 4 2 0), 10, (word6 3 5 1 4 0 2), (word6 1 0 3 2 4 5)⟩,
    ⟨(word6 3 5 4 1 0 2), 15, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 3 5 4 1 2 0), 15, (word6 2 3 0 1 5 4), (word6 3 2 1 0 4 5)⟩,
    ⟨(word6 5 3 1 4 0 2), 15, (word6 2 3 0 1 5 4), (word6 2 3 0 1 5 4)⟩,
    ⟨(word6 5 3 1 4 2 0), 15, (word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4)⟩,
    ⟨(word6 5 3 4 1 0 2), 10, (word6 3 5 1 4 0 2), (word6 0 1 2 3 5 4)⟩,
    ⟨(word6 5 3 4 1 2 0), 10, (word6 1 0 3 2 5 4), (word6 1 0 3 2 5 4)⟩]
theorem checked64_16 : checkStep false false seed6_16 stage65 cert64_16 = true := by decide +kernel
def cert64_17 : List SymCert := [
    ⟨(word6 3 5 1 4 2 0), 12, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 3 5 4 0 1 2), 13, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 3 1 4 2 0), 13, (word6 0 1 4 5 2 3), (word6 0 1 4 5 2 3)⟩,
    ⟨(word6 5 3 4 0 1 2), 12, (word6 0 1 4 5 2 3), (word6 0 1 4 5 2 3)⟩]
theorem checked64_17 : checkStep false false seed6_17 stage65 cert64_17 = true := by decide +kernel
def cert64_18 : List SymCert := [
    ⟨(word6 3 5 1 4 0 2), 9, (word6 1 0 3 2 5 4), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 3 5 4 0 1 2), 14, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 2 1 4 0 3), 14, (word6 1 0 3 2 4 5), (word6 1 0 3 2 4 5)⟩,
    ⟨(word6 5 2 4 0 1 3), 9, (word6 0 1 2 3 5 4), (word6 1 0 3 2 4 5)⟩]
theorem checked64_18 : checkStep false false seed6_18 stage65 cert64_18 = true := by decide +kernel
def cert64_19 : List SymCert := [
    ⟨(word6 3 5 1 4 2 0), 12, (word6 3 2 1 0 4 5), (word6 2 3 0 1 5 4)⟩,
    ⟨(word6 4 3 5 0 1 2), 12, (word6 4 5 0 1 3 2), (word6 4 5 0 1 3 2)⟩]
theorem checked64_19 : checkStep false false seed6_19 stage65 cert64_19 = true := by decide +kernel
def cert64_20 : List SymCert := [
    ⟨(word6 3 2 5 4 1 0), 5, (word6 4 5 0 1 2 3), (word6 5 4 1 0 3 2)⟩,
    ⟨(word6 3 5 1 4 2 0), 10, (word6 4 1 5 3 0 2), (word6 3 2 1 0 5 4)⟩,
    ⟨(word6 4 2 5 0 1 3), 10, (word6 3 5 1 4 0 2), (word6 0 1 2 3 5 4)⟩,
    ⟨(word6 4 5 1 0 2 3), 5, (word6 0 1 4 5 3 2), (word6 1 0 5 4 2 3)⟩]
theorem checked64_20 : checkStep false false seed6_20 stage65 cert64_20 = true := by decide +kernel
def cert64_21 : List SymCert := [
    ⟨(word6 4 5 1 2 0 3), 16, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 4 5 1 2 3 0), 17, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 2 4 1 0 3), 17, (word6 0 2 1 3 5 4), (word6 0 2 1 3 5 4)⟩,
    ⟨(word6 5 2 4 1 3 0), 16, (word6 0 1 3 4 5 2), (word6 0 1 3 4 5 2)⟩]
theorem checked64_21 : checkStep false false seed6_21 stage65 cert64_21 = true := by decide +kernel
def cert64_22 : List SymCert := [
    ⟨(word6 4 5 1 2 0 3), 17, (word6 0 3 1 4 2 5), (word6 0 3 1 4 2 5)⟩,
    ⟨(word6 5 2 4 0 3 1), 18, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked64_22 : checkStep false false seed6_22 stage65 cert64_22 = true := by decide +kernel
def cert64_23 : List SymCert := [
    ⟨(word6 4 2 5 0 3 1), 19, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 4 1 2 0 3), 13, (word6 0 1 4 3 2 5), (word6 4 3 0 5 1 2)⟩]
theorem checked64_23 : checkStep false false seed6_23 stage65 cert64_23 = true := by decide +kernel
def cert64_24 : List SymCert := [
    ⟨(word6 4 5 0 2 1 3), 18, (word6 1 0 3 5 4 2), (word6 3 5 0 2 1 4)⟩,
    ⟨(word6 4 5 0 2 3 1), 20, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 2 4 0 1 3), 20, (word6 0 1 4 3 2 5), (word6 1 0 3 2 5 4)⟩,
    ⟨(word6 5 2 4 0 3 1), 18, (word6 1 0 5 4 2 3), (word6 3 5 2 1 4 0)⟩]
theorem checked64_24 : checkStep false false seed6_24 stage65 cert64_24 = true := by decide +kernel
def cert64_25 : List SymCert := [
    ⟨(word6 4 5 0 1 2 3), 21, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 2 4 0 3 1), 20, (word6 0 1 3 4 5 2), (word6 0 1 3 4 5 2)⟩]
theorem checked64_25 : checkStep false false seed6_25 stage65 cert64_25 = true := by decide +kernel
def cert64_26 : List SymCert := [
    ⟨(word6 4 2 5 0 1 3), 22, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 4 2 5 0 3 1), 23, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 4 0 2 1 3), 13, (word6 1 0 2 5 4 3), (word6 3 4 1 2 0 5)⟩,
    ⟨(word6 5 4 0 2 3 1), 24, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked64_26 : checkStep false false seed6_26 stage65 cert64_26 = true := by decide +kernel
def cert64_27 : List SymCert := [
    ⟨(word6 4 2 5 0 3 1), 22, (word6 0 1 3 2 5 4), (word6 1 0 2 5 4 3)⟩,
    ⟨(word6 5 4 0 1 2 3), 24, (word6 5 2 4 1 0 3), (word6 3 0 5 2 4 1)⟩]
theorem checked64_27 : checkStep false false seed6_27 stage65 cert64_27 = true := by decide +kernel
def cert64_28 : List SymCert := [
    ⟨(word6 3 4 5 2 1 0), 21, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 2 4 0 3 1), 20, (word6 0 1 3 2 5 4), (word6 1 0 2 5 4 3)⟩]
theorem checked64_28 : checkStep false false seed6_28 stage65 cert64_28 = true := by decide +kernel
def cert64_29 : List SymCert := [
    ⟨(word6 3 4 5 0 2 1), 18, (word6 0 1 5 2 3 4), (word6 0 1 5 2 3 4)⟩,
    ⟨(word6 3 4 5 1 2 0), 18, (word6 1 0 3 5 4 2), (word6 3 5 0 2 1 4)⟩,
    ⟨(word6 5 2 4 0 3 1), 18, (word6 1 0 4 2 3 5), (word6 3 5 1 4 0 2)⟩,
    ⟨(word6 5 2 4 1 3 0), 18, (word6 0 1 3 4 5 2), (word6 0 1 3 4 5 2)⟩]
theorem checked64_29 : checkStep false false seed6_29 stage65 cert64_29 = true := by decide +kernel
def cert64_30 : List SymCert := [
    ⟨(word6 3 5 4 2 1 0), 24, (word6 5 2 4 1 0 3), (word6 3 0 5 2 4 1)⟩,
    ⟨(word6 4 2 5 0 3 1), 24, (word6 0 1 3 2 5 4), (word6 1 0 2 5 4 3)⟩]
theorem checked64_30 : checkStep false false seed6_30 stage65 cert64_30 = true := by decide +kernel
def cert64_31 : List SymCert := [
    ⟨(word6 4 5 0 1 2 3), 25, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 4 5 1 2 3 0), 26, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 4 0 1 2 3), 26, (word6 1 0 3 2 5 4), (word6 0 1 2 5 4 3)⟩,
    ⟨(word6 5 4 1 2 3 0), 25, (word6 1 0 3 2 5 4), (word6 0 1 2 5 4 3)⟩]
theorem checked64_31 : checkStep false false seed6_31 stage65 cert64_31 = true := by decide +kernel
def cert64_32 : List SymCert := [
    ⟨(word6 4 5 0 1 2 3), 27, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 4 5 1 0 2 3), 21, (word6 4 1 2 5 0 3), (word6 4 1 2 5 0 3)⟩,
    ⟨(word6 5 2 0 1 3 4), 21, (word6 4 1 2 3 0 5), (word6 3 0 5 2 1 4)⟩,
    ⟨(word6 5 2 1 0 3 4), 27, (word6 0 1 4 3 2 5), (word6 1 0 3 2 5 4)⟩]
theorem checked64_32 : checkStep false false seed6_32 stage65 cert64_32 = true := by decide +kernel
def cert64_33 : List SymCert := [
    ⟨(word6 4 2 5 0 1 3), 28, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 4 1 2 3 0), 26, (word6 1 2 3 4 5 0), (word6 0 5 2 3 4 1)⟩]
theorem checked64_33 : checkStep false false seed6_33 stage65 cert64_33 = true := by decide +kernel
def cert64_34 : List SymCert := [
    ⟨(word6 4 2 5 1 3 0), 14, (word6 2 0 3 4 1 5), (word6 0 2 4 1 5 3)⟩,
    ⟨(word6 5 4 1 0 2 3), 29, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked64_34 : checkStep false false seed6_34 stage65 cert64_34 = true := by decide +kernel
def cert64_35 : List SymCert := [
    ⟨(word6 3 5 0 1 2 4), 28, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 4 1 2 3 0), 26, (word6 0 3 2 5 4 1), (word6 0 3 2 5 4 1)⟩]
theorem checked64_35 : checkStep false false seed6_35 stage65 cert64_35 = true := by decide +kernel
def cert64_36 : List SymCert := [
    ⟨(word6 3 2 5 0 1 4), 25, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 3 4 5 2 1 0), 27, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 2 1 0 3 4), 27, (word6 0 1 4 5 2 3), (word6 0 1 4 5 2 3)⟩,
    ⟨(word6 5 4 1 2 3 0), 25, (word6 0 1 4 5 2 3), (word6 0 1 4 5 2 3)⟩]
theorem checked64_36 : checkStep false false seed6_36 stage65 cert64_36 = true := by decide +kernel
def cert64_37 : List SymCert := [
    ⟨(word6 4 5 0 2 3 1), 28, (word6 2 1 3 4 5 0), (word6 5 0 2 3 4 1)⟩,
    ⟨(word6 4 5 1 0 2 3), 28, (word6 3 4 2 1 0 5), (word6 0 5 4 3 2 1)⟩,
    ⟨(word6 5 4 0 2 3 1), 28, (word6 4 3 1 2 5 0), (word6 0 5 4 1 2 3)⟩,
    ⟨(word6 5 4 1 0 2 3), 28, (word6 1 2 4 3 0 5), (word6 5 0 2 1 4 3)⟩]
theorem checked64_37 : checkStep false false seed6_37 stage65 cert64_37 = true := by decide +kernel
def cert64_38 : List SymCert := [
    ⟨(word6 4 5 0 1 2 3), 20, (word6 5 1 3 4 0 2), (word6 1 5 4 0 2 3)⟩,
    ⟨(word6 4 5 1 0 2 3), 20, (word6 1 5 0 2 3 4), (word6 2 3 4 0 1 5)⟩,
    ⟨(word6 5 2 0 1 3 4), 20, (word6 1 5 3 2 0 4), (word6 3 2 0 4 5 1)⟩,
    ⟨(word6 5 2 1 0 3 4), 20, (word6 5 1 0 4 3 2), (word6 5 1 0 4 3 2)⟩]
theorem checked64_38 : checkStep false false seed6_38 stage65 cert64_38 = true := by decide +kernel
def cert64_39 : List SymCert := [
    ⟨(word6 4 2 5 0 3 1), 24, (word6 2 4 3 0 5 1), (word6 4 2 0 5 1 3)⟩,
    ⟨(word6 5 4 1 2 0 3), 24, (word6 2 5 0 3 4 1), (word6 0 3 4 1 5 2)⟩]
theorem checked64_39 : checkStep false false seed6_39 stage65 cert64_39 = true := by decide +kernel
def cert64_40 : List SymCert := [
    ⟨(word6 4 2 5 1 0 3), 30, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 4 0 2 3 1), 31, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked64_40 : checkStep false false seed6_40 stage65 cert64_40 = true := by decide +kernel
def cert64_41 : List SymCert := [
    ⟨(word6 3 5 0 1 2 4), 24, (word6 2 4 3 0 5 1), (word6 4 2 0 5 1 3)⟩,
    ⟨(word6 3 5 1 2 0 4), 5, (word6 4 0 3 1 2 5), (word6 1 5 0 3 4 2)⟩,
    ⟨(word6 5 4 0 1 2 3), 32, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 4 1 2 0 3), 24, (word6 1 0 5 4 3 2), (word6 0 1 4 3 2 5)⟩]
theorem checked64_41 : checkStep false false seed6_41 stage65 cert64_41 = true := by decide +kernel
def cert64_42 : List SymCert := [
    ⟨(word6 3 2 5 1 0 4), 28, (word6 3 4 2 1 0 5), (word6 0 5 4 3 2 1)⟩,
    ⟨(word6 3 4 5 2 0 1), 20, (word6 1 5 0 2 3 4), (word6 2 3 4 0 1 5)⟩,
    ⟨(word6 5 2 0 1 3 4), 20, (word6 1 5 3 4 0 2), (word6 2 3 1 5 4 0)⟩,
    ⟨(word6 5 4 0 2 3 1), 28, (word6 3 4 0 5 2 1), (word6 0 5 2 1 4 3)⟩]
theorem checked64_42 : checkStep false false seed6_42 stage65 cert64_42 = true := by decide +kernel
def cert64_43 : List SymCert := [
    ⟨(word6 3 5 1 2 0 4), 4, (word6 0 4 2 5 3 1), (word6 5 1 4 2 0 3)⟩,
    ⟨(word6 4 2 5 0 3 1), 32, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked64_43 : checkStep false false seed6_43 stage65 cert64_43 = true := by decide +kernel
def cert64_44 : List SymCert := [
    ⟨(word6 3 2 5 1 0 4), 28, (word6 4 3 1 2 5 0), (word6 0 5 4 1 2 3)⟩,
    ⟨(word6 3 5 1 0 2 4), 31, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 4 2 5 1 0 3), 31, (word6 1 0 5 4 3 2), (word6 0 1 4 3 2 5)⟩,
    ⟨(word6 4 5 1 0 2 3), 28, (word6 3 4 0 5 2 1), (word6 0 5 2 1 4 3)⟩]
theorem checked64_44 : checkStep false false seed6_44 stage65 cert64_44 = true := by decide +kernel
def cert64_45 : List SymCert := [
    ⟨(word6 4 2 5 1 0 3), 33, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 4 3 5 2 1 0), 30, (word6 0 4 3 1 2 5), (word6 0 4 3 1 2 5)⟩,
    ⟨(word6 5 2 4 1 0 3), 30, (word6 0 1 3 4 5 2), (word6 0 1 3 4 5 2)⟩,
    ⟨(word6 5 3 4 2 1 0), 33, (word6 0 1 3 4 5 2), (word6 0 1 3 4 5 2)⟩]
theorem checked64_45 : checkStep false false seed6_45 stage65 cert64_45 = true := by decide +kernel
def cert64_46 : List SymCert := [
    ⟨(word6 4 2 5 0 3 1), 34, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 4 2 5 1 3 0), 9, (word6 1 3 0 4 2 5), (word6 2 0 5 3 4 1)⟩,
    ⟨(word6 4 3 5 0 2 1), 23, (word6 1 0 5 2 3 4), (word6 1 0 5 2 3 4)⟩,
    ⟨(word6 4 3 5 1 2 0), 19, (word6 1 0 5 2 3 4), (word6 1 0 5 2 3 4)⟩,
    ⟨(word6 5 2 4 0 3 1), 23, (word6 0 1 3 4 5 2), (word6 0 1 3 4 5 2)⟩,
    ⟨(word6 5 2 4 1 3 0), 19, (word6 0 1 3 4 5 2), (word6 0 1 3 4 5 2)⟩,
    ⟨(word6 5 3 4 0 2 1), 34, (word6 0 1 5 4 3 2), (word6 1 0 4 3 2 5)⟩,
    ⟨(word6 5 3 4 1 2 0), 9, (word6 3 1 4 0 5 2), (word6 2 0 5 1 4 3)⟩]
theorem checked64_46 : checkStep false false seed6_46 stage65 cert64_46 = true := by decide +kernel
def cert64_47 : List SymCert := [
    ⟨(word6 4 2 5 0 3 1), 34, (word6 0 1 2 5 4 3), (word6 1 0 5 4 3 2)⟩,
    ⟨(word6 5 3 0 2 1 4), 8, (word6 0 2 3 4 1 5), (word6 5 4 0 3 2 1)⟩]
theorem checked64_47 : checkStep false false seed6_47 stage65 cert64_47 = true := by decide +kernel
def cert64_48 : List SymCert := [
    ⟨(word6 3 5 0 1 2 4), 31, (word6 2 5 0 1 3 4), (word6 0 3 5 4 1 2)⟩,
    ⟨(word6 3 5 4 2 0 1), 31, (word6 3 0 5 4 2 1), (word6 3 0 5 4 2 1)⟩,
    ⟨(word6 5 3 0 1 2 4), 31, (word6 3 0 2 1 5 4), (word6 3 0 2 1 5 4)⟩,
    ⟨(word6 5 3 4 2 0 1), 31, (word6 2 5 3 4 0 1), (word6 0 3 1 2 5 4)⟩]
theorem checked64_48 : checkStep false false seed6_48 stage65 cert64_48 = true := by decide +kernel
def cert64_49 : List SymCert := [
    ⟨(word6 4 3 5 0 2 1), 35, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 4 3 5 2 1 0), 36, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 4 3 0 2 1), 36, (word6 0 1 2 4 5 3), (word6 0 1 2 4 5 3)⟩,
    ⟨(word6 5 4 3 2 1 0), 3, (word6 0 4 2 3 5 1), (word6 1 5 3 2 4 0)⟩]
theorem checked64_49 : checkStep false false seed6_49 stage65 cert64_49 = true := by decide +kernel
def cert64_50 : List SymCert := [
    ⟨(word6 4 3 5 0 2 1), 37, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 4 1 2 3 0), 5, (word6 4 2 1 3 5 0), (word6 1 4 3 0 2 5)⟩]
theorem checked64_50 : checkStep false false seed6_50 stage65 cert64_50 = true := by decide +kernel
def cert64_51 : List SymCert := [
    ⟨(word6 4 5 1 0 3 2), 38, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 4 5 1 2 3 0), 39, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 4 5 3 0 1 2), 39, (word6 1 0 3 2 5 4), (word6 1 0 3 2 5 4)⟩,
    ⟨(word6 4 5 3 2 1 0), 29, (word6 2 4 0 1 3 5), (word6 2 4 0 1 3 5)⟩,
    ⟨(word6 5 4 1 0 3 2), 39, (word6 3 5 1 4 0 2), (word6 3 5 1 4 0 2)⟩,
    ⟨(word6 5 4 1 2 3 0), 29, (word6 0 3 2 5 4 1), (word6 0 3 2 5 4 1)⟩,
    ⟨(word6 5 4 3 0 1 2), 29, (word6 3 0 5 2 1 4), (word6 3 0 5 2 1 4)⟩,
    ⟨(word6 5 4 3 2 1 0), 11, (word6 0 3 5 4 2 1), (word6 1 2 4 5 3 0)⟩]
theorem checked64_51 : checkStep false false seed6_51 stage65 cert64_51 = true := by decide +kernel
def cert64_52 : List SymCert := [
    ⟨(word6 4 5 1 0 3 2), 39, (word6 4 0 2 3 5 1), (word6 4 0 2 3 5 1)⟩,
    ⟨(word6 4 5 3 1 2 0), 4, (word6 2 0 4 3 1 5), (word6 0 4 2 1 5 3)⟩,
    ⟨(word6 5 4 1 0 3 2), 37, (word6 1 5 0 3 2 4), (word6 3 1 4 0 5 2)⟩,
    ⟨(word6 5 4 3 1 2 0), 14, (word6 0 4 5 3 1 2), (word6 2 1 3 4 5 0)⟩]
theorem checked64_52 : checkStep false false seed6_52 stage65 cert64_52 = true := by decide +kernel
def cert64_53 : List SymCert := [
    ⟨(word6 4 0 5 1 3 2), 22, (word6 3 4 1 5 2 0), (word6 2 3 0 4 5 1)⟩,
    ⟨(word6 5 4 3 0 2 1), 22, (word6 4 3 2 0 1 5), (word6 5 1 0 4 2 3)⟩]
theorem checked64_53 : checkStep false false seed6_53 stage65 cert64_53 = true := by decide +kernel
def cert64_54 : List SymCert := [
    ⟨(word6 2 0 1 5 3 4), 2, (word6 0 2 4 5 1 3), (word6 4 0 2 3 5 1)⟩,
    ⟨(word6 2 0 4 5 3 1), 32, (word6 3 4 0 1 2 5), (word6 1 2 5 4 0 3)⟩,
    ⟨(word6 2 3 1 5 0 4), 32, (word6 4 0 3 2 5 1), (word6 2 5 1 0 3 4)⟩,
    ⟨(word6 2 3 4 5 0 1), 37, (word6 0 2 1 4 5 3), (word6 4 5 3 2 1 0)⟩,
    ⟨(word6 5 0 1 2 3 4), 32, (word6 0 3 4 5 1 2), (word6 5 1 2 3 4 0)⟩,
    ⟨(word6 5 0 4 2 3 1), 37, (word6 1 0 2 3 4 5), (word6 3 4 5 0 2 1)⟩,
    ⟨(word6 5 3 1 2 0 4), 37, (word6 2 1 0 5 3 4), (word6 5 3 4 1 0 2)⟩,
    ⟨(word6 5 3 4 2 0 1), 35, (word6 0 2 1 3 4 5), (word6 4 5 3 0 2 1)⟩]
theorem checked64_54 : checkStep false false seed6_54 stage65 cert64_54 = true := by decide +kernel
def cert64_55 : List SymCert := [
    ⟨(word6 2 0 1 5 3 4), 36, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩,
    ⟨(word6 5 4 3 0 2 1), 36, (word6 3 4 5 0 1 2), (word6 0 2 1 4 3 5)⟩]
theorem checked64_55 : checkStep false false seed6_55 stage65 cert64_55 = true := by decide +kernel
theorem cover64 : coverage false false stage64 stage65 := by
  unfold coverage
  simp only [Array.mem_def]
  exact
    List.forall_mem_cons.mpr ⟨⟨cert64_0,checked64_0⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_1,checked64_1⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_2,checked64_2⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_3,checked64_3⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_4,checked64_4⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_5,checked64_5⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_6,checked64_6⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_7,checked64_7⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_8,checked64_8⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_9,checked64_9⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_10,checked64_10⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_11,checked64_11⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_12,checked64_12⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_13,checked64_13⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_14,checked64_14⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_15,checked64_15⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_16,checked64_16⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_17,checked64_17⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_18,checked64_18⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_19,checked64_19⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_20,checked64_20⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_21,checked64_21⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_22,checked64_22⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_23,checked64_23⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_24,checked64_24⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_25,checked64_25⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_26,checked64_26⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_27,checked64_27⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_28,checked64_28⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_29,checked64_29⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_30,checked64_30⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_31,checked64_31⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_32,checked64_32⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_33,checked64_33⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_34,checked64_34⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_35,checked64_35⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_36,checked64_36⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_37,checked64_37⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_38,checked64_38⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_39,checked64_39⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_40,checked64_40⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_41,checked64_41⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_42,checked64_42⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_43,checked64_43⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_44,checked64_44⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_45,checked64_45⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_46,checked64_46⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_47,checked64_47⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_48,checked64_48⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_49,checked64_49⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_50,checked64_50⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_51,checked64_51⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_52,checked64_52⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_53,checked64_53⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_54,checked64_54⟩,
    List.forall_mem_cons.mpr ⟨⟨cert64_55,checked64_55⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
def stage6_6_0 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 3 4 5 0 1), (word6 3 2 5 4 1 0), (word6 4 5 0 1 2 3), (word6 5 4 1 0 3 2)]
def stage6_6_1 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 3 4 5 0 1), (word6 3 2 5 4 1 0), (word6 4 5 0 1 3 2), (word6 5 4 1 0 2 3)]
def stage6_6_2 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 3 4 5 0 1), (word6 3 4 5 0 1 2), (word6 4 5 0 1 2 3), (word6 5 2 1 4 3 0)]
def stage6_6_3 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 3 4 5 0 1), (word6 3 4 5 1 2 0), (word6 4 5 1 0 3 2), (word6 5 2 0 4 1 3)]
def stage6_6_4 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 1 3), (word6 3 5 1 4 0 2), (word6 4 2 5 0 3 1), (word6 5 3 4 1 2 0)]
def stage6_6_5 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 1 3), (word6 3 5 1 4 0 2), (word6 4 2 5 1 3 0), (word6 5 3 4 0 2 1)]
def stage6_6_6 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 1 3), (word6 3 5 1 4 2 0), (word6 4 3 5 1 0 2), (word6 5 2 4 0 3 1)]
def stage6_6_7 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 1 3), (word6 3 5 4 0 2 1), (word6 4 3 5 1 0 2), (word6 5 2 1 4 3 0)]
def stage6_6_8 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 3 1), (word6 3 5 1 4 2 0), (word6 4 2 5 1 0 3), (word6 5 3 4 0 1 2)]
def stage6_6_9 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 3 1), (word6 3 5 4 0 1 2), (word6 4 2 5 1 0 3), (word6 5 3 1 4 2 0)]
def stage6_6_10 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 3 1), (word6 3 5 4 0 1 2), (word6 4 3 5 1 2 0), (word6 5 2 1 4 0 3)]
def stage6_6_11 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 2 5 4), (word6 2 4 0 5 3 1), (word6 3 5 4 1 0 2), (word6 4 2 5 0 1 3), (word6 5 3 1 4 2 0)]
def stage6_6_12 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 0 5 1 4), (word6 3 4 5 0 2 1), (word6 4 5 1 2 0 3), (word6 5 2 4 1 3 0)]
def stage6_6_13 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 0 5 1 4), (word6 3 4 5 0 2 1), (word6 4 5 1 2 3 0), (word6 5 2 4 1 0 3)]
def stage6_6_14 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 1 5 0 4), (word6 3 4 5 1 2 0), (word6 4 5 0 2 3 1), (word6 5 2 4 0 1 3)]
def stage6_6_15 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 1 5 0 4), (word6 3 5 4 1 2 0), (word6 4 2 5 0 1 3), (word6 5 4 0 2 3 1)]
def stage6_6_16 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 4 5 0 1), (word6 3 2 5 0 1 4), (word6 4 5 0 1 2 3), (word6 5 4 1 2 3 0)]
def stage6_6_17 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 4 5 0 1), (word6 3 2 5 0 1 4), (word6 4 5 1 2 3 0), (word6 5 4 0 1 2 3)]
def stage6_6_18 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 4 5 0 1), (word6 3 4 5 2 1 0), (word6 4 5 0 1 2 3), (word6 5 2 1 0 3 4)]
def stage6_6_19 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 3 4 5 1 0), (word6 3 5 1 0 2 4), (word6 4 2 5 1 0 3), (word6 5 4 0 2 3 1)]
def stage6_6_20 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 0 3 4 5 2), (word6 2 4 0 5 3 1), (word6 3 5 1 0 2 4), (word6 4 2 5 1 0 3), (word6 5 3 4 2 1 0)]
def stage6_6_21 : List Tail := [(word6 0 1 2 3 4 5), (word6 1 2 0 4 5 3), (word6 2 0 1 5 3 4), (word6 3 5 4 1 0 2), (word6 4 3 5 2 1 0), (word6 5 4 3 0 2 1)]
def stage66 : Array (List Tail) := #[stage6_6_0, stage6_6_1, stage6_6_2, stage6_6_3, stage6_6_4, stage6_6_5, stage6_6_6, stage6_6_7, stage6_6_8, stage6_6_9, stage6_6_10, stage6_6_11, stage6_6_12, stage6_6_13, stage6_6_14, stage6_6_15, stage6_6_16, stage6_6_17, stage6_6_18, stage6_6_19, stage6_6_20, stage6_6_21]
def cert65_0 : List SymCert := [
    ⟨(word6 5 4 1 0 3 2), 0, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_0 : checkStep false false stage6_5_0 stage66 cert65_0 = true := by decide +kernel
def cert65_1 : List SymCert := [
    ⟨(word6 5 4 1 0 2 3), 1, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_1 : checkStep false false stage6_5_1 stage66 cert65_1 = true := by decide +kernel
def cert65_2 : List SymCert := [
    ⟨(word6 5 2 1 4 3 0), 2, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_2 : checkStep false false stage6_5_2 stage66 cert65_2 = true := by decide +kernel
def cert65_3 : List SymCert := [
    ⟨(word6 4 5 0 1 2 3), 2, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_3 : checkStep false false stage6_5_3 stage66 cert65_3 = true := by decide +kernel
def cert65_4 : List SymCert := [
    ⟨(word6 5 2 0 4 1 3), 3, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_4 : checkStep false false stage6_5_4 stage66 cert65_4 = true := by decide +kernel
def cert65_5 : List SymCert := [
    ⟨(word6 4 5 1 0 3 2), 3, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_5 : checkStep false false stage6_5_5 stage66 cert65_5 = true := by decide +kernel
def cert65_6 : List SymCert := [
    ⟨(word6 5 3 4 1 2 0), 4, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_6 : checkStep false false stage6_5_6 stage66 cert65_6 = true := by decide +kernel
def cert65_7 : List SymCert := [
    ⟨(word6 5 3 4 0 2 1), 5, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_7 : checkStep false false stage6_5_7 stage66 cert65_7 = true := by decide +kernel
def cert65_8 : List SymCert := [
    ⟨(word6 5 2 4 0 3 1), 6, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_8 : checkStep false false stage6_5_8 stage66 cert65_8 = true := by decide +kernel
def cert65_9 : List SymCert := [
    ⟨(word6 4 3 5 1 0 2), 6, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_9 : checkStep false false stage6_5_9 stage66 cert65_9 = true := by decide +kernel
def cert65_10 : List SymCert := [
    ⟨(word6 4 2 5 0 3 1), 5, (word6 0 2 1 4 3 5), (word6 0 2 1 4 3 5)⟩]
theorem checked65_10 : checkStep false false stage6_5_10 stage66 cert65_10 = true := by decide +kernel
def cert65_11 : List SymCert := [
    ⟨(word6 5 2 1 4 3 0), 7, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_11 : checkStep false false stage6_5_11 stage66 cert65_11 = true := by decide +kernel
def cert65_12 : List SymCert := [
    ⟨(word6 5 3 4 0 1 2), 8, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_12 : checkStep false false stage6_5_12 stage66 cert65_12 = true := by decide +kernel
def cert65_13 : List SymCert := [
    ⟨(word6 5 3 1 4 2 0), 9, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_13 : checkStep false false stage6_5_13 stage66 cert65_13 = true := by decide +kernel
def cert65_14 : List SymCert := [
    ⟨(word6 5 2 1 4 0 3), 10, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_14 : checkStep false false stage6_5_14 stage66 cert65_14 = true := by decide +kernel
def cert65_15 : List SymCert := [
    ⟨(word6 5 3 1 4 2 0), 11, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_15 : checkStep false false stage6_5_15 stage66 cert65_15 = true := by decide +kernel
def cert65_16 : List SymCert := [
    ⟨(word6 5 2 4 1 3 0), 12, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_16 : checkStep false false stage6_5_16 stage66 cert65_16 = true := by decide +kernel
def cert65_17 : List SymCert := [
    ⟨(word6 5 2 4 1 0 3), 13, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_17 : checkStep false false stage6_5_17 stage66 cert65_17 = true := by decide +kernel
def cert65_18 : List SymCert := [
    ⟨(word6 4 5 1 2 0 3), 13, (word6 0 3 1 4 2 5), (word6 0 3 1 4 2 5)⟩]
theorem checked65_18 : checkStep false false stage6_5_18 stage66 cert65_18 = true := by decide +kernel
def cert65_19 : List SymCert := [
    ⟨(word6 5 4 1 2 0 3), 9, (word6 0 1 2 5 4 3), (word6 2 5 0 3 1 4)⟩]
theorem checked65_19 : checkStep false false stage6_5_19 stage66 cert65_19 = true := by decide +kernel
def cert65_20 : List SymCert := [
    ⟨(word6 5 2 4 0 1 3), 14, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_20 : checkStep false false stage6_5_20 stage66 cert65_20 = true := by decide +kernel
def cert65_21 : List SymCert := [
    ⟨(word6 5 2 4 0 3 1), 14, (word6 0 1 3 4 5 2), (word6 0 1 3 4 5 2)⟩]
theorem checked65_21 : checkStep false false stage6_5_21 stage66 cert65_21 = true := by decide +kernel
def cert65_22 : List SymCert := [
    ⟨(word6 5 4 0 2 3 1), 15, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_22 : checkStep false false stage6_5_22 stage66 cert65_22 = true := by decide +kernel
def cert65_23 : List SymCert := [
    ⟨(word6 5 4 0 2 1 3), 9, (word6 1 0 4 3 2 5), (word6 5 2 1 4 0 3)⟩]
theorem checked65_23 : checkStep false false stage6_5_23 stage66 cert65_23 = true := by decide +kernel
def cert65_24 : List SymCert := [
    ⟨(word6 4 2 5 0 1 3), 15, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_24 : checkStep false false stage6_5_24 stage66 cert65_24 = true := by decide +kernel
def cert65_25 : List SymCert := [
    ⟨(word6 5 4 1 2 3 0), 16, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_25 : checkStep false false stage6_5_25 stage66 cert65_25 = true := by decide +kernel
def cert65_26 : List SymCert := [
    ⟨(word6 5 4 0 1 2 3), 17, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_26 : checkStep false false stage6_5_26 stage66 cert65_26 = true := by decide +kernel
def cert65_27 : List SymCert := [
    ⟨(word6 5 2 1 0 3 4), 18, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_27 : checkStep false false stage6_5_27 stage66 cert65_27 = true := by decide +kernel
def cert65_28 : List SymCert := [
    ⟨(word6 5 4 1 2 3 0), 17, (word6 0 3 2 5 4 1), (word6 0 3 2 5 4 1)⟩]
theorem checked65_28 : checkStep false false stage6_5_28 stage66 cert65_28 = true := by decide +kernel
def cert65_29 : List SymCert := [
    ⟨(word6 4 2 5 1 3 0), 10, (word6 0 2 1 5 3 4), (word6 2 0 5 3 4 1)⟩]
theorem checked65_29 : checkStep false false stage6_5_29 stage66 cert65_29 = true := by decide +kernel
def cert65_30 : List SymCert := [
    ⟨(word6 5 4 0 2 3 1), 19, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_30 : checkStep false false stage6_5_30 stage66 cert65_30 = true := by decide +kernel
def cert65_31 : List SymCert := [
    ⟨(word6 4 2 5 1 0 3), 19, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_31 : checkStep false false stage6_5_31 stage66 cert65_31 = true := by decide +kernel
def cert65_32 : List SymCert := [
    ⟨(word6 3 5 1 2 0 4), 3, (word6 0 4 2 5 3 1), (word6 5 1 4 2 0 3)⟩]
theorem checked65_32 : checkStep false false stage6_5_32 stage66 cert65_32 = true := by decide +kernel
def cert65_33 : List SymCert := [
    ⟨(word6 5 3 4 2 1 0), 20, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_33 : checkStep false false stage6_5_33 stage66 cert65_33 = true := by decide +kernel
def cert65_34 : List SymCert := [
    ⟨(word6 5 3 4 1 2 0), 6, (word6 0 2 5 3 4 1), (word6 1 3 4 2 5 0)⟩]
theorem checked65_34 : checkStep false false stage6_5_34 stage66 cert65_34 = true := by decide +kernel
def cert65_35 : List SymCert := [
    ⟨(word6 5 4 3 2 1 0), 2, (word6 0 2 4 5 3 1), (word6 1 3 5 4 2 0)⟩]
theorem checked65_35 : checkStep false false stage6_5_35 stage66 cert65_35 = true := by decide +kernel
def cert65_36 : List SymCert := [
    ⟨(word6 5 4 3 0 2 1), 21, (word6 0 1 2 3 4 5), (word6 0 1 2 3 4 5)⟩]
theorem checked65_36 : checkStep false false stage6_5_36 stage66 cert65_36 = true := by decide +kernel
def cert65_37 : List SymCert := [
    ⟨(word6 5 4 1 2 3 0), 3, (word6 0 3 5 2 1 4), (word6 5 0 2 4 3 1)⟩]
theorem checked65_37 : checkStep false false stage6_5_37 stage66 cert65_37 = true := by decide +kernel
def cert65_38 : List SymCert := [
    ⟨(word6 5 4 3 2 1 0), 7, (word6 0 2 4 5 3 1), (word6 1 3 5 4 2 0)⟩]
theorem checked65_38 : checkStep false false stage6_5_38 stage66 cert65_38 = true := by decide +kernel
def cert65_39 : List SymCert := [
    ⟨(word6 5 4 3 0 1 2), 10, (word6 5 0 4 1 2 3), (word6 3 2 1 5 0 4)⟩]
theorem checked65_39 : checkStep false false stage6_5_39 stage66 cert65_39 = true := by decide +kernel
theorem cover65 : coverage false false stage65 stage66 := by
  unfold coverage
  simp only [Array.mem_def]
  exact
    List.forall_mem_cons.mpr ⟨⟨cert65_0,checked65_0⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_1,checked65_1⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_2,checked65_2⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_3,checked65_3⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_4,checked65_4⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_5,checked65_5⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_6,checked65_6⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_7,checked65_7⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_8,checked65_8⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_9,checked65_9⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_10,checked65_10⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_11,checked65_11⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_12,checked65_12⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_13,checked65_13⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_14,checked65_14⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_15,checked65_15⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_16,checked65_16⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_17,checked65_17⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_18,checked65_18⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_19,checked65_19⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_20,checked65_20⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_21,checked65_21⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_22,checked65_22⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_23,checked65_23⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_24,checked65_24⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_25,checked65_25⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_26,checked65_26⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_27,checked65_27⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_28,checked65_28⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_29,checked65_29⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_30,checked65_30⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_31,checked65_31⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_32,checked65_32⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_33,checked65_33⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_34,checked65_34⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_35,checked65_35⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_36,checked65_36⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_37,checked65_37⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_38,checked65_38⟩,
    List.forall_mem_cons.mpr ⟨⟨cert65_39,checked65_39⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packing43.Seeds
