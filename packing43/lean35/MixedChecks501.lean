import MixedStage500
import MixedStage501
import MixedOrbitCheck

/- Jasonodomjr2 with ChatGPT. Verified transitions between partial grid families. -/
namespace Packing43.Mixed.Orbit
open Seeds
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

private def cert501_0 : Batch := [
  (m500_0,[⟨r2153.2,0,r0.2,r0.2⟩]),
  (m500_1,[⟨r2111.2,1,r0.2,r0.2⟩]),
  (m500_2,[⟨r2153.2,2,r0.2,r0.2⟩]),
  (m500_3,[⟨r2111.2,3,r0.2,r0.2⟩]),
  (m500_4,[⟨r2152.2,4,r0.2,r0.2⟩]),
  (m500_5,[⟨r2110.2,5,r0.2,r0.2⟩]),
  (m500_6,[⟨r2152.2,6,r0.2,r0.2⟩]),
  (m500_7,[⟨r2110.2,7,r0.2,r0.2⟩]),
  (m500_8,[⟨r2103.2,8,r0.2,r0.2⟩]),
  (m500_9,[⟨r2073.2,9,r0.2,r0.2⟩])]

private theorem cert501_0_ok : test 2 stage501 cert501_0 = true := by decide +kernel

private def cert501_1 : Batch := [
  (m500_10,[⟨r2127.2,10,r0.2,r0.2⟩]),
  (m500_11,[⟨r2073.2,11,r0.2,r0.2⟩]),
  (m500_12,[⟨r2103.2,12,r0.2,r0.2⟩]),
  (m500_13,[⟨r2125.2,13,r0.2,r0.2⟩]),
  (m500_14,[⟨r2101.2,14,r0.2,r0.2⟩]),
  (m500_15,[⟨r2101.2,15,r0.2,r0.2⟩]),
  (m500_16,[⟨r2101.2,16,r0.2,r0.2⟩]),
  (m500_17,[⟨r2110.2,17,r0.2,r0.2⟩]),
  (m500_18,[⟨r2101.2,18,r0.2,r0.2⟩]),
  (m500_19,[⟨r2073.2,19,r0.2,r0.2⟩])]

private theorem cert501_1_ok : test 2 stage501 cert501_1 = true := by decide +kernel

private def cert501_2 : Batch := [
  (m500_20,[⟨r2073.2,20,r0.2,r0.2⟩]),
  (m500_21,[⟨r2101.2,21,r0.2,r0.2⟩]),
  (m500_22,[⟨r2110.2,22,r0.2,r0.2⟩]),
  (m500_23,[⟨r2152.2,23,r0.2,r0.2⟩]),
  (m500_24,[⟨r2110.2,24,r0.2,r0.2⟩]),
  (m500_25,[⟨r2156.2,25,r0.2,r0.2⟩]),
  (m500_26,[⟨r2154.2,26,r0.2,r0.2⟩]),
  (m500_27,[⟨r2086.2,27,r0.2,r0.2⟩]),
  (m500_28,[⟨r2086.2,28,r0.2,r0.2⟩]),
  (m500_29,[⟨r2156.2,29,r0.2,r0.2⟩])]

private theorem cert501_2_ok : test 2 stage501 cert501_2 = true := by decide +kernel

private def cert501_3 : Batch := [
  (m500_30,[⟨r2132.2,30,r0.2,r0.2⟩]),
  (m500_31,[⟨r2130.2,31,r0.2,r0.2⟩]),
  (m500_32,[⟨r2086.2,32,r0.2,r0.2⟩]),
  (m500_33,[⟨r2086.2,33,r0.2,r0.2⟩]),
  (m500_34,[⟨r2067.2,34,r0.2,r0.2⟩]),
  (m500_35,[⟨r2067.2,35,r0.2,r0.2⟩]),
  (m500_36,[⟨r2067.2,36,r0.2,r0.2⟩]),
  (m500_37,[⟨r2067.2,37,r0.2,r0.2⟩]),
  (m500_38,[⟨r2067.2,38,r0.2,r0.2⟩]),
  (m500_39,[⟨r2067.2,39,r0.2,r0.2⟩])]

private theorem cert501_3_ok : test 2 stage501 cert501_3 = true := by decide +kernel

private def cert501_4 : Batch := [
  (m500_40,[⟨r2067.2,40,r0.2,r0.2⟩]),
  (m500_41,[⟨r2067.2,41,r0.2,r0.2⟩]),
  (m500_42,[⟨r2067.2,42,r0.2,r0.2⟩]),
  (m500_43,[⟨r2067.2,43,r0.2,r0.2⟩]),
  (m500_44,[⟨r2067.2,44,r0.2,r0.2⟩]),
  (m500_45,[⟨r2067.2,45,r0.2,r0.2⟩]),
  (m500_46,[⟨r2087.2,46,r0.2,r0.2⟩]),
  (m500_47,[⟨r2131.2,47,r0.2,r0.2⟩]),
  (m500_48,[⟨r2110.2,48,r0.2,r0.2⟩]),
  (m500_49,[⟨r2081.2,49,r0.2,r0.2⟩])]

private theorem cert501_4_ok : test 2 stage501 cert501_4 = true := by decide +kernel

private def cert501_5 : Batch := [
  (m500_50,[⟨r2087.2,50,r0.2,r0.2⟩]),
  (m500_51,[⟨r2104.2,51,r0.2,r0.2⟩]),
  (m500_52,[⟨r2110.2,52,r0.2,r0.2⟩]),
  (m500_53,[⟨r2155.2,53,r0.2,r0.2⟩]),
  (m500_54,[⟨r2153.2,54,r0.2,r0.2⟩]),
  (m500_55,[⟨r2153.2,55,r0.2,r0.2⟩]),
  (m500_56,[⟨r2105.2,56,r0.2,r0.2⟩]),
  (m500_57,[⟨r2081.2,57,r0.2,r0.2⟩]),
  (m500_58,[⟨r2155.2,58,r0.2,r0.2⟩]),
  (m500_59,[⟨r2141.2,59,r0.2,r0.2⟩])]

private theorem cert501_5_ok : test 2 stage501 cert501_5 = true := by decide +kernel

private def cert501_6 : Batch := [
  (m500_60,[⟨r2087.2,60,r0.2,r0.2⟩]),
  (m500_61,[⟨r2129.2,61,r0.2,r0.2⟩]),
  (m500_62,[⟨r2129.2,62,r0.2,r0.2⟩]),
  (m500_63,[⟨r2131.2,63,r0.2,r0.2⟩]),
  (m500_64,[⟨r2153.2,64,r0.2,r0.2⟩]),
  (m500_65,[⟨r2129.2,65,r0.2,r0.2⟩]),
  (m500_66,[⟨r2141.2,66,r0.2,r0.2⟩]),
  (m500_67,[⟨r2155.2,67,r0.2,r0.2⟩]),
  (m500_68,[⟨r2141.2,68,r0.2,r0.2⟩]),
  (m500_69,[⟨r2153.2,69,r0.2,r0.2⟩])]

private theorem cert501_6_ok : test 2 stage501 cert501_6 = true := by decide +kernel

private def cert501_7 : Batch := [
  (m500_70,[⟨r2129.2,70,r0.2,r0.2⟩]),
  (m500_71,[⟨r2111.2,71,r0.2,r0.2⟩]),
  (m500_72,[⟨r2153.2,72,r0.2,r0.2⟩]),
  (m500_73,[⟨r2129.2,73,r0.2,r0.2⟩]),
  (m500_74,[⟨r2081.2,74,r0.2,r0.2⟩]),
  (m500_75,[⟨r2129.2,75,r0.2,r0.2⟩]),
  (m500_76,[⟨r2129.2,76,r0.2,r0.2⟩]),
  (m500_77,[⟨r2153.2,77,r0.2,r0.2⟩]),
  (m500_78,[⟨r2129.2,78,r0.2,r0.2⟩]),
  (m500_79,[⟨r2153.2,79,r0.2,r0.2⟩])]

private theorem cert501_7_ok : test 2 stage501 cert501_7 = true := by decide +kernel

private def cert501_8 : Batch := [
  (m500_80,[⟨r2129.2,80,r0.2,r0.2⟩]),
  (m500_81,[⟨r2130.2,81,r0.2,r0.2⟩]),
  (m500_82,[⟨r2116.2,82,r0.2,r0.2⟩]),
  (m500_83,[⟨r2130.2,83,r0.2,r0.2⟩]),
  (m500_84,[⟨r2140.2,84,r0.2,r0.2⟩]),
  (m500_85,[⟨r2105.2,85,r0.2,r0.2⟩]),
  (m500_86,[⟨r2081.2,86,r0.2,r0.2⟩]),
  (m500_87,[⟨r2130.2,87,r0.2,r0.2⟩]),
  (m500_88,[⟨r2081.2,88,r0.2,r0.2⟩]),
  (m500_89,[⟨r2111.2,89,r0.2,r0.2⟩])]

private theorem cert501_8_ok : test 2 stage501 cert501_8 = true := by decide +kernel

private def cert501_9 : Batch := [
  (m500_90,[⟨r2111.2,90,r0.2,r0.2⟩]),
  (m500_91,[⟨r2110.2,91,r0.2,r0.2⟩]),
  (m500_92,[⟨r2110.2,92,r0.2,r0.2⟩]),
  (m500_93,[⟨r2111.2,93,r0.2,r0.2⟩]),
  (m500_94,[⟨r2152.2,94,r0.2,r0.2⟩]),
  (m500_95,[⟨r2110.2,95,r0.2,r0.2⟩]),
  (m500_96,[⟨r2086.2,96,r0.2,r0.2⟩]),
  (m500_97,[⟨r2153.2,97,r0.2,r0.2⟩]),
  (m500_98,[⟨r2086.2,98,r0.2,r0.2⟩]),
  (m500_99,[⟨r2130.2,99,r0.2,r0.2⟩])]

private theorem cert501_9_ok : test 2 stage501 cert501_9 = true := by decide +kernel

private def cert501_10 : Batch := [
  (m500_100,[⟨r2153.2,100,r0.2,r0.2⟩]),
  (m500_101,[⟨r2091.2,101,r0.2,r0.2⟩]),
  (m500_102,[⟨r2111.2,102,r0.2,r0.2⟩]),
  (m500_103,[⟨r2130.2,103,r0.2,r0.2⟩]),
  (m500_104,[⟨r2086.2,104,r0.2,r0.2⟩]),
  (m500_105,[⟨r2062.2,105,r0.2,r0.2⟩]),
  (m500_106,[⟨r2062.2,106,r0.2,r0.2⟩]),
  (m500_107,[⟨r2049.2,107,r0.2,r0.2⟩]),
  (m500_108,[⟨r2063.2,108,r0.2,r0.2⟩])]

private theorem cert501_10_ok : test 2 stage501 cert501_10 = true := by decide +kernel

theorem steps501 : Steps 2 stage500 stage501 := by
  apply fromBatches [cert501_0,cert501_1,cert501_2,cert501_3,cert501_4,cert501_5,cert501_6,cert501_7,cert501_8,cert501_9,cert501_10] (by rfl)
  exact
    List.forall_mem_cons.mpr ⟨cert501_0_ok,
    List.forall_mem_cons.mpr ⟨cert501_1_ok,
    List.forall_mem_cons.mpr ⟨cert501_2_ok,
    List.forall_mem_cons.mpr ⟨cert501_3_ok,
    List.forall_mem_cons.mpr ⟨cert501_4_ok,
    List.forall_mem_cons.mpr ⟨cert501_5_ok,
    List.forall_mem_cons.mpr ⟨cert501_6_ok,
    List.forall_mem_cons.mpr ⟨cert501_7_ok,
    List.forall_mem_cons.mpr ⟨cert501_8_ok,
    List.forall_mem_cons.mpr ⟨cert501_9_ok,
    List.forall_mem_cons.mpr ⟨cert501_10_ok,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Packing43.Mixed.Orbit
#print axioms Packing43.Mixed.Orbit.steps501
