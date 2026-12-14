import MixedStage500
import MixedStage510
import MixedOrbitCheck

/- Jasonodomjr2 with ChatGPT. Verified transitions between partial grid families. -/
namespace Packing43.Mixed.Orbit
open Seeds
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

private def cert510_0 : Batch := [
  (m500_0,[⟨r2037.2,0,r0.2,r0.2⟩]),
  (m500_1,[⟨r2035.2,1,r0.2,r0.2⟩]),
  (m500_2,[⟨r2037.2,2,r0.2,r0.2⟩]),
  (m500_3,[⟨r2035.2,3,r0.2,r0.2⟩]),
  (m500_4,[⟨r2013.2,4,r0.2,r0.2⟩]),
  (m500_5,[⟨r2011.2,5,r0.2,r0.2⟩]),
  (m500_6,[⟨r2013.2,6,r0.2,r0.2⟩]),
  (m500_7,[⟨r2011.2,7,r0.2,r0.2⟩]),
  (m500_8,[⟨r2028.2,8,r0.2,r0.2⟩]),
  (m500_9,[⟨r2016.2,9,r0.2,r0.2⟩])]

private theorem cert510_0_ok : test 1 stage510 cert510_0 = true := by decide +kernel

private def cert510_1 : Batch := [
  (m500_10,[⟨r2030.2,10,r0.2,r0.2⟩]),
  (m500_11,[⟨r2016.2,11,r0.2,r0.2⟩]),
  (m500_12,[⟨r2028.2,12,r0.2,r0.2⟩]),
  (m500_13,[⟨r1988.2,13,r0.2,r0.2⟩]),
  (m500_14,[⟨r1986.2,14,r0.2,r0.2⟩]),
  (m500_15,[⟨r1986.2,15,r0.2,r0.2⟩]),
  (m500_16,[⟨r1986.2,16,r0.2,r0.2⟩]),
  (m500_17,[⟨r2011.2,17,r0.2,r0.2⟩]),
  (m500_18,[⟨r1986.2,18,r0.2,r0.2⟩]),
  (m500_19,[⟨r2016.2,19,r0.2,r0.2⟩])]

private theorem cert510_1_ok : test 1 stage510 cert510_1 = true := by decide +kernel

private def cert510_2 : Batch := [
  (m500_20,[⟨r2016.2,20,r0.2,r0.2⟩]),
  (m500_21,[⟨r1986.2,21,r0.2,r0.2⟩]),
  (m500_22,[⟨r2011.2,22,r0.2,r0.2⟩]),
  (m500_23,[⟨r2013.2,23,r0.2,r0.2⟩]),
  (m500_24,[⟨r2011.2,24,r0.2,r0.2⟩]),
  (m500_25,[⟨r2009.2,25,r0.2,r0.2⟩]),
  (m500_26,[⟨r1985.2,26,r0.2,r0.2⟩]),
  (m500_27,[⟨r1997.2,27,r0.2,r0.2⟩]),
  (m500_28,[⟨r1997.2,28,r0.2,r0.2⟩]),
  (m500_29,[⟨r2009.2,29,r0.2,r0.2⟩])]

private theorem cert510_2_ok : test 1 stage510 cert510_2 = true := by decide +kernel

private def cert510_3 : Batch := [
  (m500_30,[⟨r2008.2,30,r0.2,r0.2⟩]),
  (m500_31,[⟨r1984.2,31,r0.2,r0.2⟩]),
  (m500_32,[⟨r1997.2,32,r0.2,r0.2⟩]),
  (m500_33,[⟨r1997.2,33,r0.2,r0.2⟩]),
  (m500_34,[⟨r1948.2,34,r0.2,r0.2⟩]),
  (m500_35,[⟨r1948.2,35,r0.2,r0.2⟩]),
  (m500_36,[⟨r1948.2,36,r0.2,r0.2⟩]),
  (m500_37,[⟨r1948.2,37,r0.2,r0.2⟩]),
  (m500_38,[⟨r1948.2,38,r0.2,r0.2⟩]),
  (m500_39,[⟨r1948.2,39,r0.2,r0.2⟩])]

private theorem cert510_3_ok : test 1 stage510 cert510_3 = true := by decide +kernel

private def cert510_4 : Batch := [
  (m500_40,[⟨r1948.2,40,r0.2,r0.2⟩]),
  (m500_41,[⟨r1948.2,41,r0.2,r0.2⟩]),
  (m500_42,[⟨r1948.2,42,r0.2,r0.2⟩]),
  (m500_43,[⟨r1948.2,43,r0.2,r0.2⟩]),
  (m500_44,[⟨r1948.2,44,r0.2,r0.2⟩]),
  (m500_45,[⟨r1948.2,45,r0.2,r0.2⟩]),
  (m500_46,[⟨r2021.2,46,r0.2,r0.2⟩]),
  (m500_47,[⟨r1990.2,47,r0.2,r0.2⟩]),
  (m500_48,[⟨r2011.2,48,r0.2,r0.2⟩]),
  (m500_49,[⟨r2020.2,49,r0.2,r0.2⟩])]

private theorem cert510_4_ok : test 1 stage510 cert510_4 = true := by decide +kernel

private def cert510_5 : Batch := [
  (m500_50,[⟨r2021.2,50,r0.2,r0.2⟩]),
  (m500_51,[⟨r2010.2,51,r0.2,r0.2⟩]),
  (m500_52,[⟨r2011.2,52,r0.2,r0.2⟩]),
  (m500_53,[⟨r1991.2,53,r0.2,r0.2⟩]),
  (m500_54,[⟨r2037.2,54,r0.2,r0.2⟩]),
  (m500_55,[⟨r2037.2,55,r0.2,r0.2⟩]),
  (m500_56,[⟨r2034.2,56,r0.2,r0.2⟩]),
  (m500_57,[⟨r2020.2,57,r0.2,r0.2⟩]),
  (m500_58,[⟨r1991.2,58,r0.2,r0.2⟩]),
  (m500_59,[⟨r1967.2,59,r0.2,r0.2⟩])]

private theorem cert510_5_ok : test 1 stage510 cert510_5 = true := by decide +kernel

private def cert510_6 : Batch := [
  (m500_60,[⟨r2021.2,60,r0.2,r0.2⟩]),
  (m500_61,[⟨r2036.2,61,r0.2,r0.2⟩]),
  (m500_62,[⟨r2036.2,62,r0.2,r0.2⟩]),
  (m500_63,[⟨r1990.2,63,r0.2,r0.2⟩]),
  (m500_64,[⟨r2037.2,64,r0.2,r0.2⟩]),
  (m500_65,[⟨r2036.2,65,r0.2,r0.2⟩]),
  (m500_66,[⟨r1967.2,66,r0.2,r0.2⟩]),
  (m500_67,[⟨r1991.2,67,r0.2,r0.2⟩]),
  (m500_68,[⟨r1967.2,68,r0.2,r0.2⟩]),
  (m500_69,[⟨r2037.2,69,r0.2,r0.2⟩])]

private theorem cert510_6_ok : test 1 stage510 cert510_6 = true := by decide +kernel

private def cert510_7 : Batch := [
  (m500_70,[⟨r2036.2,70,r0.2,r0.2⟩]),
  (m500_71,[⟨r2035.2,71,r0.2,r0.2⟩]),
  (m500_72,[⟨r2037.2,72,r0.2,r0.2⟩]),
  (m500_73,[⟨r2036.2,73,r0.2,r0.2⟩]),
  (m500_74,[⟨r2020.2,74,r0.2,r0.2⟩]),
  (m500_75,[⟨r2036.2,75,r0.2,r0.2⟩]),
  (m500_76,[⟨r2036.2,76,r0.2,r0.2⟩]),
  (m500_77,[⟨r2037.2,77,r0.2,r0.2⟩]),
  (m500_78,[⟨r2036.2,78,r0.2,r0.2⟩]),
  (m500_79,[⟨r2037.2,79,r0.2,r0.2⟩])]

private theorem cert510_7_ok : test 1 stage510 cert510_7 = true := by decide +kernel

private def cert510_8 : Batch := [
  (m500_80,[⟨r2036.2,80,r0.2,r0.2⟩]),
  (m500_81,[⟨r1984.2,81,r0.2,r0.2⟩]),
  (m500_82,[⟨r1960.2,82,r0.2,r0.2⟩]),
  (m500_83,[⟨r1984.2,83,r0.2,r0.2⟩]),
  (m500_84,[⟨r1961.2,84,r0.2,r0.2⟩]),
  (m500_85,[⟨r2034.2,85,r0.2,r0.2⟩]),
  (m500_86,[⟨r2020.2,86,r0.2,r0.2⟩]),
  (m500_87,[⟨r1984.2,87,r0.2,r0.2⟩]),
  (m500_88,[⟨r2020.2,88,r0.2,r0.2⟩]),
  (m500_89,[⟨r2035.2,89,r0.2,r0.2⟩])]

private theorem cert510_8_ok : test 1 stage510 cert510_8 = true := by decide +kernel

private def cert510_9 : Batch := [
  (m500_90,[⟨r2035.2,90,r0.2,r0.2⟩]),
  (m500_91,[⟨r2011.2,91,r0.2,r0.2⟩]),
  (m500_92,[⟨r2011.2,92,r0.2,r0.2⟩]),
  (m500_93,[⟨r2035.2,93,r0.2,r0.2⟩]),
  (m500_94,[⟨r2013.2,94,r0.2,r0.2⟩]),
  (m500_95,[⟨r2011.2,95,r0.2,r0.2⟩]),
  (m500_96,[⟨r1997.2,96,r0.2,r0.2⟩]),
  (m500_97,[⟨r2037.2,97,r0.2,r0.2⟩]),
  (m500_98,[⟨r1997.2,98,r0.2,r0.2⟩]),
  (m500_99,[⟨r1984.2,99,r0.2,r0.2⟩])]

private theorem cert510_9_ok : test 1 stage510 cert510_9 = true := by decide +kernel

private def cert510_10 : Batch := [
  (m500_100,[⟨r2037.2,100,r0.2,r0.2⟩]),
  (m500_101,[⟨r1962.2,101,r0.2,r0.2⟩]),
  (m500_102,[⟨r2035.2,102,r0.2,r0.2⟩]),
  (m500_103,[⟨r1984.2,103,r0.2,r0.2⟩]),
  (m500_104,[⟨r1997.2,104,r0.2,r0.2⟩]),
  (m500_105,[⟨r1937.2,105,r0.2,r0.2⟩]),
  (m500_106,[⟨r1937.2,106,r0.2,r0.2⟩]),
  (m500_107,[⟨r1938.2,107,r0.2,r0.2⟩]),
  (m500_108,[⟨r1943.2,108,r0.2,r0.2⟩])]

private theorem cert510_10_ok : test 1 stage510 cert510_10 = true := by decide +kernel

theorem steps510 : Steps 1 stage500 stage510 := by
  apply fromBatches [cert510_0,cert510_1,cert510_2,cert510_3,cert510_4,cert510_5,cert510_6,cert510_7,cert510_8,cert510_9,cert510_10] (by rfl)
  exact
    List.forall_mem_cons.mpr ⟨cert510_0_ok,
    List.forall_mem_cons.mpr ⟨cert510_1_ok,
    List.forall_mem_cons.mpr ⟨cert510_2_ok,
    List.forall_mem_cons.mpr ⟨cert510_3_ok,
    List.forall_mem_cons.mpr ⟨cert510_4_ok,
    List.forall_mem_cons.mpr ⟨cert510_5_ok,
    List.forall_mem_cons.mpr ⟨cert510_6_ok,
    List.forall_mem_cons.mpr ⟨cert510_7_ok,
    List.forall_mem_cons.mpr ⟨cert510_8_ok,
    List.forall_mem_cons.mpr ⟨cert510_9_ok,
    List.forall_mem_cons.mpr ⟨cert510_10_ok,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Packing43.Mixed.Orbit
#print axioms Packing43.Mixed.Orbit.steps510
