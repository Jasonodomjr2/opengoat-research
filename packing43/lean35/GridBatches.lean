import GridBatch500_00
import GridBatch500_01
import GridBatch500_02
import GridBatch500_03
import GridBatch500_04
import GridBatch311_00
import GridBatch311_01
import GridBatch311_02
import GridBatch311_03
import GridBatch311_04
import GridBatch311_05
import GridBatch311_06
import GridBatch311_07
import GridBatch311_08
import GridBatch311_09
import GridBatch311_10
import GridBatch311_11
import GridBatch311_12
import GridBatch311_13
import GridBatch311_14
import GridBatch311_15
import GridBatch311_16
import GridBatch311_17
import GridBatch311_18
import GridBatch311_19
import GridBatch311_20
import GridBatch311_21
import GridBatch311_22
import GridBatch311_23
import GridBatch311_24
import GridBatch311_25
import GridBatch311_26
import GridBatch311_27
import GridBatch311_28
import GridBatch311_29
import GridBatch311_30
import GridBatch311_31
import GridBatch311_32
import GridBatch311_33
import GridBatch311_34
import GridBatch311_35
import GridBatch311_36
import GridBatch311_37
import GridBatch311_38
import GridBatch311_39
import GridBatch311_40
import GridBatch311_41
import GridBatch311_42
import GridBatch311_43
import GridBatch311_44
import GridBatch311_45
import GridBatch311_46
import GridBatch311_47
import GridBatch311_48
import GridBatch311_49
import GridBatch311_50
import GridBatch311_51
import GridBatch311_52
import GridBatch311_53
import GridBatch311_54
import GridBatch311_55
import GridBatch311_56
import GridBatch311_57
import GridBatch311_58
import GridBatch311_59
import GridBatch311_60
import GridBatch311_61
import GridBatch311_62
import GridBatch311_63
import GridBatch311_64
import GridBatch311_65
import GridBatch311_66
import GridBatch311_67
import GridBatch311_68
import GridBatch311_69
import GridBatch311_70
import GridBatch311_71
import GridBatch311_72
import GridBatch311_73
import GridBatch311_74
import GridBatch311_75
import GridBatch311_76
import GridBatch311_77
import GridBatch311_78
import GridBatch311_79
import GridBatch311_80
import GridBatch311_81
import GridBatch311_82
import GridBatch311_83
import GridBatch311_84
import GridBatch311_85
import GridBatch311_86
import GridBatch311_87
import GridBatch311_88
import GridBatch311_89
import GridBatch311_90
import GridBatch410_00
import GridBatch410_01
import GridBatch410_02
import GridBatch410_03
import GridBatch410_04
import GridBatch410_05
import GridBatch410_06
import GridBatch410_07
import GridBatch410_08
import GridBatch401_00
import GridBatch401_01
import GridBatch401_02
import GridBatch401_03
import GridBatch401_04
import GridBatch401_05
import GridBatch401_06
import GridBatch401_07
import GridBatch401_08
import GridBatch411_00
import GridBatch411_01
import GridBatch411_02
import GridBatch411_03
import GridBatch411_04
import GridBatch411_05
import GridBatch411_06
import GridBatch411_07
import GridBatch411_08
import GridBatch510_00
import GridBatch510_01
import GridBatch510_02
import GridBatch510_03
import GridBatch510_04
import GridBatch510_05
import GridBatch501_00
import GridBatch501_01
import GridBatch501_02
import GridBatch501_03
import GridBatch501_04
import GridBatch501_05
namespace Packing43.Mixed
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem all500 : Blocked stage500.toList := by
  exact (appBlocked (appBlocked valid500_0 valid500_1) (appBlocked valid500_2 (appBlocked valid500_3 valid500_4)))
theorem all311 : Blocked stage311.toList := by
  simp only [stage311, Array.toList_append]
  exact (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked (appBlocked valid311_0 valid311_1) valid311_2) valid311_3) valid311_4) valid311_5) valid311_6) valid311_7) valid311_8) valid311_9) valid311_10) valid311_11) valid311_12) valid311_13) valid311_14) valid311_15) valid311_16) valid311_17) valid311_18) valid311_19) valid311_20) valid311_21) valid311_22) valid311_23) valid311_24) valid311_25) valid311_26) valid311_27) valid311_28) valid311_29) valid311_30) valid311_31) valid311_32) valid311_33) valid311_34) valid311_35) valid311_36) valid311_37) valid311_38) valid311_39) valid311_40) valid311_41) valid311_42) valid311_43) valid311_44) valid311_45) valid311_46) valid311_47) valid311_48) valid311_49) valid311_50) valid311_51) valid311_52) valid311_53) valid311_54) valid311_55) valid311_56) valid311_57) valid311_58) valid311_59) valid311_60) valid311_61) valid311_62) valid311_63) valid311_64) valid311_65) valid311_66) valid311_67) valid311_68) valid311_69) valid311_70) valid311_71) valid311_72) valid311_73) valid311_74) valid311_75) valid311_76) valid311_77) valid311_78) valid311_79) valid311_80) valid311_81) valid311_82) valid311_83) valid311_84) valid311_85) valid311_86) valid311_87) valid311_88) valid311_89) valid311_90)
theorem all410 : Blocked stage410.toList := by
  exact (appBlocked (appBlocked (appBlocked valid410_0 valid410_1) (appBlocked valid410_2 valid410_3)) (appBlocked (appBlocked valid410_4 valid410_5) (appBlocked valid410_6 (appBlocked valid410_7 valid410_8))))
theorem all401 : Blocked stage401.toList := by
  exact (appBlocked (appBlocked (appBlocked valid401_0 valid401_1) (appBlocked valid401_2 valid401_3)) (appBlocked (appBlocked valid401_4 valid401_5) (appBlocked valid401_6 (appBlocked valid401_7 valid401_8))))
theorem all411 : Blocked stage411.toList := by
  exact (appBlocked (appBlocked (appBlocked valid411_0 valid411_1) (appBlocked valid411_2 valid411_3)) (appBlocked (appBlocked valid411_4 valid411_5) (appBlocked valid411_6 (appBlocked valid411_7 valid411_8))))
theorem all510 : Blocked stage510.toList := by
  exact (appBlocked (appBlocked valid510_0 (appBlocked valid510_1 valid510_2)) (appBlocked valid510_3 (appBlocked valid510_4 valid510_5)))
theorem all501 : Blocked stage501.toList := by
  exact (appBlocked (appBlocked valid501_0 (appBlocked valid501_1 valid501_2)) (appBlocked valid501_3 (appBlocked valid501_4 valid501_5)))
end Packing43.Mixed
