import SixCover
import SymmetryProof
import SymChecks

/- Jasonodomjr2 with ChatGPT.
   Every deranged extension of every representative reaches the next
   table. Reduce the 26-row problem to 56 and 793 concrete seeds. -/
namespace Packing43.Seeds
open Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem cover61 : coverage false false stage61 stage62 := by
  unfold coverage
  simp only [Array.mem_def]
  exact
    List.forall_mem_cons.mpr ⟨⟨cert61_0,checked61_0⟩,
    List.forall_mem_nil _⟩

theorem cover62 : coverage false false stage62 stage63 := by
  unfold coverage
  simp only [Array.mem_def]
  exact
    List.forall_mem_cons.mpr ⟨⟨cert62_0,checked62_0⟩,
    List.forall_mem_cons.mpr ⟨⟨cert62_1,checked62_1⟩,
    List.forall_mem_cons.mpr ⟨⟨cert62_2,checked62_2⟩,
    List.forall_mem_cons.mpr ⟨⟨cert62_3,checked62_3⟩,
    List.forall_mem_nil _⟩⟩⟩⟩

theorem cover63 : coverage false false stage63 stage64 := by
  unfold coverage
  simp only [Array.mem_def]
  exact
    List.forall_mem_cons.mpr ⟨⟨cert63_0,checked63_0⟩,
    List.forall_mem_cons.mpr ⟨⟨cert63_1,checked63_1⟩,
    List.forall_mem_cons.mpr ⟨⟨cert63_2,checked63_2⟩,
    List.forall_mem_cons.mpr ⟨⟨cert63_3,checked63_3⟩,
    List.forall_mem_cons.mpr ⟨⟨cert63_4,checked63_4⟩,
    List.forall_mem_cons.mpr ⟨⟨cert63_5,checked63_5⟩,
    List.forall_mem_cons.mpr ⟨⟨cert63_6,checked63_6⟩,
    List.forall_mem_cons.mpr ⟨⟨cert63_7,checked63_7⟩,
    List.forall_mem_cons.mpr ⟨⟨cert63_8,checked63_8⟩,
    List.forall_mem_cons.mpr ⟨⟨cert63_9,checked63_9⟩,
    List.forall_mem_cons.mpr ⟨⟨cert63_10,checked63_10⟩,
    List.forall_mem_cons.mpr ⟨⟨cert63_11,checked63_11⟩,
    List.forall_mem_cons.mpr ⟨⟨cert63_12,checked63_12⟩,
    List.forall_mem_cons.mpr ⟨⟨cert63_13,checked63_13⟩,
    List.forall_mem_cons.mpr ⟨⟨cert63_14,checked63_14⟩,
    List.forall_mem_cons.mpr ⟨⟨cert63_15,checked63_15⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem reduce6 {D T : Finset Tail} (seed : SeedCase false D T) :
    ∃ E ∈ stage64, ∃ U, SeedCase false E.toFinset U := by
  have eq : [(id : Tail)] = stage6_1_0 := by
    unfold stage6_1_0
    congr 1
    funext i
    fin_cases i <;> rfl
  have init : [(id : Tail)] ∈ stage61 := by rw [eq,Array.mem_def]; exact List.mem_cons_self
  have h1 := firstLevel init seed
  have h2 := levelStep (by decide) h1 cover61
  have h3 := levelStep (by decide) h2 cover62
  have h4 := levelStep (by decide) h3 cover63
  exact lastLevel h4

theorem cover51 : coverage true false stage51 stage52 := by
  unfold coverage
  simp only [Array.mem_def]
  exact
    List.forall_mem_cons.mpr ⟨⟨cert51_0,checked51_0⟩,
    List.forall_mem_nil _⟩

theorem cover52 : coverage true false stage52 stage53 := by
  unfold coverage
  simp only [Array.mem_def]
  exact
    List.forall_mem_cons.mpr ⟨⟨cert52_0,checked52_0⟩,
    List.forall_mem_cons.mpr ⟨⟨cert52_1,checked52_1⟩,
    List.forall_mem_cons.mpr ⟨⟨cert52_2,checked52_2⟩,
    List.forall_mem_cons.mpr ⟨⟨cert52_3,checked52_3⟩,
    List.forall_mem_cons.mpr ⟨⟨cert52_4,checked52_4⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩

theorem cover53 : coverage true false stage53 stage54 := by
  unfold coverage
  simp only [Array.mem_def]
  exact
    List.forall_mem_cons.mpr ⟨⟨cert53_0,checked53_0⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_1,checked53_1⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_2,checked53_2⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_3,checked53_3⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_4,checked53_4⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_5,checked53_5⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_6,checked53_6⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_7,checked53_7⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_8,checked53_8⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_9,checked53_9⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_10,checked53_10⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_11,checked53_11⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_12,checked53_12⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_13,checked53_13⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_14,checked53_14⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_15,checked53_15⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_16,checked53_16⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_17,checked53_17⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_18,checked53_18⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_19,checked53_19⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_20,checked53_20⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_21,checked53_21⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_22,checked53_22⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_23,checked53_23⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_24,checked53_24⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_25,checked53_25⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_26,checked53_26⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_27,checked53_27⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_28,checked53_28⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_29,checked53_29⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_30,checked53_30⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_31,checked53_31⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_32,checked53_32⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_33,checked53_33⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_34,checked53_34⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_35,checked53_35⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_36,checked53_36⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_37,checked53_37⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_38,checked53_38⟩,
    List.forall_mem_cons.mpr ⟨⟨cert53_39,checked53_39⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem cover54 : coverage true true stage54 stage55 := by
  unfold coverage
  simp only [Array.mem_def]
  exact
    List.forall_mem_cons.mpr ⟨⟨cert54_0,checked54_0⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_1,checked54_1⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_2,checked54_2⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_3,checked54_3⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_4,checked54_4⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_5,checked54_5⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_6,checked54_6⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_7,checked54_7⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_8,checked54_8⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_9,checked54_9⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_10,checked54_10⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_11,checked54_11⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_12,checked54_12⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_13,checked54_13⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_14,checked54_14⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_15,checked54_15⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_16,checked54_16⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_17,checked54_17⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_18,checked54_18⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_19,checked54_19⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_20,checked54_20⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_21,checked54_21⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_22,checked54_22⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_23,checked54_23⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_24,checked54_24⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_25,checked54_25⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_26,checked54_26⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_27,checked54_27⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_28,checked54_28⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_29,checked54_29⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_30,checked54_30⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_31,checked54_31⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_32,checked54_32⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_33,checked54_33⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_34,checked54_34⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_35,checked54_35⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_36,checked54_36⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_37,checked54_37⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_38,checked54_38⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_39,checked54_39⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_40,checked54_40⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_41,checked54_41⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_42,checked54_42⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_43,checked54_43⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_44,checked54_44⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_45,checked54_45⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_46,checked54_46⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_47,checked54_47⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_48,checked54_48⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_49,checked54_49⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_50,checked54_50⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_51,checked54_51⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_52,checked54_52⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_53,checked54_53⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_54,checked54_54⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_55,checked54_55⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_56,checked54_56⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_57,checked54_57⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_58,checked54_58⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_59,checked54_59⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_60,checked54_60⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_61,checked54_61⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_62,checked54_62⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_63,checked54_63⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_64,checked54_64⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_65,checked54_65⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_66,checked54_66⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_67,checked54_67⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_68,checked54_68⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_69,checked54_69⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_70,checked54_70⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_71,checked54_71⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_72,checked54_72⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_73,checked54_73⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_74,checked54_74⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_75,checked54_75⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_76,checked54_76⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_77,checked54_77⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_78,checked54_78⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_79,checked54_79⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_80,checked54_80⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_81,checked54_81⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_82,checked54_82⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_83,checked54_83⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_84,checked54_84⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_85,checked54_85⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_86,checked54_86⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_87,checked54_87⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_88,checked54_88⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_89,checked54_89⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_90,checked54_90⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_91,checked54_91⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_92,checked54_92⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_93,checked54_93⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_94,checked54_94⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_95,checked54_95⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_96,checked54_96⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_97,checked54_97⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_98,checked54_98⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_99,checked54_99⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_100,checked54_100⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_101,checked54_101⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_102,checked54_102⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_103,checked54_103⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_104,checked54_104⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_105,checked54_105⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_106,checked54_106⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_107,checked54_107⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_108,checked54_108⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_109,checked54_109⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_110,checked54_110⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_111,checked54_111⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_112,checked54_112⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_113,checked54_113⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_114,checked54_114⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_115,checked54_115⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_116,checked54_116⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_117,checked54_117⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_118,checked54_118⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_119,checked54_119⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_120,checked54_120⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_121,checked54_121⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_122,checked54_122⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_123,checked54_123⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_124,checked54_124⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_125,checked54_125⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_126,checked54_126⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_127,checked54_127⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_128,checked54_128⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_129,checked54_129⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_130,checked54_130⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_131,checked54_131⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_132,checked54_132⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_133,checked54_133⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_134,checked54_134⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_135,checked54_135⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_136,checked54_136⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_137,checked54_137⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_138,checked54_138⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_139,checked54_139⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_140,checked54_140⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_141,checked54_141⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_142,checked54_142⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_143,checked54_143⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_144,checked54_144⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_145,checked54_145⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_146,checked54_146⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_147,checked54_147⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_148,checked54_148⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_149,checked54_149⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_150,checked54_150⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_151,checked54_151⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_152,checked54_152⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_153,checked54_153⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_154,checked54_154⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_155,checked54_155⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_156,checked54_156⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_157,checked54_157⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_158,checked54_158⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_159,checked54_159⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_160,checked54_160⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_161,checked54_161⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_162,checked54_162⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_163,checked54_163⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_164,checked54_164⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_165,checked54_165⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_166,checked54_166⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_167,checked54_167⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_168,checked54_168⟩,
    List.forall_mem_cons.mpr ⟨⟨cert54_169,checked54_169⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem reduce5 {D T : Finset Tail} (seed : SeedCase true D T) :
    ∃ E ∈ stage55, ∃ U, SeedCase true E.toFinset U := by
  have eq : [(id : Tail)] = stage5_1_0 := by
    unfold stage5_1_0
    congr 1
    funext i
    fin_cases i <;> rfl
  have init : [(id : Tail)] ∈ stage51 := by rw [eq,Array.mem_def]; exact List.mem_cons_self
  have h1 := firstLevel init seed
  have h2 := levelStep (by decide) h1 cover51
  have h3 := levelStep (by decide) h2 cover52
  have h4 := levelStep (by decide) h3 cover53
  have h5 := levelStep (by decide) h4 cover54
  exact lastLevel h5

theorem allSeeds
    (noClass5 : ∀ E ∈ stage55, ∀ {T : Finset Tail}, SeedCase true E.toFinset T → False) :
    excluded := by
  intro spare D T seed
  cases spare with
  | false =>
    obtain ⟨E,mem,U,h⟩ := reduce6 seed
    exact noClass6 E mem h
  | true =>
    obtain ⟨E,mem,U,h⟩ := reduce5 seed
    exact noClass5 E mem h

#print axioms reduce6
#print axioms reduce5
#print axioms allSeeds
end Packing43.Seeds
