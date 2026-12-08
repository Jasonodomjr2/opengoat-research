import Std.Tactic.BVDecide

/- Six one-hot row labels. The 21 bits index masks of weight four or five
   in increasing numerical order. On a chosen triple, a four-gate library
   consists of its three pairs and its full union. -/
namespace OpenGoatSprint.Dense

def needsFullLibraries (u : BitVec 21) : Bool :=
 ((((((((u &&& 39) != 0) && ((u &&& 43) != 0)) && (((u &&& 45) != 0) && (((u &&& 46) != 0) && ((u &&& 51) != 0)))) && ((((u &&& 53) != 0) && ((u &&& 54) != 0)) && (((u &&& 57) != 0) && (((u &&& 58) != 0) && ((u &&& 60) != 0))))) && (((((u &&& 1217) != 0) && ((u &&& 1345) != 0)) && (((u &&& 1409) != 0) && (((u &&& 1472) != 0) && ((u &&& 1601) != 0)))) && ((((u &&& 1665) != 0) && ((u &&& 1728) != 0)) && (((u &&& 1793) != 0) && (((u &&& 1856) != 0) && ((u &&& 1920) != 0)))))) && ((((((u &&& 17507) != 0) && ((u &&& 18498) != 0)) && (((u &&& 20546) != 0) && (((u &&& 22530) != 0) && ((u &&& 22592) != 0)))) && ((((u &&& 24642) != 0) && ((u &&& 26626) != 0)) && (((u &&& 26688) != 0) && (((u &&& 28674) != 0) && ((u &&& 28736) != 0))))) && (((((u &&& 30720) != 0) && ((u &&& 132261) != 0)) && (((u &&& 133252) != 0) && (((u &&& 149542) != 0) && ((u &&& 150720) != 0)))) && ((((u &&& 163972) != 0) && ((u &&& 165892) != 0)) && (((u &&& 166016) != 0) && (((u &&& 196740) != 0) && ((u &&& 198660) != 0))))))) && (((((((u &&& 198784) != 0) && ((u &&& 229380) != 0)) && (((u &&& 229504) != 0) && (((u &&& 231424) != 0) && ((u &&& 525609) != 0)))) && ((((u &&& 528648) != 0) && ((u &&& 544810) != 0)) && (((u &&& 546112) != 0) && (((u &&& 557320) != 0) && ((u &&& 561160) != 0))))) && (((((u &&& 561408) != 0) && ((u &&& 688172) != 0)) && (((u &&& 689536) != 0) && (((u &&& 710656) != 0) && ((u &&& 786696) != 0)))) && ((((u &&& 790536) != 0) && ((u &&& 790784) != 0)) && (((u &&& 819208) != 0) && (((u &&& 819456) != 0) && ((u &&& 823296) != 0)))))) && ((((((u &&& 1050161) != 0) && ((u &&& 1057296) != 0)) && (((u &&& 1073202) != 0) && (((u &&& 1074752) != 0) && ((u &&& 1114640) != 0)))) && ((((u &&& 1122320) != 0) && ((u &&& 1122816) != 0)) && (((u &&& 1245236) != 0) && (((u &&& 1246848) != 0) && ((u &&& 1271808) != 0))))) && (((((u &&& 1311248) != 0) && ((u &&& 1318928) != 0)) && (((u &&& 1319424) != 0) && (((u &&& 1376272) != 0) && ((u &&& 1376768) != 0)))) && ((((u &&& 1384448) != 0) && ((u &&& 1835064) != 0)) && (((u &&& 1836800) != 0) && (((u &&& 1863680) != 0) && ((u &&& 2064384) != 0))))))))

def exceptional (u : BitVec 21) : Bool :=
 ((((((((u == 1575111) || (u == 1721351)) || ((u == 1184075) || ((u == 1721355) || (u == 664147)))) || (((u == 1721363) || ((u == 1721379) || (u == 1098125))) || ((u == 1721357) || ((u == 606869) || (u == 1721365))))) || ((((u == 1721381) || (u == 410393)) || ((u == 1721369) || ((u == 1721385) || (u == 1721393)))) || (((u == 1720545) || ((u == 1720673) || (u == 1720929))) || ((u == 1721441) || ((u == 1720737) || (u == 1720993)))))) || (((((u == 1721505) || (u == 1721121)) || ((u == 1721633) || ((u == 1721889) || (u == 1723425)))) || (((u == 1725473) || ((u == 1729569) || (u == 1754145))) || ((u == 1786913) || ((u == 1983521) || (u == 1088526))))) || ((((u == 1721358) || ((u == 601110) || (u == 1721366))) || ((u == 1721382) || ((u == 406554) || (u == 1721370)))) || (((u == 1721386) || ((u == 1721394) || (u == 1707106))) || ((u == 1709154) || ((u == 1713250) || (u == 1721442))))))) || ((((((u == 1721506) || (u == 1721634)) || ((u == 1721890) || ((u == 1711138) || (u == 1715234)))) || (((u == 1723426) || ((u == 1717282) || (u == 1725474))) || ((u == 1729570) || ((u == 1754146) || (u == 1786914))))) || ((((u == 1983522) || (u == 377884)) || ((u == 1721372) || ((u == 1721388) || (u == 1721396)))) || (((u == 1721444) || ((u == 1592484) || (u == 1623204))) || ((u == 1655972) || ((u == 1721508) || (u == 1721636)))))) || (((((u == 1721892) || (u == 1625124)) || ((u == 1657892) || ((u == 1723428) || (u == 1725476)))) || (((u == 1729572) || ((u == 1688612) || (u == 1754148))) || ((u == 1786916) || ((u == 1983524) || (u == 1721400))))) || ((((u == 1721448) || ((u == 1721512) || (u == 1201448))) || ((u == 1230120) || ((u == 1459496) || (u == 1721640)))) || (((u == 1721896) || ((u == 1723432) || (u == 1233960))) || ((u == 1463336) || ((u == 1725480) || (u == 1729576)))))))) || (((((((u == 1492008) || (u == 1754152)) || ((u == 1786920) || ((u == 1983528) || (u == 1721456)))) || (((u == 1721520) || ((u == 1721648) || (u == 681520))) || ((u == 738864) || ((u == 935472) || (u == 1721904))))) || ((((u == 1723440) || (u == 1725488)) || ((u == 746544) || ((u == 943152) || (u == 1729584)))) || (((u == 1754160) || ((u == 1000496) || (u == 1786928))) || ((u == 1983536) || ((u == 1087968) || (u == 1720800)))))) || (((((u == 600800) || (u == 1721056)) || ((u == 1721568) || ((u == 406368) || (u == 1721184)))) || (((u == 1721696) || ((u == 1721952) || (u == 1711200))) || ((u == 1715296) || ((u == 1723488) || (u == 1717344))))) || ((((u == 1725536) || ((u == 1729632) || (u == 1754208))) || ((u == 1786976) || ((u == 1983584) || (u == 377760)))) || (((u == 1721248) || ((u == 1721760) || (u == 1722016))) || ((u == 1625248) || ((u == 1658016) || (u == 1723552))))))) || ((((((u == 1725600) || (u == 1729696)) || ((u == 1688736) || ((u == 1754272) || (u == 1787040)))) || (((u == 1983648) || ((u == 1722144) || (u == 1723680))) || ((u == 1234208) || ((u == 1463584) || (u == 1725728))))) || ((((u == 1729824) || (u == 1492256)) || ((u == 1754400) || ((u == 1787168) || (u == 1983776)))) || (((u == 1723936) || ((u == 1725984) || (u == 747040))) || ((u == 943648) || ((u == 1730080) || (u == 1754656)))))) || (((((u == 1000992) || (u == 1787424)) || ((u == 1984032) || ((u == 375840) || (u == 1719328)))) || (((u == 1727520) || ((u == 1731616) || (u == 1690656))) || ((u == 1756192) || ((u == 1788960) || (u == 1985568))))) || ((((u == 1733664) || ((u == 1496096) || (u == 1758240))) || ((u == 1791008) || ((u == 1987616) || (u == 1762336)))) || (((u == 1008672) || ((u == 1795104) || (u == 1991712))) || ((u == 1819680) || ((u == 2016288) || (u == 2049056)))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem denseClassification (u : BitVec 21) (eight : u.cpop = 8)
    (allRequired : needsFullLibraries u = true) : exceptional u = true := by
  unfold needsFullLibraries at allRequired
  unfold exceptional
  bv_decide

abbrev Op := Bool × Nat × Nat
def evalCore (ops : List Op) : List Nat :=
  ops.foldl (fun wires op =>
    let l := wires.getD op.2.1 0
    let r := wires.getD op.2.2 0
    wires ++ [if op.1 then l &&& r else l ||| r]) [1,2,4,8,16,32]

def admissible (ops : List Op) : Bool :=
  (ops.zipIdx.all fun (op,i) => op.2.1 < 6+i && op.2.2 < 6+i) && ops.length ≤ 15

def denseMasks : List Nat := [15,23,27,29,30,31,39,43,45,46,47,51,53,54,55,57,58,59,60,61,62]
def supplied (u : BitVec 21) (ops : List Op) : Bool :=
  admissible ops && (denseMasks.zipIdx.all fun (m,i) =>
    !u.getLsbD i || (evalCore ops).contains m)

private theorem ok1575111 : supplied 1575111 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,2,6),(false,4,14),(false,3,6),(false,4,16),(false,5,14),(false,5,16)] = true := by decide
private theorem ok1721351 : supplied 1721351 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,17),(true,14,17)] = true := by decide
private theorem ok1184075 : supplied 1184075 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,0,11),(false,1,6),(false,4,14),(false,3,6),(false,4,16),(false,5,14),(false,5,16)] = true := by decide
private theorem ok1721355 : supplied 1721355 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,17),(true,13,17)] = true := by decide
private theorem ok664147 : supplied 664147 [(false,3,0),(false,2,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,10),(false,1,10),(false,0,7),(false,4,14),(false,3,7),(false,4,16),(false,5,14),(false,5,16)] = true := by decide
private theorem ok1721363 : supplied 1721363 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,17),(true,12,17)] = true := by decide
private theorem ok1721379 : supplied 1721379 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,17)] = true := by decide
private theorem ok1098125 : supplied 1098125 [(false,3,0),(false,2,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,0,11),(false,1,6),(false,4,14),(false,2,6),(false,4,16),(false,5,14),(false,5,16)] = true := by decide
private theorem ok1721357 : supplied 1721357 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,17),(true,13,17)] = true := by decide
private theorem ok606869 : supplied 606869 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,10),(false,1,10),(false,0,7),(false,4,14),(false,2,7),(false,4,16),(false,5,14),(false,5,16)] = true := by decide
private theorem ok1721365 : supplied 1721365 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,17),(true,12,17)] = true := by decide
private theorem ok1721381 : supplied 1721381 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,17)] = true := by decide
private theorem ok410393 : supplied 410393 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,10),(false,2,10),(false,0,7),(false,4,14),(false,1,7),(false,4,16),(false,5,14),(false,5,16)] = true := by decide
private theorem ok1721369 : supplied 1721369 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,17),(true,12,17)] = true := by decide
private theorem ok1721385 : supplied 1721385 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,17)] = true := by decide
private theorem ok1721393 : supplied 1721393 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,17)] = true := by decide
private theorem ok1720545 : supplied 1720545 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,16),(true,14,16)] = true := by decide
private theorem ok1720673 : supplied 1720673 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,16),(true,13,16)] = true := by decide
private theorem ok1720929 : supplied 1720929 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,16),(true,12,16)] = true := by decide
private theorem ok1721441 : supplied 1721441 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,16)] = true := by decide
private theorem ok1720737 : supplied 1720737 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,16),(true,13,16)] = true := by decide
private theorem ok1720993 : supplied 1720993 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,16),(true,12,16)] = true := by decide
private theorem ok1721505 : supplied 1721505 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,16)] = true := by decide
private theorem ok1721121 : supplied 1721121 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,16),(true,12,16)] = true := by decide
private theorem ok1721633 : supplied 1721633 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,16)] = true := by decide
private theorem ok1721889 : supplied 1721889 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,16)] = true := by decide
private theorem ok1723425 : supplied 1723425 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9)] = true := by decide
private theorem ok1725473 : supplied 1725473 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9)] = true := by decide
private theorem ok1729569 : supplied 1729569 [(false,3,0),(false,2,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,2,10),(false,1,10),(false,0,11),(false,5,9),(false,4,9)] = true := by decide
private theorem ok1754145 : supplied 1754145 [(false,3,0),(false,2,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,2,10),(false,1,10),(false,0,11),(false,5,9),(false,4,9)] = true := by decide
private theorem ok1786913 : supplied 1786913 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9)] = true := by decide
private theorem ok1983521 : supplied 1983521 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9)] = true := by decide
private theorem ok1088526 : supplied 1088526 [(false,4,0),(false,2,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,0,11),(false,1,6),(false,3,14),(false,2,6),(false,3,16),(false,5,14),(false,5,16)] = true := by decide
private theorem ok1721358 : supplied 1721358 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,14,17),(true,13,17)] = true := by decide
private theorem ok601110 : supplied 601110 [(false,2,0),(false,4,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,4,10),(false,1,10),(false,0,7),(false,3,14),(false,2,7),(false,3,16),(false,5,14),(false,5,16)] = true := by decide
private theorem ok1721366 : supplied 1721366 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,14,17),(true,12,17)] = true := by decide
private theorem ok1721382 : supplied 1721382 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,14,17)] = true := by decide
private theorem ok406554 : supplied 406554 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,4,10),(false,2,10),(false,0,7),(false,3,14),(false,1,7),(false,3,16),(false,5,14),(false,5,16)] = true := by decide
private theorem ok1721370 : supplied 1721370 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,13,17),(true,12,17)] = true := by decide
private theorem ok1721386 : supplied 1721386 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,13,17)] = true := by decide
private theorem ok1721394 : supplied 1721394 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,12,17)] = true := by decide
private theorem ok1707106 : supplied 1707106 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,17),(true,15,16)] = true := by decide
private theorem ok1709154 : supplied 1709154 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,15,16),(true,13,15)] = true := by decide
private theorem ok1713250 : supplied 1713250 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,15,16),(true,12,15)] = true := by decide
private theorem ok1721442 : supplied 1721442 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,15,16)] = true := by decide
private theorem ok1721506 : supplied 1721506 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9)] = true := by decide
private theorem ok1721634 : supplied 1721634 [(false,2,0),(false,4,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,4,10),(false,0,11),(false,5,9),(false,1,10),(false,3,9)] = true := by decide
private theorem ok1721890 : supplied 1721890 [(false,4,0),(false,2,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,2,10),(false,1,10),(false,5,9),(false,0,11),(false,3,9)] = true := by decide
private theorem ok1711138 : supplied 1711138 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,17),(true,13,15)] = true := by decide
private theorem ok1715234 : supplied 1715234 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,17),(true,12,15)] = true := by decide
private theorem ok1723426 : supplied 1723426 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,17)] = true := by decide
private theorem ok1717282 : supplied 1717282 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,13,15),(true,12,15)] = true := by decide
private theorem ok1725474 : supplied 1725474 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,13,15)] = true := by decide
private theorem ok1729570 : supplied 1729570 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,12,15)] = true := by decide
private theorem ok1754146 : supplied 1754146 [(false,4,0),(false,2,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,2,10),(false,1,10),(false,5,9),(false,0,11),(false,3,9)] = true := by decide
private theorem ok1786914 : supplied 1786914 [(false,2,0),(false,4,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,4,10),(false,0,11),(false,5,9),(false,1,10),(false,3,9)] = true := by decide
private theorem ok1983522 : supplied 1983522 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9)] = true := by decide
private theorem ok377884 : supplied 377884 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,4,9),(false,3,9),(false,0,8),(false,2,14),(false,1,8),(false,2,16),(false,5,14),(false,5,16)] = true := by decide
private theorem ok1721372 : supplied 1721372 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,13,17),(true,12,17)] = true := by decide
private theorem ok1721388 : supplied 1721388 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,13,17)] = true := by decide
private theorem ok1721396 : supplied 1721396 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,12,17)] = true := by decide
private theorem ok1721444 : supplied 1721444 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10)] = true := by decide
private theorem ok1592484 : supplied 1592484 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,17),(true,14,16)] = true := by decide
private theorem ok1623204 : supplied 1623204 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,14,17),(true,13,14)] = true := by decide
private theorem ok1655972 : supplied 1655972 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,14,17),(true,12,14)] = true := by decide
private theorem ok1721508 : supplied 1721508 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,14,17)] = true := by decide
private theorem ok1721636 : supplied 1721636 [(false,3,0),(false,4,1),(false,2,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,4,10),(false,5,9),(false,0,11),(false,1,10),(false,2,9)] = true := by decide
private theorem ok1721892 : supplied 1721892 [(false,4,0),(false,3,1),(false,2,5),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,3,10),(false,5,9),(false,1,10),(false,0,11),(false,2,9)] = true := by decide
private theorem ok1625124 : supplied 1625124 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,17),(true,13,14)] = true := by decide
private theorem ok1657892 : supplied 1657892 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,17),(true,12,14)] = true := by decide
private theorem ok1723428 : supplied 1723428 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,17)] = true := by decide
private theorem ok1725476 : supplied 1725476 [(false,4,0),(false,3,1),(false,2,5),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,3,10),(false,5,9),(false,1,10),(false,0,11),(false,2,9)] = true := by decide
private theorem ok1729572 : supplied 1729572 [(false,3,0),(false,4,1),(false,2,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,4,10),(false,5,9),(false,0,11),(false,1,10),(false,2,9)] = true := by decide
private theorem ok1688612 : supplied 1688612 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,13,14),(true,12,14)] = true := by decide
private theorem ok1754148 : supplied 1754148 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,13,14)] = true := by decide
private theorem ok1786916 : supplied 1786916 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,12,14)] = true := by decide
private theorem ok1983524 : supplied 1983524 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10)] = true := by decide
private theorem ok1721400 : supplied 1721400 [(false,2,0),(false,5,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,5,10),(false,0,11),(false,4,9),(false,3,9),(false,1,10),(true,12,17)] = true := by decide
private theorem ok1721448 : supplied 1721448 [(false,2,0),(false,5,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,5,10),(false,0,11),(false,4,9),(false,3,9),(false,1,10)] = true := by decide
private theorem ok1721512 : supplied 1721512 [(false,3,0),(false,5,1),(false,2,4),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,5,10),(false,4,9),(false,0,11),(false,2,9),(false,1,10)] = true := by decide
private theorem ok1201448 : supplied 1201448 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,13,17),(true,13,16)] = true := by decide
private theorem ok1230120 : supplied 1230120 [(false,2,0),(false,4,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,4,10),(false,0,11),(false,5,9),(false,1,10),(false,3,9),(true,13,17),(true,13,14)] = true := by decide
private theorem ok1459496 : supplied 1459496 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,17),(true,13,16)] = true := by decide
private theorem ok1721640 : supplied 1721640 [(false,2,0),(false,4,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,4,10),(false,0,11),(false,5,9),(false,1,10),(false,3,9),(true,13,17)] = true := by decide
private theorem ok1721896 : supplied 1721896 [(false,4,0),(false,5,1),(false,2,3),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,5,10),(false,3,9),(false,2,9),(false,0,11),(false,1,10)] = true := by decide
private theorem ok1723432 : supplied 1723432 [(false,4,0),(false,5,1),(false,2,3),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,5,10),(false,3,9),(false,2,9),(false,0,11),(false,1,10)] = true := by decide
private theorem ok1233960 : supplied 1233960 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,13,17),(true,13,14)] = true := by decide
private theorem ok1463336 : supplied 1463336 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,17),(true,13,15)] = true := by decide
private theorem ok1725480 : supplied 1725480 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,13,17)] = true := by decide
private theorem ok1729576 : supplied 1729576 [(false,3,0),(false,5,1),(false,2,4),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,5,10),(false,4,9),(false,0,11),(false,2,9),(false,1,10)] = true := by decide
private theorem ok1492008 : supplied 1492008 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,17),(true,13,14)] = true := by decide
private theorem ok1754152 : supplied 1754152 [(false,2,0),(false,5,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,5,10),(false,0,11),(false,4,9),(false,3,9),(false,1,10),(true,13,14)] = true := by decide
private theorem ok1786920 : supplied 1786920 [(false,2,0),(false,5,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,5,10),(false,0,11),(false,4,9),(false,3,9),(false,1,10)] = true := by decide
private theorem ok1983528 : supplied 1983528 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,17)] = true := by decide
private theorem ok1721456 : supplied 1721456 [(false,5,0),(false,2,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,2,10),(false,1,10),(false,4,9),(false,3,9),(false,0,11)] = true := by decide
private theorem ok1721520 : supplied 1721520 [(false,5,0),(false,3,1),(false,2,4),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,3,10),(false,4,9),(false,1,10),(false,2,9),(false,0,11)] = true := by decide
private theorem ok1721648 : supplied 1721648 [(false,5,0),(false,4,1),(false,2,3),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,4,10),(false,3,9),(false,2,9),(false,1,10),(false,0,11)] = true := by decide
private theorem ok681520 : supplied 681520 [(false,3,0),(false,2,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,2,10),(false,1,10),(false,0,11),(false,5,9),(false,4,9),(true,12,17),(true,12,16)] = true := by decide
private theorem ok738864 : supplied 738864 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,12,17),(true,12,16)] = true := by decide
private theorem ok935472 : supplied 935472 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,17),(true,12,16)] = true := by decide
private theorem ok1721904 : supplied 1721904 [(false,4,0),(false,2,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,2,10),(false,1,10),(false,5,9),(false,0,11),(false,3,9),(true,12,17)] = true := by decide
private theorem ok1723440 : supplied 1723440 [(false,5,0),(false,4,1),(false,2,3),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,4,10),(false,3,9),(false,2,9),(false,1,10),(false,0,11)] = true := by decide
private theorem ok1725488 : supplied 1725488 [(false,5,0),(false,3,1),(false,2,4),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,3,10),(false,4,9),(false,1,10),(false,2,9),(false,0,11)] = true := by decide
private theorem ok746544 : supplied 746544 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,12,17),(true,12,15)] = true := by decide
private theorem ok943152 : supplied 943152 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,17),(true,12,15)] = true := by decide
private theorem ok1729584 : supplied 1729584 [(false,3,0),(false,2,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,2,10),(false,1,10),(false,0,11),(false,5,9),(false,4,9),(true,12,17)] = true := by decide
private theorem ok1754160 : supplied 1754160 [(false,5,0),(false,2,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,2,10),(false,1,10),(false,4,9),(false,3,9),(false,0,11)] = true := by decide
private theorem ok1000496 : supplied 1000496 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,17),(true,12,14)] = true := by decide
private theorem ok1786928 : supplied 1786928 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,12,17)] = true := by decide
private theorem ok1983536 : supplied 1983536 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,17)] = true := by decide
private theorem ok1087968 : supplied 1087968 [(false,5,0),(false,2,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,0,11),(false,1,6),(false,3,14),(false,2,6),(false,3,16),(false,4,14),(false,4,16)] = true := by decide
private theorem ok1720800 : supplied 1720800 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,15,16),(true,13,16)] = true := by decide
private theorem ok600800 : supplied 600800 [(false,2,0),(false,5,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,5,10),(false,1,10),(false,0,7),(false,3,14),(false,2,7),(false,3,16),(false,4,14),(false,4,16)] = true := by decide
private theorem ok1721056 : supplied 1721056 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,15,16),(true,12,16)] = true := by decide
private theorem ok1721568 : supplied 1721568 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,15,16)] = true := by decide
private theorem ok406368 : supplied 406368 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,5,10),(false,2,10),(false,0,7),(false,3,14),(false,1,7),(false,3,16),(false,4,14),(false,4,16)] = true := by decide
private theorem ok1721184 : supplied 1721184 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,13,16),(true,12,16)] = true := by decide
private theorem ok1721696 : supplied 1721696 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,13,16)] = true := by decide
private theorem ok1721952 : supplied 1721952 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,12,16)] = true := by decide
private theorem ok1711200 : supplied 1711200 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,16),(true,13,15)] = true := by decide
private theorem ok1715296 : supplied 1715296 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,16),(true,12,15)] = true := by decide
private theorem ok1723488 : supplied 1723488 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,16)] = true := by decide
private theorem ok1717344 : supplied 1717344 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,13,15),(true,12,15)] = true := by decide
private theorem ok1725536 : supplied 1725536 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,13,15)] = true := by decide
private theorem ok1729632 : supplied 1729632 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,12,15)] = true := by decide
private theorem ok1754208 : supplied 1754208 [(false,5,0),(false,2,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,2,10),(false,1,10),(false,4,9),(false,3,9),(false,0,11)] = true := by decide
private theorem ok1786976 : supplied 1786976 [(false,2,0),(false,5,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,5,10),(false,0,11),(false,4,9),(false,3,9),(false,1,10)] = true := by decide
private theorem ok1983584 : supplied 1983584 [(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10)] = true := by decide
private theorem ok377760 : supplied 377760 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,5,9),(false,3,9),(false,0,8),(false,2,14),(false,1,8),(false,2,16),(false,4,14),(false,4,16)] = true := by decide
private theorem ok1721248 : supplied 1721248 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,13,16),(true,12,16)] = true := by decide
private theorem ok1721760 : supplied 1721760 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,13,16)] = true := by decide
private theorem ok1722016 : supplied 1722016 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,12,16)] = true := by decide
private theorem ok1625248 : supplied 1625248 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,16),(true,13,14)] = true := by decide
private theorem ok1658016 : supplied 1658016 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,16),(true,12,14)] = true := by decide
private theorem ok1723552 : supplied 1723552 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,16)] = true := by decide
private theorem ok1725600 : supplied 1725600 [(false,5,0),(false,3,1),(false,2,4),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,3,10),(false,4,9),(false,1,10),(false,2,9),(false,0,11)] = true := by decide
private theorem ok1729696 : supplied 1729696 [(false,3,0),(false,5,1),(false,2,4),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,5,10),(false,4,9),(false,0,11),(false,2,9),(false,1,10)] = true := by decide
private theorem ok1688736 : supplied 1688736 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,13,14),(true,12,14)] = true := by decide
private theorem ok1754272 : supplied 1754272 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,13,14)] = true := by decide
private theorem ok1787040 : supplied 1787040 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,12,14)] = true := by decide
private theorem ok1983648 : supplied 1983648 [(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9)] = true := by decide
private theorem ok1722144 : supplied 1722144 [(false,2,0),(false,4,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,4,10),(false,0,11),(false,5,9),(false,1,10),(false,3,9),(true,12,16)] = true := by decide
private theorem ok1723680 : supplied 1723680 [(false,5,0),(false,4,1),(false,2,3),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,4,10),(false,3,9),(false,2,9),(false,1,10),(false,0,11)] = true := by decide
private theorem ok1234208 : supplied 1234208 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,13,16),(true,13,14)] = true := by decide
private theorem ok1463584 : supplied 1463584 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,16),(true,13,15)] = true := by decide
private theorem ok1725728 : supplied 1725728 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,13,16)] = true := by decide
private theorem ok1729824 : supplied 1729824 [(false,3,0),(false,4,1),(false,2,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,4,10),(false,5,9),(false,0,11),(false,1,10),(false,2,9)] = true := by decide
private theorem ok1492256 : supplied 1492256 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,16),(true,13,14)] = true := by decide
private theorem ok1754400 : supplied 1754400 [(false,2,0),(false,4,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,4,10),(false,0,11),(false,5,9),(false,1,10),(false,3,9),(true,13,14)] = true := by decide
private theorem ok1787168 : supplied 1787168 [(false,2,0),(false,4,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,4,10),(false,0,11),(false,5,9),(false,1,10),(false,3,9)] = true := by decide
private theorem ok1983776 : supplied 1983776 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,16)] = true := by decide
private theorem ok1723936 : supplied 1723936 [(false,4,0),(false,5,1),(false,2,3),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,5,10),(false,3,9),(false,2,9),(false,0,11),(false,1,10)] = true := by decide
private theorem ok1725984 : supplied 1725984 [(false,4,0),(false,3,1),(false,2,5),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,3,10),(false,5,9),(false,1,10),(false,0,11),(false,2,9)] = true := by decide
private theorem ok747040 : supplied 747040 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,12,16),(true,12,15)] = true := by decide
private theorem ok943648 : supplied 943648 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,16),(true,12,15)] = true := by decide
private theorem ok1730080 : supplied 1730080 [(false,3,0),(false,2,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,2,10),(false,1,10),(false,0,11),(false,5,9),(false,4,9),(true,12,16)] = true := by decide
private theorem ok1754656 : supplied 1754656 [(false,4,0),(false,2,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,2,10),(false,1,10),(false,5,9),(false,0,11),(false,3,9)] = true := by decide
private theorem ok1000992 : supplied 1000992 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,16),(true,12,14)] = true := by decide
private theorem ok1787424 : supplied 1787424 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,12,16)] = true := by decide
private theorem ok1984032 : supplied 1984032 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,16)] = true := by decide
private theorem ok375840 : supplied 375840 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,5,9),(false,4,9),(false,0,8),(false,2,14),(false,1,8),(false,2,16),(false,3,14),(false,3,16)] = true := by decide
private theorem ok1719328 : supplied 1719328 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,15),(true,12,15)] = true := by decide
private theorem ok1727520 : supplied 1727520 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,15)] = true := by decide
private theorem ok1731616 : supplied 1731616 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,15)] = true := by decide
private theorem ok1690656 : supplied 1690656 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,14),(true,12,14)] = true := by decide
private theorem ok1756192 : supplied 1756192 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,14)] = true := by decide
private theorem ok1788960 : supplied 1788960 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,14)] = true := by decide
private theorem ok1985568 : supplied 1985568 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9)] = true := by decide
private theorem ok1733664 : supplied 1733664 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,12,15)] = true := by decide
private theorem ok1496096 : supplied 1496096 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,15),(true,13,14)] = true := by decide
private theorem ok1758240 : supplied 1758240 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,13,14)] = true := by decide
private theorem ok1791008 : supplied 1791008 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9)] = true := by decide
private theorem ok1987616 : supplied 1987616 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,15)] = true := by decide
private theorem ok1762336 : supplied 1762336 [(false,3,0),(false,2,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,2,10),(false,1,10),(false,0,11),(false,5,9),(false,4,9)] = true := by decide
private theorem ok1008672 : supplied 1008672 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,15),(true,12,14)] = true := by decide
private theorem ok1795104 : supplied 1795104 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,12,15)] = true := by decide
private theorem ok1991712 : supplied 1991712 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,15)] = true := by decide
private theorem ok1819680 : supplied 1819680 [(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,13,14)] = true := by decide
private theorem ok2016288 : supplied 2016288 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,14)] = true := by decide
private theorem ok2049056 : supplied 2049056 [(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,14)] = true := by decide

private theorem choiceOfEq {u v : BitVec 21} {ops : List Op} (h : (u == v) = true)
    (hs : supplied v ops = true) : ∃ p, supplied u p = true := by
  have eq : u = v := by simpa using h
  exact ⟨ops, eq ▸ hs⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
theorem exceptionalSupply (u : BitVec 21) (h : exceptional u = true) : ∃ p, supplied u p = true := by
  unfold exceptional at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1575111
              · exact choiceOfEq h ok1721351
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1184075
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1721355
                · exact choiceOfEq h ok664147
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721363
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1721379
                · exact choiceOfEq h ok1098125
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721357
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok606869
                · exact choiceOfEq h ok1721365
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721381
              · exact choiceOfEq h ok410393
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721369
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1721385
                · exact choiceOfEq h ok1721393
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1720545
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1720673
                · exact choiceOfEq h ok1720929
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721441
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1720737
                · exact choiceOfEq h ok1720993
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721505
              · exact choiceOfEq h ok1721121
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721633
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1721889
                · exact choiceOfEq h ok1723425
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1725473
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1729569
                · exact choiceOfEq h ok1754145
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1786913
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1983521
                · exact choiceOfEq h ok1088526
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721358
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok601110
                · exact choiceOfEq h ok1721366
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721382
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok406554
                · exact choiceOfEq h ok1721370
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721386
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1721394
                · exact choiceOfEq h ok1707106
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1709154
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1713250
                · exact choiceOfEq h ok1721442
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721506
              · exact choiceOfEq h ok1721634
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721890
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1711138
                · exact choiceOfEq h ok1715234
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1723426
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1717282
                · exact choiceOfEq h ok1725474
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1729570
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1754146
                · exact choiceOfEq h ok1786914
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1983522
              · exact choiceOfEq h ok377884
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721372
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1721388
                · exact choiceOfEq h ok1721396
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721444
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1592484
                · exact choiceOfEq h ok1623204
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1655972
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1721508
                · exact choiceOfEq h ok1721636
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721892
              · exact choiceOfEq h ok1625124
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1657892
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1723428
                · exact choiceOfEq h ok1725476
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1729572
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1688612
                · exact choiceOfEq h ok1754148
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1786916
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1983524
                · exact choiceOfEq h ok1721400
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721448
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1721512
                · exact choiceOfEq h ok1201448
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1230120
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1459496
                · exact choiceOfEq h ok1721640
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721896
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1723432
                · exact choiceOfEq h ok1233960
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1463336
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1725480
                · exact choiceOfEq h ok1729576
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1492008
              · exact choiceOfEq h ok1754152
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1786920
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1983528
                · exact choiceOfEq h ok1721456
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721520
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1721648
                · exact choiceOfEq h ok681520
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok738864
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok935472
                · exact choiceOfEq h ok1721904
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1723440
              · exact choiceOfEq h ok1725488
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok746544
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok943152
                · exact choiceOfEq h ok1729584
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1754160
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1000496
                · exact choiceOfEq h ok1786928
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1983536
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1087968
                · exact choiceOfEq h ok1720800
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok600800
              · exact choiceOfEq h ok1721056
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721568
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok406368
                · exact choiceOfEq h ok1721184
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721696
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1721952
                · exact choiceOfEq h ok1711200
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1715296
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1723488
                · exact choiceOfEq h ok1717344
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1725536
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1729632
                · exact choiceOfEq h ok1754208
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1786976
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1983584
                · exact choiceOfEq h ok377760
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1721248
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1721760
                · exact choiceOfEq h ok1722016
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1625248
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1658016
                · exact choiceOfEq h ok1723552
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1725600
              · exact choiceOfEq h ok1729696
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1688736
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1754272
                · exact choiceOfEq h ok1787040
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1983648
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1722144
                · exact choiceOfEq h ok1723680
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1234208
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1463584
                · exact choiceOfEq h ok1725728
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1729824
              · exact choiceOfEq h ok1492256
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1754400
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1787168
                · exact choiceOfEq h ok1983776
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1723936
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1725984
                · exact choiceOfEq h ok747040
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok943648
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1730080
                · exact choiceOfEq h ok1754656
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1000992
              · exact choiceOfEq h ok1787424
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1984032
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok375840
                · exact choiceOfEq h ok1719328
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1727520
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1731616
                · exact choiceOfEq h ok1690656
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1756192
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1788960
                · exact choiceOfEq h ok1985568
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1733664
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1496096
                · exact choiceOfEq h ok1758240
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1791008
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1987616
                · exact choiceOfEq h ok1762336
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1008672
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok1795104
                · exact choiceOfEq h ok1991712
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · exact choiceOfEq h ok1819680
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact choiceOfEq h ok2016288
                · exact choiceOfEq h ok2049056

theorem hardFamilySupply (u : BitVec 21) (eight : u.cpop = 8) (h : needsFullLibraries u = true) :
    ∃ p, supplied u p = true := exceptionalSupply u (denseClassification u eight h)

end OpenGoatSprint.Dense
