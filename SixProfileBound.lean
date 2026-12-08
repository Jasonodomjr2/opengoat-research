import Std.Tactic.BVDecide
import PEqualNP.Defs.Represents
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic


/- A family is a 64-bit mask. Bit m means that the union of the six row
   labels encoded by m is requested. Masks 0 and 63 can be handled without
   a row dictionary. Wire 0 starts at mask 1, wire 1 at mask 2, and so on.
   Both row-set union and intersection are legal on a one-hot input. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

namespace OpenGoatSprint.DictionaryCover
abbrev Op := Bool × Nat × Nat
def evalCore (ops : List Op) : List Nat :=
  ops.foldl (fun ws op =>
    let a := ws.getD op.2.1 0
    let b := ws.getD op.2.2 0
    ws ++ [if op.1 then a &&& b else a ||| b]) [1,2,4,8,16,32]

def bitset (xs : List Nat) : BitVec 64 :=
  xs.foldl (fun s i => s ||| ((1 : BitVec 64) <<< i)) 0

structure Dictionary where
  ops : List Op
  avail : BitVec 64
  reach : BitVec 64
  mode : Nat

def valid (d : Dictionary) : Bool :=
  let w := evalCore d.ops
  let extended := w ++ w.flatMap (fun a => w.map (fun b => a ||| b))
  (d.ops.zipIdx.all fun (op,i) => op.2.1 < 6+i && op.2.2 < 6+i) &&
    d.avail == bitset w && d.reach == bitset extended &&
    (if d.mode == 0 then d.ops.length ≤ 8 else if d.mode == 1 then d.ops.length ≤ 7 else d.ops.length ≤ 15)

def accepts (d : Dictionary) (f : BitVec 64) : Bool :=
  if d.mode == 0 then (f &&& ~~~ d.reach) == 0 && (f.cpop ≤ 7 || (f &&& d.avail) != 0)
  else if d.mode == 1 then (f &&& ~~~ d.reach) == 0
  else (f &&& ~~~ d.avail) == 0

private def d0 : Dictionary := ⟨[(false,0,1),(false,0,2),(false,1,2),(false,6,2),(false,3,4),(false,3,5),(false,4,5),(false,10,5)],72340172838076926,18446744073709551614,0⟩
private theorem v0 : valid d0 = true := by decide
private def d1 : Dictionary := ⟨[(false,0,2),(false,1,2),(false,6,1),(false,3,4),(false,3,5),(false,4,5),(false,9,5)],72340172838076918,17868022691004938238,1⟩
private theorem v1 : valid d1 = true := by decide
private def d2 : Dictionary := ⟨[(false,0,1),(false,1,2),(false,6,2),(false,3,4),(false,3,5),(false,4,5),(false,9,5)],72340172838076894,16131858542891098110,1⟩
private theorem v2 : valid d2 = true := by decide
private def d3 : Dictionary := ⟨[(false,0,1),(false,0,2),(false,6,2),(false,3,4),(false,3,5),(false,4,5),(false,9,5)],72340172838076862,13816973012072644606,1⟩
private theorem v3 : valid d3 = true := by decide
private def d4 : Dictionary := ⟨[(false,0,1),(false,0,2),(false,1,2),(false,3,4),(false,3,5),(false,4,5),(false,9,5)],72340172838076798,9187201950435737598,1⟩
private theorem v4 : valid d4 = true := by decide
private def d5 : Dictionary := ⟨[(false,0,1),(false,0,2),(false,1,2),(false,6,2),(false,3,5),(false,4,5),(false,10,4)],72340172821299710,18446744069448138750,1⟩
private theorem v5 : valid d5 = true := by decide
private def d6 : Dictionary := ⟨[(false,0,1),(false,0,2),(false,1,2),(false,6,2),(false,3,4),(false,4,5),(false,10,5)],72339073326449150,18446464797756096510,1⟩
private theorem v6 : valid d6 = true := by decide
private def d7 : Dictionary := ⟨[(false,0,1),(false,0,2),(false,1,2),(false,6,2),(false,3,4),(false,3,5),(false,10,5)],72058697861366270,18375249429625044990,1⟩
private theorem v7 : valid d7 = true := by decide
private def d8 : Dictionary := ⟨[(false,0,1),(false,0,2),(false,1,2),(false,6,2),(false,3,4),(false,3,5),(false,4,5)],282578800148990,144115188075855870,1⟩
private theorem v8 : valid d8 = true := by decide
private def d9 : Dictionary := ⟨[(false,0,1),(false,0,3),(false,1,3),(false,6,3),(false,2,4),(false,2,5),(false,4,5),(false,10,5)],4785147619643166,18446744073709551614,0⟩
private theorem v9 : valid d9 = true := by decide
private def d10 : Dictionary := ⟨[(false,0,3),(false,1,3),(false,6,1),(false,2,4),(false,2,5),(false,4,5),(false,9,5)],4785147619643158,18408462892752437118,1⟩
private theorem v10 : valid d10 = true := by decide
private def d11 : Dictionary := ⟨[(false,0,1),(false,1,3),(false,6,3),(false,2,4),(false,2,5),(false,4,5),(false,9,5)],4785147619642654,15996748492454223870,1⟩
private theorem v11 : valid d11 = true := by decide
private def d12 : Dictionary := ⟨[(false,0,1),(false,0,3),(false,6,3),(false,2,4),(false,2,5),(false,4,5),(false,9,5)],4785147619642142,13546752911198896126,1⟩
private theorem v12 : valid d12 = true := by decide
private def d13 : Dictionary := ⟨[(false,0,1),(false,0,3),(false,1,3),(false,2,4),(false,2,5),(false,4,5),(false,9,5)],4785147619641118,8646761748688240638,1⟩
private theorem v13 : valid d13 = true := by decide
private def d14 : Dictionary := ⟨[(false,0,1),(false,0,3),(false,1,3),(false,6,3),(false,2,5),(false,4,5),(false,10,4)],4785147618594590,18446744069668339710,1⟩
private theorem v14 : valid d14 = true := by decide
private def d15 : Dictionary := ⟨[(false,0,1),(false,0,3),(false,1,3),(false,6,3),(false,2,4),(false,4,5),(false,10,5)],4785078900166430,18446479228846211070,1⟩
private theorem v15 : valid d15 = true := by decide
private def d16 : Dictionary := ⟨[(false,0,1),(false,0,3),(false,1,3),(false,6,3),(false,2,4),(false,2,5),(false,10,5)],4503672642932510,17361939513466683390,1⟩
private theorem v16 : valid d16 = true := by decide
private def d17 : Dictionary := ⟨[(false,0,1),(false,0,3),(false,1,3),(false,6,3),(false,2,4),(false,2,5),(false,4,5)],281547992272670,1089871109823660030,1⟩
private theorem v17 : valid d17 = true := by decide
private def d18 : Dictionary := ⟨[(false,0,2),(false,0,3),(false,2,3),(false,6,3),(false,1,4),(false,1,5),(false,4,5),(false,10,5)],1407396358730550,18446744073709551614,0⟩
private theorem v18 : valid d18 = true := by decide
private def d19 : Dictionary := ⟨[(false,0,3),(false,2,3),(false,6,2),(false,1,4),(false,1,5),(false,4,5),(false,9,5)],1407396358730518,18401707390230593406,1⟩
private theorem v19 : valid d19 = true := by decide
private def d20 : Dictionary := ⟨[(false,0,2),(false,2,3),(false,6,3),(false,1,4),(false,1,5),(false,4,5),(false,9,5)],1407396358730038,17726157138046220286,1⟩
private theorem v20 : valid d20 = true := by decide
private def d21 : Dictionary := ⟨[(false,0,2),(false,0,3),(false,6,3),(false,1,4),(false,1,5),(false,4,5),(false,9,5)],1407396358726454,12682048588402900990,1⟩
private theorem v21 : valid d21 = true := by decide
private def d22 : Dictionary := ⟨[(false,0,2),(false,0,3),(false,2,3),(false,1,4),(false,1,5),(false,4,5),(false,9,5)],1407396358722358,6917353103096250366,1⟩
private theorem v22 : valid d22 = true := by decide
private def d23 : Dictionary := ⟨[(false,0,2),(false,0,3),(false,2,3),(false,6,3),(false,1,5),(false,4,5),(false,10,4)],1407396358468406,18446744070273892350,1⟩
private theorem v23 : valid d23 = true := by decide
private def d24 : Dictionary := ⟨[(false,0,2),(false,0,3),(false,2,3),(false,6,3),(false,1,4),(false,4,5),(false,10,5)],1407379178861366,18446518914344026110,1⟩
private theorem v24 : valid d24 = true := by decide
private def d25 : Dictionary := ⟨[(false,0,2),(false,0,3),(false,2,3),(false,6,3),(false,1,4),(false,1,5),(false,10,5)],1125921382019894,14757733028939694078,1⟩
private theorem v25 : valid d25 = true := by decide
private def d26 : Dictionary := ⟨[(false,0,2),(false,0,3),(false,2,3),(false,6,3),(false,1,4),(false,1,5),(false,4,5)],281496451887926,3690699894630121470,1⟩
private theorem v26 : valid d26 = true := by decide
private def d27 : Dictionary := ⟨[(false,0,1),(false,0,4),(false,1,4),(false,6,4),(false,2,3),(false,2,5),(false,3,5),(false,10,5)],18764713103646,18446744073709551614,0⟩
private theorem v27 : valid d27 = true := by decide
private def d28 : Dictionary := ⟨[(false,0,4),(false,1,4),(false,6,1),(false,2,3),(false,2,5),(false,3,5),(false,9,5)],18764713103638,18446593956012586878,1⟩
private theorem v28 : valid d28 = true := by decide
private def d29 : Dictionary := ⟨[(false,0,1),(false,0,4),(false,1,4),(false,6,4),(false,2,5),(false,3,5),(false,10,3)],18764713099550,18446744069682962430,1⟩
private theorem v29 : valid d29 = true := by decide
private def d30 : Dictionary := ⟨[(false,0,1),(false,1,4),(false,6,4),(false,2,3),(false,2,5),(false,3,5),(false,9,5)],18764712972574,15987215726639316990,1⟩
private theorem v30 : valid d30 = true := by decide
private def d31 : Dictionary := ⟨[(false,0,1),(false,0,4),(false,6,4),(false,2,3),(false,2,5),(false,3,5),(false,9,5)],18764712841502,13527687379569082366,1⟩
private theorem v31 : valid d31 = true := by decide
private def d32 : Dictionary := ⟨[(false,0,1),(false,0,4),(false,1,4),(false,2,3),(false,2,5),(false,3,5),(false,9,5)],18764712579358,8608630685428613118,1⟩
private theorem v32 : valid d32 = true := by decide
private def d33 : Dictionary := ⟨[(false,0,1),(false,0,4),(false,1,4),(false,6,4),(false,2,3),(false,3,5),(false,10,5)],18695993626910,18379189117226319870,1⟩
private theorem v33 : valid d33 = true := by decide
private def d34 : Dictionary := ⟨[(false,0,1),(false,0,4),(false,1,4),(false,6,4),(false,2,3),(false,2,5),(false,10,5)],17665201475870,17365864769977843710,1⟩
private theorem v34 : valid d34 = true := by decide
private def d35 : Dictionary := ⟨[(false,0,1),(false,0,4),(false,1,4),(false,6,4),(false,2,3),(false,2,5),(false,3,5)],1172527059230,1152675214002225150,1⟩
private theorem v35 : valid d35 = true := by decide
private def d36 : Dictionary := ⟨[(false,0,2),(false,0,4),(false,2,4),(false,6,4),(false,1,3),(false,1,5),(false,3,5),(false,10,5)],5519036319030,18446744073709551614,0⟩
private theorem v36 : valid d36 = true := by decide
private def d37 : Dictionary := ⟨[(false,0,4),(false,2,4),(false,6,2),(false,1,3),(false,1,5),(false,3,5),(false,9,5)],5519036318998,18446567464654299006,1⟩
private theorem v37 : valid d37 = true := by decide
private def d38 : Dictionary := ⟨[(false,0,2),(false,0,4),(false,2,4),(false,6,4),(false,1,5),(false,3,5),(false,10,3)],5519036318006,18446744070286948350,1⟩
private theorem v38 : valid d38 = true := by decide
private def d39 : Dictionary := ⟨[(false,0,2),(false,2,4),(false,6,4),(false,1,3),(false,1,5),(false,3,5),(false,9,5)],5519036187958,17723353383394869246,1⟩
private theorem v39 : valid d39 = true := by decide
private def d40 : Dictionary := ⟨[(false,0,2),(false,0,4),(false,6,4),(false,1,3),(false,1,5),(false,3,5),(false,9,5)],5519035270454,12659618551192092670,1⟩
private theorem v40 : valid d40 = true := by decide
private def d41 : Dictionary := ⟨[(false,0,2),(false,0,4),(false,2,4),(false,1,3),(false,1,5),(false,3,5),(false,9,5)],5519034221878,6872493028674633726,1⟩
private theorem v41 : valid d41 = true := by decide
private def d42 : Dictionary := ⟨[(false,0,2),(false,0,4),(false,2,4),(false,6,4),(false,1,3),(false,3,5),(false,10,5)],5501856449846,18389322319467118590,1⟩
private theorem v42 : valid d42 = true := by decide
private def d43 : Dictionary := ⟨[(false,0,2),(false,0,4),(false,2,4),(false,6,4),(false,1,3),(false,1,5),(false,10,5)],4419524691254,14771751802193838078,1⟩
private theorem v43 : valid d43 = true := by decide
private def d44 : Dictionary := ⟨[(false,0,2),(false,0,4),(false,2,4),(false,6,4),(false,1,3),(false,1,5),(false,3,5)],1120989807926,3746774987646697470,1⟩
private theorem v44 : valid d44 = true := by decide
private def d45 : Dictionary := ⟨[(false,0,3),(false,0,4),(false,3,4),(false,6,4),(false,1,2),(false,1,5),(false,2,5),(false,10,5)],365122749270,18446744073709551614,0⟩
private theorem v45 : valid d45 = true := by decide
private def d46 : Dictionary := ⟨[(false,0,3),(false,0,4),(false,3,4),(false,6,4),(false,1,5),(false,2,5),(false,10,2)],365122749206,18446744070475693950,1⟩
private theorem v46 : valid d46 = true := by decide
private def d47 : Dictionary := ⟨[(false,0,4),(false,3,4),(false,6,3),(false,1,2),(false,1,5),(false,2,5),(false,9,5)],365122748758,18446557156732786686,1⟩
private theorem v47 : valid d47 = true := by decide
private def d48 : Dictionary := ⟨[(false,0,3),(false,3,4),(false,6,4),(false,1,2),(false,1,5),(false,2,5),(false,9,5)],365122618198,18398893327657730046,1⟩
private theorem v48 : valid d48 = true := by decide
private def d49 : Dictionary := ⟨[(false,0,3),(false,0,4),(false,6,4),(false,1,2),(false,1,5),(false,2,5),(false,9,5)],365105972054,12321848579076390910,1⟩
private theorem v49 : valid d49 = true := by decide
private def d50 : Dictionary := ⟨[(false,0,3),(false,0,4),(false,3,4),(false,1,2),(false,1,5),(false,2,5),(false,9,5)],365089194838,6196953084443230206,1⟩
private theorem v50 : valid d50 = true := by decide
private def d51 : Dictionary := ⟨[(false,0,3),(false,0,4),(false,3,4),(false,6,4),(false,1,2),(false,2,5),(false,10,5)],347942880086,17578662017034616830,1⟩
private theorem v51 : valid d51 = true := by decide
private def d52 : Dictionary := ⟨[(false,0,3),(false,0,4),(false,3,4),(false,6,4),(false,1,2),(false,1,5),(false,10,5)],296403272534,14974415847009812478,1⟩
private theorem v52 : valid d52 = true := by decide
private def d53 : Dictionary := ⟨[(false,0,3),(false,0,4),(false,3,4),(false,6,4),(false,1,2),(false,1,5),(false,2,5)],90244842326,4557431166910595070,1⟩
private theorem v53 : valid d53 = true := by decide
private def d54 : Dictionary := ⟨[(false,0,1),(false,0,5),(false,1,5),(false,6,5),(false,2,3),(false,2,4),(false,3,4),(false,10,4)],64710840606,18446744073709551614,0⟩
private theorem v54 : valid d54 = true := by decide
private def d55 : Dictionary := ⟨[(false,0,5),(false,1,5),(false,6,1),(false,2,3),(false,2,4),(false,3,4),(false,9,4)],64710840598,18446744071418902398,1⟩
private theorem v55 : valid d55 = true := by decide
private def d56 : Dictionary := ⟨[(false,0,1),(false,0,5),(false,1,5),(false,6,5),(false,2,4),(false,3,4),(false,10,3)],64710836510,18446480190918828030,1⟩
private theorem v56 : valid d56 = true := by decide
private def d57 : Dictionary := ⟨[(false,0,1),(false,0,5),(false,1,5),(false,6,5),(false,2,3),(false,3,4),(false,10,4)],64709792030,18379190079284314110,1⟩
private theorem v57 : valid d57 = true := by decide
private def d58 : Dictionary := ⟨[(false,0,1),(false,0,5),(false,1,5),(false,6,5),(false,2,3),(false,2,4),(false,10,4)],64694063390,17365880162905751550,1⟩
private theorem v58 : valid d58 = true := by decide
private def d59 : Dictionary := ⟨[(false,0,1),(false,0,5),(false,1,5),(false,6,5),(false,2,3),(false,2,4),(false,3,4)],64442405150,1152921500848750590,1⟩
private theorem v59 : valid d59 = true := by decide
private def d60 : Dictionary := ⟨[(false,0,1),(false,1,5),(false,6,5),(false,2,3),(false,2,4),(false,3,4),(false,9,4)],56120906014,15987178206377541630,1⟩
private theorem v60 : valid d60 = true := by decide
private def d61 : Dictionary := ⟨[(false,0,1),(false,0,5),(false,6,5),(false,2,3),(false,2,4),(false,3,4),(false,9,4)],47530971422,13527612339045531646,1⟩
private theorem v61 : valid d61 = true := by decide
private def d62 : Dictionary := ⟨[(false,0,1),(false,0,5),(false,1,5),(false,2,3),(false,2,4),(false,3,4),(false,9,4)],30351102238,8608480604381511678,1⟩
private theorem v62 : valid d62 = true := by decide
private def d63 : Dictionary := ⟨[(false,0,2),(false,0,5),(false,2,5),(false,6,5),(false,1,3),(false,1,4),(false,3,4),(false,10,4)],219127547190,18446744073709551614,0⟩
private theorem v63 : valid d63 = true := by decide
private def d64 : Dictionary := ⟨[(false,0,5),(false,2,5),(false,6,2),(false,1,3),(false,1,4),(false,3,4),(false,9,4)],219127547158,18446744071014670206,1⟩
private theorem v64 : valid d64 = true := by decide
private def d65 : Dictionary := ⟨[(false,0,2),(false,0,5),(false,2,5),(false,6,5),(false,1,4),(false,3,4),(false,10,3)],219127546166,18446519773337434110,1⟩
private theorem v65 : valid d65 = true := by decide
private def d66 : Dictionary := ⟨[(false,0,2),(false,0,5),(false,2,5),(false,6,5),(false,1,3),(false,3,4),(false,10,4)],219127285046,18389323178447470590,1⟩
private theorem v66 : valid d66 = true := by decide
private def d67 : Dictionary := ⟨[(false,0,2),(false,0,5),(false,2,5),(false,6,5),(false,1,3),(false,1,4),(false,10,4)],219110769974,14771806776936366078,1⟩
private theorem v67 : valid d67 = true := by decide
private def d68 : Dictionary := ⟨[(false,0,2),(false,0,5),(false,2,5),(false,6,5),(false,1,3),(false,1,4),(false,3,4)],219060438326,3746994886616809470,1⟩
private theorem v68 : valid d68 = true := by decide
private def d69 : Dictionary := ⟨[(false,0,2),(false,2,5),(false,6,5),(false,1,3),(false,1,4),(false,3,4),(false,9,4)],210537612598,17723342354087149566,1⟩
private theorem v69 : valid d69 = true := by decide
private def d70 : Dictionary := ⟨[(false,0,2),(false,0,5),(false,6,5),(false,1,3),(false,1,4),(false,3,4),(false,9,4)],150408070454,12659530316730335230,1⟩
private theorem v70 : valid d70 = true := by decide
private def d71 : Dictionary := ⟨[(false,0,2),(false,0,5),(false,2,5),(false,1,3),(false,1,4),(false,3,4),(false,9,4)],81688593718,6872316559751118846,1⟩
private theorem v71 : valid d71 = true := by decide
private def d72 : Dictionary := ⟨[(false,0,3),(false,0,5),(false,3,5),(false,6,5),(false,1,2),(false,1,4),(false,2,4),(false,10,4)],3311425356630,18446744073709551614,0⟩
private theorem v72 : valid d72 = true := by decide
private def d73 : Dictionary := ⟨[(false,0,3),(false,0,5),(false,3,5),(false,6,5),(false,1,4),(false,2,4),(false,10,2)],3311425356566,18446532142843248510,1⟩
private theorem v73 : valid d73 = true := by decide
private def d74 : Dictionary := ⟨[(false,0,5),(false,3,5),(false,6,3),(false,1,2),(false,1,4),(false,2,4),(false,9,4)],3311425356118,18446744070857381886,1⟩
private theorem v74 : valid d74 = true := by decide
private def d75 : Dictionary := ⟨[(false,0,3),(false,0,5),(false,3,5),(false,6,5),(false,1,2),(false,2,4),(false,10,4)],3311425094486,17578675245332037630,1⟩
private theorem v75 : valid d75 = true := by decide
private def d76 : Dictionary := ⟨[(false,0,3),(false,0,5),(false,3,5),(false,6,5),(false,1,2),(false,1,4),(false,10,4)],3311424308054,14974468760199495678,1⟩
private theorem v76 : valid d76 = true := by decide
private def d77 : Dictionary := ⟨[(false,0,3),(false,0,5),(false,3,5),(false,6,5),(false,1,2),(false,1,4),(false,2,4)],3311421162326,4557642819669327870,1⟩
private theorem v77 : valid d77 = true := by decide
private def d78 : Dictionary := ⟨[(false,0,3),(false,3,5),(false,6,5),(false,1,2),(false,1,4),(false,2,4),(false,9,4)],3302835422038,18398892606114234366,1⟩
private theorem v78 : valid d78 = true := by decide
private def d79 : Dictionary := ⟨[(false,0,3),(false,0,5),(false,6,5),(false,1,2),(false,1,4),(false,2,4),(false,9,4)],2211913728854,12321756221508943870,1⟩
private theorem v79 : valid d79 = true := by decide
private def d80 : Dictionary := ⟨[(false,0,3),(false,0,5),(false,3,5),(false,1,2),(false,1,4),(false,2,4),(false,9,4)],1112402101078,6196768369308336126,1⟩
private theorem v80 : valid d80 = true := by decide
private def d81 : Dictionary := ⟨[(false,0,4),(false,0,5),(false,4,5),(false,6,5),(false,1,2),(false,1,3),(false,2,3),(false,10,3)],844437815252310,18446744073709551614,0⟩
private theorem v81 : valid d81 = true := by decide
private def d82 : Dictionary := ⟨[(false,0,4),(false,0,5),(false,4,5),(false,6,5),(false,1,3),(false,2,3),(false,10,2)],844437815252246,18392700053534801790,1⟩
private theorem v82 : valid d82 = true := by decide
private def d83 : Dictionary := ⟨[(false,0,4),(false,0,5),(false,4,5),(false,6,5),(false,1,2),(false,2,3),(false,10,3)],844437815251286,17582039750913554430,1⟩
private theorem v83 : valid d83 = true := by decide
private def d84 : Dictionary := ⟨[(false,0,4),(false,0,5),(false,4,5),(false,6,5),(false,1,2),(false,1,3),(false,10,3)],844437815248214,14987926782525562878,1⟩
private theorem v84 : valid d84 = true := by decide
private def d85 : Dictionary := ⟨[(false,0,4),(false,0,5),(false,4,5),(false,6,5),(false,1,2),(false,1,3),(false,2,3)],844437815235926,4611474908973596670,1⟩
private theorem v85 : valid d85 = true := by decide
private def d86 : Dictionary := ⟨[(false,0,5),(false,4,5),(false,6,4),(false,1,2),(false,1,3),(false,2,3),(false,9,3)],844437815121238,18446744070846414846,1⟩
private theorem v86 : valid d86 = true := by decide
private def d87 : Dictionary := ⟨[(false,0,4),(false,4,5),(false,6,5),(false,1,2),(false,1,3),(false,2,3),(false,9,3)],844429225317718,18446556435178323966,1⟩
private theorem v87 : valid d87 = true := by decide
private def d88 : Dictionary := ⟨[(false,0,4),(false,0,5),(false,6,5),(false,1,2),(false,1,3),(false,2,3),(false,9,3)],562962838541654,12298204682441981950,1⟩
private theorem v88 : valid d88 = true := by decide
private def d89 : Dictionary := ⟨[(false,0,4),(false,0,5),(false,4,5),(false,1,2),(false,1,3),(false,2,3),(false,9,3)],281487861830998,6149665291174412286,1⟩
private theorem v89 : valid d89 = true := by decide
private def d90 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,2,6),(false,4,14),(false,3,6),(false,4,16),(false,5,14),(false,5,16)],8072993157324839326,17987264347497299966,2⟩
private theorem v90 : valid d90 = true := by decide
private def d91 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,17),(true,14,17)],8685614100434227486,17987255001648463870,2⟩
private theorem v91 : valid d91 = true := by decide
private def d92 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,0,11),(false,1,6),(false,4,14),(false,3,6),(false,4,16),(false,5,14),(false,5,16)],5485701560082212278,17129341915904868350,2⟩
private theorem v92 : valid d92 = true := by decide
private def d93 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,17),(true,13,17)],8685614100836880670,17987255002051117054,2⟩
private theorem v93 : valid d93 = true := by decide
private def d94 : Dictionary := ⟨[(false,3,0),(false,2,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,10),(false,1,10),(false,0,7),(false,4,14),(false,3,7),(false,4,16),(false,5,14),(false,5,16)],3044785746956370902,16994267050376953854,2⟩
private theorem v94 : valid d94 = true := by decide
private def d95 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,17),(true,12,17)],8685614101373751582,17987255002587987966,2⟩
private theorem v95 : valid d95 = true := by decide
private def d96 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,17)],8685614100300009758,17987255001514246142,2⟩
private theorem v96 : valid d96 = true := by decide
private def d97 : Dictionary := ⟨[(false,3,0),(false,2,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,0,11),(false,1,6),(false,4,14),(false,2,6),(false,4,16),(false,5,14),(false,5,16)],4810169862439676758,16994240111931031550,2⟩
private theorem v97 : valid d97 = true := by decide
private def d98 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,17),(true,13,17)],8685614100962709790,17987255002176946174,2⟩
private theorem v98 : valid d98 = true := by decide
private def d99 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,10),(false,1,10),(false,0,7),(false,4,14),(false,2,7),(false,4,16),(false,5,14),(false,5,16)],2639470026956066102,17129385347276865534,2⟩
private theorem v99 : valid d99 = true := by decide
private def d100 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,17),(true,12,17)],8685614101499580702,17987255002713817086,2⟩
private theorem v100 : valid d100 = true := by decide
private def d101 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,17)],8685614100425838878,17987255001640075262,2⟩
private theorem v101 : valid d101 = true := by decide
private def d102 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,10),(false,2,10),(false,0,7),(false,4,14),(false,1,7),(false,4,16),(false,5,14),(false,5,16)],1768049887741604126,17987360556232736766,2⟩
private theorem v102 : valid d102 = true := by decide
private def d103 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,17),(true,12,17)],8685614101902233886,17987255003116470270,2⟩
private theorem v103 : valid d103 = true := by decide
private def d104 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,17)],8685614100828492062,17987255002042728446,2⟩
private theorem v104 : valid d104 = true := by decide
private def d105 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,17)],8685614101365362974,17987255002579599358,2⟩
private theorem v105 : valid d105 = true := by decide
private def d106 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,16),(true,14,16)],8685623446140457246,17987264347354693630,2⟩
private theorem v106 : valid d106 = true := by decide
private def d107 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,16),(true,13,16)],8685649834419523870,17987290735633760254,2⟩
private theorem v107 : valid d107 = true := by decide
private def d108 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,16),(true,12,16)],8685685018791612702,17987325920005849086,2⟩
private theorem v108 : valid d108 = true := by decide
private def d109 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,16)],8685614650047435038,17987255551261671422,2⟩
private theorem v109 : valid d109 = true := by decide
private def d110 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,16),(true,13,16)],8685658080756732190,17987298981970968574,2⟩
private theorem v110 : valid d110 = true := by decide
private def d111 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,16),(true,12,16)],8685693265128821022,17987334166343057406,2⟩
private theorem v111 : valid d111 = true := by decide
private def d112 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,16)],8685622896384643358,17987263797598879742,2⟩
private theorem v112 : valid d112 = true := by decide
private def d113 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,16),(true,12,16)],8685719653407887646,17987360554622124030,2⟩
private theorem v113 : valid d113 = true := by decide
private def d114 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,16)],8685649284663709982,17987290185877946366,2⟩
private theorem v114 : valid d114 = true := by decide
private def d115 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,16)],8685684469035798814,17987325370250035198,2⟩
private theorem v115 : valid d115 = true := by decide
private def d116 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9)],8685614100291621150,17987255001505857534,2⟩
private theorem v116 : valid d116 = true := by decide
private def d117 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9)],7827678371277538614,17129306181231706110,2⟩
private theorem v117 : valid d117 = true := by decide
private def d118 : Dictionary := ⟨[(false,3,0),(false,2,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,2,10),(false,1,10),(false,0,11),(false,5,9),(false,4,9)],7692570382456423254,16994196130794831870,2⟩
private theorem v118 : valid d118 = true := by decide
private def d119 : Dictionary := ⟨[(false,3,0),(false,2,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,2,10),(false,1,10),(false,0,11),(false,5,9),(false,4,9)],7692570382456423254,16994196130794831870,2⟩
private theorem v119 : valid d119 = true := by decide
private def d120 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9)],7827678371277538614,17129306181231706110,2⟩
private theorem v120 : valid d120 = true := by decide
private def d121 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9)],8685614100291621150,17987255001505857534,2⟩
private theorem v121 : valid d121 = true := by decide
private def d122 : Dictionary := ⟨[(false,4,0),(false,2,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,0,11),(false,1,6),(false,3,14),(false,2,6),(false,3,16),(false,5,14),(false,5,16)],4767272416293093718,16981903591478351870,2⟩
private theorem v122 : valid d122 = true := by decide
private def d123 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,14,17),(true,13,17)],8683090721786364190,17983329745680408574,2⟩
private theorem v123 : valid d123 = true := by decide
private def d124 : Dictionary := ⟨[(false,2,0),(false,4,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,4,10),(false,1,10),(false,0,7),(false,3,14),(false,2,7),(false,3,16),(false,5,14),(false,5,16)],2614516610577006902,17135553607521744894,2⟩
private theorem v124 : valid d124 = true := by decide
private def d125 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,14,17),(true,12,17)],8683090722323235102,17983329746217279486,2⟩
private theorem v125 : valid d125 = true := by decide
private def d126 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,14,17)],8683090721249493278,17983329745143537662,2⟩
private theorem v126 : valid d126 = true := by decide
private def d127 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,4,10),(false,2,10),(false,0,7),(false,3,14),(false,1,7),(false,3,16),(false,5,14),(false,5,16)],1756554493688873246,18010351344384155646,2⟩
private theorem v127 : valid d127 = true := by decide
private def d128 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,13,17),(true,12,17)],8683090722725888286,17983329746619932670,2⟩
private theorem v128 : valid d128 = true := by decide
private def d129 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,13,17)],8683090721652146462,17983329745546190846,2⟩
private theorem v129 : valid d129 = true := by decide
private def d130 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,12,17)],8683090722189017374,17983329746083061758,2⟩
private theorem v130 : valid d130 = true := by decide
private def d131 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,17),(true,15,16)],8685614650055823646,17987255551270060030,2⟩
private theorem v131 : valid d131 = true := by decide
private def d132 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,15,16),(true,13,15)],8692098470125830430,17992337494019874814,2⟩
private theorem v132 : valid d132 = true := by decide
private def d133 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,15,16),(true,12,15)],8701105669380571422,18001344693274615806,2⟩
private theorem v133 : valid d133 = true := by decide
private def d134 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,15,16)],8683091270871089438,17983330294765133822,2⟩
private theorem v134 : valid d134 = true := by decide
private def d135 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9)],8683090721115275550,17983329745009319934,2⟩
private theorem v135 : valid d135 = true := by decide
private def d136 : Dictionary := ⟨[(false,2,0),(false,4,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,4,10),(false,0,11),(false,5,9),(false,1,10),(false,3,9)],7818425980938420534,17115287407990618110,2⟩
private theorem v136 : valid d136 = true := by decide
private def d137 : Dictionary := ⟨[(false,4,0),(false,2,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,2,10),(false,1,10),(false,5,9),(false,0,11),(false,3,9)],7674345977234522454,16970644591738836990,2⟩
private theorem v137 : valid d137 = true := by decide
private def d138 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,17),(true,13,15)],8694621299554750750,17996262200768987134,2⟩
private theorem v138 : valid d138 = true := by decide
private def d139 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,17),(true,12,15)],8703628498809491742,18005269400023728126,2⟩
private theorem v139 : valid d139 = true := by decide
private def d140 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,17)],8685614100300009758,17987255001514246142,2⟩
private theorem v140 : valid d140 = true := by decide
private def d141 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,13,15),(true,12,15)],8710112318879498526,18010351342773542910,2⟩
private theorem v141 : valid d141 = true := by decide
private def d142 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,13,15)],8692097920370016542,17992336944264060926,2⟩
private theorem v142 : valid d142 = true := by decide
private def d143 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,12,15)],8701105119624757534,18001344143518801918,2⟩
private theorem v143 : valid d143 = true := by decide
private def d144 : Dictionary := ⟨[(false,4,0),(false,2,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,2,10),(false,1,10),(false,5,9),(false,0,11),(false,3,9)],7674345977234522454,16970644591738836990,2⟩
private theorem v144 : valid d144 = true := by decide
private def d145 : Dictionary := ⟨[(false,2,0),(false,4,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,4,10),(false,0,11),(false,5,9),(false,1,10),(false,3,9)],7818425980938420534,17115287407990618110,2⟩
private theorem v145 : valid d145 = true := by decide
private def d146 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9)],8683090721115275550,17983329745009319934,2⟩
private theorem v146 : valid d146 = true := by decide
private def d147 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,4,9),(false,3,9),(false,0,8),(false,2,14),(false,1,8),(false,2,16),(false,5,14),(false,5,16)],1621437227974328606,18415660879977586686,2⟩
private theorem v147 : valid d147 = true := by decide
private def d148 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,13,17),(true,12,17)],8683081445738086686,17983315315750019070,2⟩
private theorem v148 : valid d148 = true := by decide
private def d149 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,13,17)],8683081444664344862,17983315314676277246,2⟩
private theorem v149 : valid d149 = true := by decide
private def d150 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,12,17)],8683081445201215774,17983315315213148158,2⟩
private theorem v150 : valid d150 = true := by decide
private def d151 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10)],8683081444127473950,17983315314139406334,2⟩
private theorem v151 : valid d151 = true := by decide
private def d152 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,17),(true,14,16)],8685622896518861086,17987263797733097470,2⟩
private theorem v152 : valid d152 = true := by decide
private def d153 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,14,17),(true,13,14)],8827205909325349150,18127444933219393534,2⟩
private theorem v153 : valid d153 = true := by decide
private def d154 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,14,17),(true,12,14)],8971321097401205022,18271560121295249406,2⟩
private theorem v154 : valid d154 = true := by decide
private def d155 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,14,17)],8683090721249493278,17983329745143537662,2⟩
private theorem v155 : valid d155 = true := by decide
private def d156 : Dictionary := ⟨[(false,3,0),(false,4,1),(false,2,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,4,10),(false,5,9),(false,0,11),(false,1,10),(false,2,9)],7548208972629869334,16777513312926515070,2⟩
private theorem v156 : valid d156 = true := by decide
private def d157 : Dictionary := ⟨[(false,4,0),(false,3,1),(false,2,5),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,3,10),(false,5,9),(false,1,10),(false,0,11),(false,2,9)],7539236957747086614,16767980547111608190,2⟩
private theorem v157 : valid d157 = true := by decide
private def d158 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,17),(true,13,14)],8829729288501694750,18131370189715931134,2⟩
private theorem v158 : valid d158 = true := by decide
private def d159 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,17),(true,12,14)],8973844476577550622,18275485377791787006,2⟩
private theorem v159 : valid d159 = true := by decide
private def d160 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,17)],8685614100425838878,17987255001640075262,2⟩
private theorem v160 : valid d160 = true := by decide
private def d161 : Dictionary := ⟨[(false,4,0),(false,3,1),(false,2,5),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,3,10),(false,5,9),(false,1,10),(false,0,11),(false,2,9)],7539236957747086614,16767980547111608190,2⟩
private theorem v161 : valid d161 = true := by decide
private def d162 : Dictionary := ⟨[(false,3,0),(false,4,1),(false,2,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,4,10),(false,5,9),(false,0,11),(false,1,10),(false,2,9)],7548208972629869334,16777513312926515070,2⟩
private theorem v162 : valid d162 = true := by decide
private def d163 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,13,14),(true,12,14)],9115427008355041566,18415660878366973950,2⟩
private theorem v163 : valid d163 = true := by decide
private def d164 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,13,14)],8827196632203329822,18127430502215262206,2⟩
private theorem v164 : valid d164 = true := by decide
private def d165 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,12,14)],8971311820279185694,18271545690291118078,2⟩
private theorem v165 : valid d165 = true := by decide
private def d166 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10)],8683081444127473950,17983315314139406334,2⟩
private theorem v166 : valid d166 = true := by decide
private def d167 : Dictionary := ⟨[(false,2,0),(false,5,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,5,10),(false,0,11),(false,4,9),(false,3,9),(false,1,10),(true,12,17)],7818390265609126198,17115233293302183934,2⟩
private theorem v167 : valid d167 = true := by decide
private def d168 : Dictionary := ⟨[(false,2,0),(false,5,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,5,10),(false,0,11),(false,4,9),(false,3,9),(false,1,10)],7818390264535384374,17115233292228442110,2⟩
private theorem v168 : valid d168 = true := by decide
private def d169 : Dictionary := ⟨[(false,3,0),(false,5,1),(false,2,4),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,5,10),(false,4,9),(false,0,11),(false,2,9),(false,1,10)],7548182533214634774,16777473628034252670,2⟩
private theorem v169 : valid d169 = true := by decide
private def d170 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,13,17),(true,13,16)],7827713556186498358,17129341366140665854,2⟩
private theorem v170 : valid d170 = true := by decide
private def d171 : Dictionary := ⟨[(false,2,0),(false,4,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,4,10),(false,0,11),(false,5,9),(false,1,10),(false,3,9),(true,13,17),(true,13,14)],7962541169551147318,17259402596603344894,2⟩
private theorem v171 : valid d171 = true := by decide
private def d172 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,17),(true,13,16)],8685649285200580894,17987290186414817278,2⟩
private theorem v172 : valid d172 = true := by decide
private def d173 : Dictionary := ⟨[(false,2,0),(false,4,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,4,10),(false,0,11),(false,5,9),(false,1,10),(false,3,9),(true,13,17)],7818425981475291446,17115287408527489022,2⟩
private theorem v173 : valid d173 = true := by decide
private def d174 : Dictionary := ⟨[(false,4,0),(false,5,1),(false,2,3),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,5,10),(false,3,9),(false,2,9),(false,0,11),(false,1,10)],7532481507169079574,16757847345474795390,2⟩
private theorem v174 : valid d174 = true := by decide
private def d175 : Dictionary := ⟨[(false,4,0),(false,5,1),(false,2,3),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,5,10),(false,3,9),(false,2,9),(false,0,11),(false,1,10)],7532481507169079574,16757847345474795390,2⟩
private theorem v175 : valid d175 = true := by decide
private def d176 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,13,17),(true,13,14)],7971793559890265398,17273421369844432894,2⟩
private theorem v176 : valid d176 = true := by decide
private def d177 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,17),(true,13,15)],8694621300083233054,17996262201297469438,2⟩
private theorem v177 : valid d177 = true := by decide
private def d178 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,13,17)],7827678371814409526,17129306181768577022,2⟩
private theorem v178 : valid d178 = true := by decide
private def d179 : Dictionary := ⟨[(false,3,0),(false,5,1),(false,2,4),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,5,10),(false,4,9),(false,0,11),(false,2,9),(false,1,10)],7548182533214634774,16777473628034252670,2⟩
private theorem v179 : valid d179 = true := by decide
private def d180 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,17),(true,13,14)],8829729288904347934,18131370190118584318,2⟩
private theorem v180 : valid d180 = true := by decide
private def d181 : Dictionary := ⟨[(false,2,0),(false,5,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,5,10),(false,0,11),(false,4,9),(false,3,9),(false,1,10),(true,13,14)],7962505452611240246,17259348480304297982,2⟩
private theorem v181 : valid d181 = true := by decide
private def d182 : Dictionary := ⟨[(false,2,0),(false,5,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,5,10),(false,0,11),(false,4,9),(false,3,9),(false,1,10)],7818390264535384374,17115233292228442110,2⟩
private theorem v182 : valid d182 = true := by decide
private def d183 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,17)],8685614100828492062,17987255002042728446,2⟩
private theorem v183 : valid d183 = true := by decide
private def d184 : Dictionary := ⟨[(false,5,0),(false,2,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,2,10),(false,1,10),(false,4,9),(false,3,9),(false,0,11)],7674275068406464854,16970552955714885630,2⟩
private theorem v184 : valid d184 = true := by decide
private def d185 : Dictionary := ⟨[(false,5,0),(false,3,1),(false,2,4),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,3,10),(false,4,9),(false,1,10),(false,2,9),(false,0,11)],7539175325906830614,16767903341957570430,2⟩
private theorem v185 : valid d185 = true := by decide
private def d186 : Dictionary := ⟨[(false,5,0),(false,4,1),(false,2,3),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,4,10),(false,3,9),(false,2,9),(false,1,10),(false,0,11)],7532446314744058134,16757809825213020030,2⟩
private theorem v186 : valid d186 = true := by decide
private def d187 : Dictionary := ⟨[(false,3,0),(false,2,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,2,10),(false,1,10),(false,0,11),(false,5,9),(false,4,9),(true,12,17),(true,12,16)],7692640752274342742,16994266500612751358,2⟩
private theorem v187 : valid d187 = true := by decide
private def d188 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,12,17),(true,12,16)],7827748741095458102,17129376551049625598,2⟩
private theorem v188 : valid d188 = true := by decide
private def d189 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,17),(true,12,16)],8685684470109540638,17987325371323777022,2⟩
private theorem v189 : valid d189 = true := by decide
private def d190 : Dictionary := ⟨[(false,4,0),(false,2,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,2,10),(false,1,10),(false,5,9),(false,0,11),(false,3,9),(true,12,17)],7674345978308264278,16970644592812578814,2⟩
private theorem v190 : valid d190 = true := by decide
private def d191 : Dictionary := ⟨[(false,5,0),(false,4,1),(false,2,3),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,4,10),(false,3,9),(false,2,9),(false,1,10),(false,0,11)],7532446314744058134,16757809825213020030,2⟩
private theorem v191 : valid d191 = true := by decide
private def d192 : Dictionary := ⟨[(false,5,0),(false,3,1),(false,2,4),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,3,10),(false,4,9),(false,1,10),(false,2,9),(false,0,11)],7539175325906830614,16767903341957570430,2⟩
private theorem v192 : valid d192 = true := by decide
private def d193 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,12,17),(true,12,15)],7845692770860762422,17147320580814929918,2⟩
private theorem v193 : valid d193 = true := by decide
private def d194 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,17),(true,12,15)],8703628499874844958,18005269401089081342,2⟩
private theorem v194 : valid d194 = true := by decide
private def d195 : Dictionary := ⟨[(false,3,0),(false,2,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,2,10),(false,1,10),(false,0,11),(false,5,9),(false,4,9),(true,12,17)],7692570383530165078,16994196131868573694,2⟩
private theorem v195 : valid d195 = true := by decide
private def d196 : Dictionary := ⟨[(false,5,0),(false,2,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,2,10),(false,1,10),(false,4,9),(false,3,9),(false,0,11)],7674275068406464854,16970552955714885630,2⟩
private theorem v196 : valid d196 = true := by decide
private def d197 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,17),(true,12,14)],8973844477517074718,18275485378731311102,2⟩
private theorem v197 : valid d197 = true := by decide
private def d198 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,12,17)],7827678372351280438,17129306182305447934,2⟩
private theorem v198 : valid d198 = true := by decide
private def d199 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,17)],8685614101365362974,17987255002579599358,2⟩
private theorem v199 : valid d199 = true := by decide
private def d200 : Dictionary := ⟨[(false,5,0),(false,2,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,0,11),(false,1,6),(false,3,14),(false,2,6),(false,3,16),(false,4,14),(false,4,16)],4767104923714257238,16981855935248422910,2⟩
private theorem v200 : valid d200 = true := by decide
private def d201 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,15,16),(true,13,16)],8683126455243178270,17983365479137222654,2⟩
private theorem v201 : valid d201 = true := by decide
private def d202 : Dictionary := ⟨[(false,2,0),(false,5,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,5,10),(false,1,10),(false,0,7),(false,3,14),(false,2,7),(false,3,16),(false,4,14),(false,4,16)],2614419631695266102,17135578655388809214,2⟩
private theorem v202 : valid d202 = true := by decide
private def d203 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,15,16),(true,12,16)],8683161639615267102,17983400663509311486,2⟩
private theorem v203 : valid d203 = true := by decide
private def d204 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,15,16)],8683091270871089438,17983330294765133822,2⟩
private theorem v204 : valid d204 = true := by decide
private def d205 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,5,10),(false,2,10),(false,0,7),(false,3,14),(false,1,7),(false,3,16),(false,4,14),(false,4,16)],1756510445176422686,18010442465019895806,2⟩
private theorem v205 : valid d205 = true := by decide
private def d206 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,13,16),(true,12,16)],8683186997243740446,17983420867255672830,2⟩
private theorem v206 : valid d206 = true := by decide
private def d207 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,13,16)],8683116628499562782,17983350498511495166,2⟩
private theorem v207 : valid d207 = true := by decide
private def d208 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,12,16)],8683151812871651614,17983385682883583998,2⟩
private theorem v208 : valid d208 = true := by decide
private def d209 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,16),(true,13,15)],8694621849302176030,17996262750516412414,2⟩
private theorem v209 : valid d209 = true := by decide
private def d210 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,16),(true,12,15)],8703629048556917022,18005269949771153406,2⟩
private theorem v210 : valid d210 = true := by decide
private def d211 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,15,16)],8685614650047435038,17987255551261671422,2⟩
private theorem v211 : valid d211 = true := by decide
private def d212 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,13,15),(true,12,15)],8710103041891696926,18010336911903629310,2⟩
private theorem v212 : valid d212 = true := by decide
private def d213 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,13,15)],8692088643382214942,17992322513394147326,2⟩
private theorem v213 : valid d213 = true := by decide
private def d214 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10),(true,12,15)],8701095842636955934,18001329712648888318,2⟩
private theorem v214 : valid d214 = true := by decide
private def d215 : Dictionary := ⟨[(false,5,0),(false,2,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,2,10),(false,1,10),(false,4,9),(false,3,9),(false,0,11)],7674275068406464854,16970552955714885630,2⟩
private theorem v215 : valid d215 = true := by decide
private def d216 : Dictionary := ⟨[(false,2,0),(false,5,1),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,5,10),(false,0,11),(false,4,9),(false,3,9),(false,1,10)],7818390264535384374,17115233292228442110,2⟩
private theorem v216 : valid d216 = true := by decide
private def d217 : Dictionary := ⟨[(false,0,1),(false,2,5),(false,3,4),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,5,10),(false,4,9),(false,3,9),(false,2,10)],8683081444127473950,17983315314139406334,2⟩
private theorem v217 : valid d217 = true := by decide
private def d218 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,5,9),(false,3,9),(false,0,8),(false,2,14),(false,1,8),(false,2,16),(false,4,14),(false,4,16)],1621417918096015646,18415780862353154046,2⟩
private theorem v218 : valid d218 = true := by decide
private def d219 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,13,16),(true,12,16)],8683196274231542046,17983435298125586430,2⟩
private theorem v219 : valid d219 = true := by decide
private def d220 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,13,16)],8683125905487364382,17983364929381408766,2⟩
private theorem v220 : valid d220 = true := by decide
private def d221 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,12,16)],8683161089859453214,17983400113753497598,2⟩
private theorem v221 : valid d221 = true := by decide
private def d222 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,16),(true,13,14)],8829738084460499230,18131378985674735614,2⟩
private theorem v222 : valid d222 = true := by decide
private def d223 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,16),(true,12,14)],8973853272536355102,18275494173750591486,2⟩
private theorem v223 : valid d223 = true := by decide
private def d224 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,14,16)],8685622896384643358,17987263797598879742,2⟩
private theorem v224 : valid d224 = true := by decide
private def d225 : Dictionary := ⟨[(false,5,0),(false,3,1),(false,2,4),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,3,10),(false,4,9),(false,1,10),(false,2,9),(false,0,11)],7539175325906830614,16767903341957570430,2⟩
private theorem v225 : valid d225 = true := by decide
private def d226 : Dictionary := ⟨[(false,3,0),(false,5,1),(false,2,4),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,5,10),(false,4,9),(false,0,11),(false,2,9),(false,1,10)],7548182533214634774,16777473628034252670,2⟩
private theorem v226 : valid d226 = true := by decide
private def d227 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,13,14),(true,12,14)],9115436285342843166,18415675309236887550,2⟩
private theorem v227 : valid d227 = true := by decide
private def d228 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,13,14)],8827205909191131422,18127444933085175806,2⟩
private theorem v228 : valid d228 = true := by decide
private def d229 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9),(true,12,14)],8971321097266987294,18271560121161031678,2⟩
private theorem v229 : valid d229 = true := by decide
private def d230 : Dictionary := ⟨[(false,0,1),(false,2,4),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,4,10),(false,5,9),(false,2,10),(false,3,9)],8683090721115275550,17983329745009319934,2⟩
private theorem v230 : valid d230 = true := by decide
private def d231 : Dictionary := ⟨[(false,2,0),(false,4,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,4,10),(false,0,11),(false,5,9),(false,1,10),(false,3,9),(true,12,16)],7818496349682598198,17115357776734795774,2⟩
private theorem v231 : valid d231 = true := by decide
private def d232 : Dictionary := ⟨[(false,5,0),(false,4,1),(false,2,3),(false,6,7),(false,6,8),(false,7,8),(false,5,11),(false,4,10),(false,3,9),(false,2,9),(false,1,10),(false,0,11)],7532446314744058134,16757809825213020030,2⟩
private theorem v232 : valid d232 = true := by decide
private def d233 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,13,16),(true,13,14)],7971828743725483318,17273456553679650814,2⟩
private theorem v233 : valid d233 = true := by decide
private def d234 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,16),(true,13,15)],8694656483918450974,17996297385132687358,2⟩
private theorem v234 : valid d234 = true := by decide
private def d235 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,13,16)],7827713555649627446,17129341365603794942,2⟩
private theorem v235 : valid d235 = true := by decide
private def d236 : Dictionary := ⟨[(false,3,0),(false,4,1),(false,2,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,4,10),(false,5,9),(false,0,11),(false,1,10),(false,2,9)],7548208972629869334,16777513312926515070,2⟩
private theorem v236 : valid d236 = true := by decide
private def d237 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,16),(true,13,14)],8829764472739565854,18131405373953802238,2⟩
private theorem v237 : valid d237 = true := by decide
private def d238 : Dictionary := ⟨[(false,2,0),(false,4,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,4,10),(false,0,11),(false,5,9),(false,1,10),(false,3,9),(true,13,14)],7962541169014276406,17259402596066473982,2⟩
private theorem v238 : valid d238 = true := by decide
private def d239 : Dictionary := ⟨[(false,2,0),(false,4,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,4,10),(false,0,11),(false,5,9),(false,1,10),(false,3,9)],7818425980938420534,17115287407990618110,2⟩
private theorem v239 : valid d239 = true := by decide
private def d240 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,16)],8685649284663709982,17987290185877946366,2⟩
private theorem v240 : valid d240 = true := by decide
private def d241 : Dictionary := ⟨[(false,4,0),(false,5,1),(false,2,3),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,5,10),(false,3,9),(false,2,9),(false,0,11),(false,1,10)],7532481507169079574,16757847345474795390,2⟩
private theorem v241 : valid d241 = true := by decide
private def d242 : Dictionary := ⟨[(false,4,0),(false,3,1),(false,2,5),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,3,10),(false,5,9),(false,1,10),(false,0,11),(false,2,9)],7539236957747086614,16767980547111608190,2⟩
private theorem v242 : valid d242 = true := by decide
private def d243 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,12,16),(true,12,15)],7845763138531198262,17147390948485365758,2⟩
private theorem v243 : valid d243 = true := by decide
private def d244 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,16),(true,12,15)],8703698867545280798,18005339768759517182,2⟩
private theorem v244 : valid d244 = true := by decide
private def d245 : Dictionary := ⟨[(false,3,0),(false,2,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,2,10),(false,1,10),(false,0,11),(false,5,9),(false,4,9),(true,12,16)],7692640751200600918,16994266499539009534,2⟩
private theorem v245 : valid d245 = true := by decide
private def d246 : Dictionary := ⟨[(false,4,0),(false,2,1),(false,3,5),(false,6,7),(false,6,8),(false,7,8),(false,4,11),(false,2,10),(false,1,10),(false,5,9),(false,0,11),(false,3,9)],7674345977234522454,16970644591738836990,2⟩
private theorem v246 : valid d246 = true := by decide
private def d247 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,16),(true,12,14)],8973914845187510558,18275555746401746942,2⟩
private theorem v247 : valid d247 = true := by decide
private def d248 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,12,16)],7827748740021716278,17129376549975883774,2⟩
private theorem v248 : valid d248 = true := by decide
private def d249 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,16)],8685684469035798814,17987325370250035198,2⟩
private theorem v249 : valid d249 = true := by decide
private def d250 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,5,9),(false,4,9),(false,0,8),(false,2,14),(false,1,8),(false,2,16),(false,3,14),(false,3,16)],1616651535180206366,18446622163497648126,2⟩
private theorem v250 : valid d250 = true := by decide
private def d251 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,15),(true,12,15)],8712635698055844126,18014276599270080510,2⟩
private theorem v251 : valid d251 = true := by decide
private def d252 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,15)],8694621299546362142,17996262200760598526,2⟩
private theorem v252 : valid d252 = true := by decide
private def d253 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,15)],8703628498801103134,18005269400015339518,2⟩
private theorem v253 : valid d253 = true := by decide
private def d254 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,14),(true,12,14)],9117959664519188766,18419600565733425150,2⟩
private theorem v254 : valid d254 = true := by decide
private def d255 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,14)],8829729288367477022,18131370189581713406,2⟩
private theorem v255 : valid d255 = true := by decide
private def d256 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,14)],8973844476443332894,18275485377657569278,2⟩
private theorem v256 : valid d256 = true := by decide
private def d257 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9)],8685614100291621150,17987255001505857534,2⟩
private theorem v257 : valid d257 = true := by decide
private def d258 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,12,15)],7845692769787020598,17147320579741188094,2⟩
private theorem v258 : valid d258 = true := by decide
private def d259 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,15),(true,13,14)],8838736487622218014,18140377388836454398,2⟩
private theorem v259 : valid d259 = true := by decide
private def d260 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,13,14)],7971793559353394486,17273421369307561982,2⟩
private theorem v260 : valid d260 = true := by decide
private def d261 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9)],7827678371277538614,17129306181231706110,2⟩
private theorem v261 : valid d261 = true := by decide
private def d262 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,15)],8694621299546362142,17996262200760598526,2⟩
private theorem v262 : valid d262 = true := by decide
private def d263 : Dictionary := ⟨[(false,3,0),(false,2,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,3,11),(false,2,10),(false,1,10),(false,0,11),(false,5,9),(false,4,9)],7692570382456423254,16994196130794831870,2⟩
private theorem v263 : valid d263 = true := by decide
private def d264 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,15),(true,12,14)],8991858874952814878,18293499776167051262,2⟩
private theorem v264 : valid d264 = true := by decide
private def d265 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,12,15)],7845692769787020598,17147320579741188094,2⟩
private theorem v265 : valid d265 = true := by decide
private def d266 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,15)],8703628498801103134,18005269400015339518,2⟩
private theorem v266 : valid d266 = true := by decide
private def d267 : Dictionary := ⟨[(false,2,0),(false,3,1),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,2,11),(false,3,10),(false,0,11),(false,1,10),(false,5,9),(false,4,9),(true,13,14)],7971793559353394486,17273421369307561982,2⟩
private theorem v267 : valid d267 = true := by decide
private def d268 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,13,14)],8829729288367477022,18131370189581713406,2⟩
private theorem v268 : valid d268 = true := by decide
private def d269 : Dictionary := ⟨[(false,0,1),(false,2,3),(false,4,5),(false,6,7),(false,6,8),(false,7,8),(false,1,11),(false,0,11),(false,3,10),(false,2,10),(false,5,9),(false,4,9),(true,12,14)],8973844476443332894,18275485377657569278,2⟩
private theorem v269 : valid d269 = true := by decide

private def choices (f : BitVec 64) : Bool :=
  let short := decide (f.cpop ≤ 7)
  (((((((((((f &&& 1) == 0) && (short || ((f &&& 72340172838076926) != 0))) || ((f &&& 578721382704613377) == 0)) || (((f &&& 2314885530818453505) == 0) || ((f &&& 4629771061636907009) == 0))) || ((((f &&& 9259542123273814017) == 0) || ((f &&& 4261412865) == 0)) || (((f &&& 279275953455105) == 0) || ((f &&& 71494644084506625) == 0)))) || (((((f &&& 18302628885633695745) == 0) || (((f &&& 1) == 0) && (short || ((f &&& 4785147619643166) != 0)))) || (((f &&& 38281180957114497) == 0) || ((f &&& 2449995581255327745) == 0))) || ((((f &&& 4899991162510655489) == 0) || ((f &&& 9799982325021310977) == 0)) || (((f &&& 4041211905) == 0) || ((f &&& 264844863340545) == 0))))) || ((((((f &&& 1084804560242868225) == 0) || ((f &&& 17356872963885891585) == 0)) || ((((f &&& 1) == 0) && (short || ((f &&& 1407396358730550) != 0))) || ((f &&& 45036683478958209) == 0))) || ((((f &&& 720586935663331329) == 0) || ((f &&& 5764695485306650625) == 0)) || (((f &&& 11529390970613301249) == 0) || ((f &&& 3435659265) == 0)))) || (((((f &&& 225159365525505) == 0) || ((f &&& 3689011044769857537) == 0)) || (((f &&& 14756044179079430145) == 0) || (((f &&& 1) == 0) && (short || ((f &&& 18764713103646) != 0))))) || ((((f &&& 150117696964737) == 0) || ((f &&& 4026589185) == 0)) || (((f &&& 2459528347070234625) == 0) || (((f &&& 4919056694140469249) == 0) || ((f &&& 9838113388280938497) == 0))))))) || (((((((f &&& 67554956483231745) == 0) || ((f &&& 1080879303731707905) == 0)) || (((f &&& 17294068859707326465) == 0) || (((f &&& 1) == 0) && (short || ((f &&& 5519036319030) != 0))))) || ((((f &&& 176609055252609) == 0) || ((f &&& 3422603265) == 0)) || (((f &&& 723390690314682369) == 0) || ((f &&& 5787125522517458945) == 0)))) || (((((f &&& 11574251045034917889) == 0) || ((f &&& 57421754242433025) == 0)) || (((f &&& 3674992271515713537) == 0) || ((f &&& 14699969086062854145) == 0))) || (((((f &&& 1) == 0) && (short || ((f &&& 365122749270) != 0))) || ((f &&& 3233857665) == 0)) || (((f &&& 186916976764929) == 0) || (((f &&& 47850746051821569) == 0) || ((f &&& 6124895494633160705) == 0)))))) || ((((((f &&& 12249790989266321409) == 0) || ((f &&& 868082056674934785) == 0)) || (((f &&& 3472328226699739137) == 0) || ((f &&& 13889312906798956545) == 0))) || (((((f &&& 1) == 0) && (short || ((f &&& 64710840606) != 0))) || ((f &&& 2290649217) == 0)) || (((f &&& 263882790723585) == 0) || ((f &&& 67553994425237505) == 0)))) || (((((f &&& 1080863910803800065) == 0) || ((f &&& 17293822572860801025) == 0)) || (((f &&& 2459565867332009985) == 0) || ((f &&& 4919131734664019969) == 0))) || ((((f &&& 9838263469328039937) == 0) || (((f &&& 1) == 0) && (short || ((f &&& 219127547190) != 0)))) || (((f &&& 2694881409) == 0) || (((f &&& 224300372117505) == 0) || ((f &&& 57420895262081025) == 0)))))))) || ((((((((f &&& 3674937296773185537) == 0) || ((f &&& 14699749187092742145) == 0)) || (((f &&& 723401719622402049) == 0) || ((f &&& 5787213756979216385) == 0))) || ((((f &&& 11574427513958432769) == 0) || (((f &&& 1) == 0) && (short || ((f &&& 3311425356630) != 0)))) || (((f &&& 211930866303105) == 0) || ((f &&& 2852169729) == 0)))) || (((((f &&& 868068828377513985) == 0) || ((f &&& 3472275313510055937) == 0)) || (((f &&& 13889101254040223745) == 0) || ((f &&& 47851467595317249) == 0))) || ((((f &&& 6124987852200607745) == 0) || ((f &&& 12249975704401215489) == 0)) || ((((f &&& 1) == 0) && (short || ((f &&& 844437815252310) != 0))) || (((f &&& 54044020174749825) == 0) || ((f &&& 864704322795997185) == 0)))))) || ((((((f &&& 3458817291183988737) == 0) || ((f &&& 13835269164735954945) == 0)) || (((f &&& 2863136769) == 0) || ((f &&& 187638531227649) == 0))) || ((((f &&& 6148539391267569665) == 0) || ((f &&& 12297078782535139329) == 0)) || (((f &&& 10373750916384712289) == 0) || ((f &&& 9761129973275324129) == 0)))) || (((((f &&& 12961042513627339337) == 0) || ((f &&& 9761129972872670945) == 0)) || (((f &&& 15401958326753180713) == 0) || ((f &&& 9761129972335800033) == 0))) || ((((f &&& 9761129973409541857) == 0) || ((f &&& 13636574211269874857) == 0)) || (((f &&& 9761129972746841825) == 0) || (((f &&& 15807274046753485513) == 0) || ((f &&& 9761129972209970913) == 0))))))) || (((((((f &&& 9761129973283712737) == 0) || ((f &&& 16678694185967947489) == 0)) || (((f &&& 9761129971807317729) == 0) || ((f &&& 9761129972881059553) == 0))) || ((((f &&& 9761129972344188641) == 0) || ((f &&& 9761120627569094369) == 0)) || (((f &&& 9761094239290027745) == 0) || ((f &&& 9761059054917938913) == 0)))) || (((((f &&& 9761129423662116577) == 0) || ((f &&& 9761085992952819425) == 0)) || (((f &&& 9761050808580730593) == 0) || ((f &&& 9761121177324908257) == 0))) || ((((f &&& 9761024420301663969) == 0) || ((f &&& 9761094789045841633) == 0)) || (((f &&& 9761059604673752801) == 0) || (((f &&& 9761129973417930465) == 0) || ((f &&& 10619065702432013001) == 0)))))) || ((((((f &&& 10754173691253128361) == 0) || ((f &&& 10754173691253128361) == 0)) || (((f &&& 10619065702432013001) == 0) || ((f &&& 9761129973417930465) == 0))) || ((((f &&& 13679471657416457897) == 0) || ((f &&& 9763653351923187425) == 0)) || (((f &&& 15832227463132544713) == 0) || ((f &&& 9763653351386316513) == 0)))) || (((((f &&& 9763653352460058337) == 0) || ((f &&& 16690189580020678369) == 0)) || (((f &&& 9763653350983663329) == 0) || ((f &&& 9763653352057405153) == 0))) || ((((f &&& 9763653351520534241) == 0) || ((f &&& 9761129423653727969) == 0)) || (((f &&& 9754645603583721185) == 0) || (((f &&& 9745638404328980193) == 0) || ((f &&& 9763652802838462177) == 0))))))))) || (((((((((f &&& 9763653352594276065) == 0) || ((f &&& 10628318092771131081) == 0)) || (((f &&& 10772398096475029161) == 0) || ((f &&& 9752122774154800865) == 0))) || ((((f &&& 9743115574900059873) == 0) || ((f &&& 9761129973409541857) == 0)) || (((f &&& 9736631754830053089) == 0) || ((f &&& 9754646153339535073) == 0)))) || (((((f &&& 9745638954084794081) == 0) || ((f &&& 10772398096475029161) == 0)) || (((f &&& 10628318092771131081) == 0) || ((f &&& 9763653352594276065) == 0))) || ((((f &&& 16825306845735223009) == 0) || ((f &&& 9763662627971464929) == 0)) || (((f &&& 9763662629045206753) == 0) || ((f &&& 9763662628508335841) == 0))))) || ((((((f &&& 9763662629582077665) == 0) || ((f &&& 9761121177190690529) == 0)) || (((f &&& 9619538164384202465) == 0) || ((f &&& 9475422976308346593) == 0))) || ((((f &&& 9763653352460058337) == 0) || ((f &&& 10898535101079682281) == 0)) || (((f &&& 10907507115962465001) == 0) || ((f &&& 9617014785207856865) == 0)))) || (((((f &&& 9472899597132000993) == 0) || ((f &&& 9761129973283712737) == 0)) || (((f &&& 10907507115962465001) == 0) || ((f &&& 10898535101079682281) == 0))) || ((((f &&& 9331317065354510049) == 0) || ((f &&& 9619547441506221793) == 0)) || (((f &&& 9475432253430365921) == 0) || (((f &&& 9763662629582077665) == 0) || ((f &&& 10628353808100425417) == 0))))))) || (((((((f &&& 10628353809174167241) == 0) || ((f &&& 10898561540494916841) == 0)) || (((f &&& 10619030517523053257) == 0) || ((f &&& 10484202904158404297) == 0))) || ((((f &&& 9761094788508970721) == 0) || ((f &&& 10628318092234260169) == 0)) || (((f &&& 10914262566540472041) == 0) || ((f &&& 10914262566540472041) == 0)))) || (((((f &&& 10474950513819286217) == 0) || ((f &&& 9752122773626318561) == 0)) || (((f &&& 10619065701895142089) == 0) || ((f &&& 10898561540494916841) == 0))) || ((((f &&& 9617014784805203681) == 0) || ((f &&& 10484238621098311369) == 0)) || (((f &&& 10628353809174167241) == 0) || (((f &&& 9761129972881059553) == 0) || ((f &&& 10772469005303086761) == 0)))))) || ((((((f &&& 10907568747802721001) == 0) || ((f &&& 10914297758965493481) == 0)) || (((f &&& 10754103321435208873) == 0) || ((f &&& 10618995332614093513) == 0))) || ((((f &&& 9761059603600010977) == 0) || ((f &&& 10772398095401287337) == 0)) || (((f &&& 10914297758965493481) == 0) || ((f &&& 10907568747802721001) == 0)))) || (((((f &&& 10601051302848789193) == 0) || ((f &&& 9743115573834706657) == 0)) || (((f &&& 10754173690179386537) == 0) || ((f &&& 10772469005303086761) == 0))) || ((((f &&& 9472899596192476897) == 0) || ((f &&& 10619065701358271177) == 0)) || (((f &&& 9761129972344188641) == 0) || (((f &&& 13679639149995294377) == 0) || ((f &&& 9763617618466373345) == 0)))))))) || ((((((((f &&& 15832324442014285513) == 0) || ((f &&& 9763582434094284513) == 0)) || (((f &&& 9763652802838462177) == 0) || ((f &&& 16690233628533128929) == 0))) || ((((f &&& 9763557076465811169) == 0) || ((f &&& 9763627445209988833) == 0)) || (((f &&& 9763592260837900001) == 0) || ((f &&& 9752122224407375585) == 0)))) || (((((f &&& 9743115025152634593) == 0) || ((f &&& 9761129423662116577) == 0)) || (((f &&& 9736641031817854689) == 0) || ((f &&& 9754655430327336673) == 0))) || ((((f &&& 9745648231072595681) == 0) || ((f &&& 10772469005303086761) == 0)) || (((f &&& 10628353809174167241) == 0) || (((f &&& 9763662629582077665) == 0) || ((f &&& 16825326155613535969) == 0)))))) || ((((((f &&& 9763547799478009569) == 0) || ((f &&& 9763618168222187233) == 0)) || (((f &&& 9763582983850098401) == 0) || ((f &&& 9617005989249052385) == 0))) || ((((f &&& 9472890801173196513) == 0) || ((f &&& 9761121177324908257) == 0)) || (((f &&& 10907568747802721001) == 0) || ((f &&& 10898561540494916841) == 0)))) || (((((f &&& 9331307788366708449) == 0) || ((f &&& 9619538164518420193) == 0)) || (((f &&& 9475422976442564321) == 0) || ((f &&& 9763653352594276065) == 0))) || ((((f &&& 10628247724026953417) == 0) || ((f &&& 10914297758965493481) == 0)) || (((f &&& 10474915329984068297) == 0) || (((f &&& 9752087589791100641) == 0) || ((f &&& 10619030518059924169) == 0))))))) || (((((((f &&& 10898535101079682281) == 0) || ((f &&& 9616979600969985761) == 0)) || (((f &&& 10484202904695275209) == 0) || ((f &&& 10628318092771131081) == 0))) || ((((f &&& 9761094789045841633) == 0) || ((f &&& 10914262566540472041) == 0)) || (((f &&& 10907507115962465001) == 0) || ((f &&& 10600980935178353353) == 0)))) || (((((f &&& 9743045206164270817) == 0) || ((f &&& 10754103322508950697) == 0)) || (((f &&& 10772398096475029161) == 0) || ((f &&& 9472829228522041057) == 0))) || ((((f &&& 10618995333687835337) == 0) || ((f &&& 9761059604673752801) == 0)) || (((f &&& 16830092538529345249) == 0) || (((f &&& 9734108375653707489) == 0) || ((f &&& 9752122774163189473) == 0)))))) || ((((((f &&& 9743115574908448481) == 0) || ((f &&& 9328784409190362849) == 0)) || (((f &&& 9617014785342074593) == 0) || ((f &&& 9472899597266218721) == 0))) || ((((f &&& 9761129973417930465) == 0) || ((f &&& 10601051303922531017) == 0)) || (((f &&& 9608007586087333601) == 0) || ((f &&& 10474950514356157129) == 0)))) || (((((f &&& 10619065702432013001) == 0) || ((f &&& 9752122774163189473) == 0)) || (((f &&& 10754173691253128361) == 0) || ((f &&& 9454885198756736737) == 0))) || ((((f &&& 10601051303922531017) == 0) || ((f &&& 9743115574908448481) == 0)) || (((f &&& 10474950514356157129) == 0) || (((f &&& 9617014785342074593) == 0) || ((f &&& 9472899597266218721) == 0))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem covered (f : BitVec 64) (small : f.cpop ≤ 8) (proper : f &&& 9223372036854775809 = 0) : choices f = true := by
  unfold choices
  bv_decide (config := { timeout := 150 })

set_option maxRecDepth 65536 in
set_option maxHeartbeats 18000000 in
theorem properMaskCover (f : BitVec 64) (small : f.cpop ≤ 8)
    (proper : f &&& 9223372036854775809 = 0) :
    ∃ d : Dictionary, valid d = true ∧ accepts d f = true := by
  have h := covered f small proper
  unfold choices at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d0, v0, h⟩
                · exact ⟨d1, v1, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d2, v2, h⟩
                · exact ⟨d3, v3, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d4, v4, h⟩
                · exact ⟨d5, v5, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d6, v6, h⟩
                · exact ⟨d7, v7, h⟩
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d8, v8, h⟩
                · exact ⟨d9, v9, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d10, v10, h⟩
                · exact ⟨d11, v11, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d12, v12, h⟩
                · exact ⟨d13, v13, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d14, v14, h⟩
                · exact ⟨d15, v15, h⟩
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d16, v16, h⟩
                · exact ⟨d17, v17, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d18, v18, h⟩
                · exact ⟨d19, v19, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d20, v20, h⟩
                · exact ⟨d21, v21, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d22, v22, h⟩
                · exact ⟨d23, v23, h⟩
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d24, v24, h⟩
                · exact ⟨d25, v25, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d26, v26, h⟩
                · exact ⟨d27, v27, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d28, v28, h⟩
                · exact ⟨d29, v29, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d30, v30, h⟩
                · rcases Bool.or_eq_true_iff.mp h with h | h
                  · exact ⟨d31, v31, h⟩
                  · exact ⟨d32, v32, h⟩
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d33, v33, h⟩
                · exact ⟨d34, v34, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d35, v35, h⟩
                · exact ⟨d36, v36, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d37, v37, h⟩
                · exact ⟨d38, v38, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d39, v39, h⟩
                · exact ⟨d40, v40, h⟩
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d41, v41, h⟩
                · exact ⟨d42, v42, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d43, v43, h⟩
                · exact ⟨d44, v44, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d45, v45, h⟩
                · exact ⟨d46, v46, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d47, v47, h⟩
                · rcases Bool.or_eq_true_iff.mp h with h | h
                  · exact ⟨d48, v48, h⟩
                  · exact ⟨d49, v49, h⟩
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d50, v50, h⟩
                · exact ⟨d51, v51, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d52, v52, h⟩
                · exact ⟨d53, v53, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d54, v54, h⟩
                · exact ⟨d55, v55, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d56, v56, h⟩
                · exact ⟨d57, v57, h⟩
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d58, v58, h⟩
                · exact ⟨d59, v59, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d60, v60, h⟩
                · exact ⟨d61, v61, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d62, v62, h⟩
                · exact ⟨d63, v63, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d64, v64, h⟩
                · rcases Bool.or_eq_true_iff.mp h with h | h
                  · exact ⟨d65, v65, h⟩
                  · exact ⟨d66, v66, h⟩
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d67, v67, h⟩
                · exact ⟨d68, v68, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d69, v69, h⟩
                · exact ⟨d70, v70, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d71, v71, h⟩
                · exact ⟨d72, v72, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d73, v73, h⟩
                · exact ⟨d74, v74, h⟩
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d75, v75, h⟩
                · exact ⟨d76, v76, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d77, v77, h⟩
                · exact ⟨d78, v78, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d79, v79, h⟩
                · exact ⟨d80, v80, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d81, v81, h⟩
                · rcases Bool.or_eq_true_iff.mp h with h | h
                  · exact ⟨d82, v82, h⟩
                  · exact ⟨d83, v83, h⟩
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d84, v84, h⟩
                · exact ⟨d85, v85, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d86, v86, h⟩
                · exact ⟨d87, v87, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d88, v88, h⟩
                · exact ⟨d89, v89, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d90, v90, h⟩
                · exact ⟨d91, v91, h⟩
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d92, v92, h⟩
                · exact ⟨d93, v93, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d94, v94, h⟩
                · exact ⟨d95, v95, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d96, v96, h⟩
                · exact ⟨d97, v97, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d98, v98, h⟩
                · rcases Bool.or_eq_true_iff.mp h with h | h
                  · exact ⟨d99, v99, h⟩
                  · exact ⟨d100, v100, h⟩
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d101, v101, h⟩
                · exact ⟨d102, v102, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d103, v103, h⟩
                · exact ⟨d104, v104, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d105, v105, h⟩
                · exact ⟨d106, v106, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d107, v107, h⟩
                · exact ⟨d108, v108, h⟩
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d109, v109, h⟩
                · exact ⟨d110, v110, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d111, v111, h⟩
                · exact ⟨d112, v112, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d113, v113, h⟩
                · exact ⟨d114, v114, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d115, v115, h⟩
                · rcases Bool.or_eq_true_iff.mp h with h | h
                  · exact ⟨d116, v116, h⟩
                  · exact ⟨d117, v117, h⟩
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d118, v118, h⟩
                · exact ⟨d119, v119, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d120, v120, h⟩
                · exact ⟨d121, v121, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d122, v122, h⟩
                · exact ⟨d123, v123, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d124, v124, h⟩
                · exact ⟨d125, v125, h⟩
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d126, v126, h⟩
                · exact ⟨d127, v127, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d128, v128, h⟩
                · exact ⟨d129, v129, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d130, v130, h⟩
                · exact ⟨d131, v131, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d132, v132, h⟩
                · rcases Bool.or_eq_true_iff.mp h with h | h
                  · exact ⟨d133, v133, h⟩
                  · exact ⟨d134, v134, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d135, v135, h⟩
                · exact ⟨d136, v136, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d137, v137, h⟩
                · exact ⟨d138, v138, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d139, v139, h⟩
                · exact ⟨d140, v140, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d141, v141, h⟩
                · exact ⟨d142, v142, h⟩
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d143, v143, h⟩
                · exact ⟨d144, v144, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d145, v145, h⟩
                · exact ⟨d146, v146, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d147, v147, h⟩
                · exact ⟨d148, v148, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d149, v149, h⟩
                · exact ⟨d150, v150, h⟩
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d151, v151, h⟩
                · exact ⟨d152, v152, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d153, v153, h⟩
                · exact ⟨d154, v154, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d155, v155, h⟩
                · exact ⟨d156, v156, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d157, v157, h⟩
                · exact ⟨d158, v158, h⟩
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d159, v159, h⟩
                · exact ⟨d160, v160, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d161, v161, h⟩
                · exact ⟨d162, v162, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d163, v163, h⟩
                · exact ⟨d164, v164, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d165, v165, h⟩
                · rcases Bool.or_eq_true_iff.mp h with h | h
                  · exact ⟨d166, v166, h⟩
                  · exact ⟨d167, v167, h⟩
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d168, v168, h⟩
                · exact ⟨d169, v169, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d170, v170, h⟩
                · exact ⟨d171, v171, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d172, v172, h⟩
                · exact ⟨d173, v173, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d174, v174, h⟩
                · exact ⟨d175, v175, h⟩
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d176, v176, h⟩
                · exact ⟨d177, v177, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d178, v178, h⟩
                · exact ⟨d179, v179, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d180, v180, h⟩
                · exact ⟨d181, v181, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d182, v182, h⟩
                · rcases Bool.or_eq_true_iff.mp h with h | h
                  · exact ⟨d183, v183, h⟩
                  · exact ⟨d184, v184, h⟩
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d185, v185, h⟩
                · exact ⟨d186, v186, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d187, v187, h⟩
                · exact ⟨d188, v188, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d189, v189, h⟩
                · exact ⟨d190, v190, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d191, v191, h⟩
                · exact ⟨d192, v192, h⟩
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d193, v193, h⟩
                · exact ⟨d194, v194, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d195, v195, h⟩
                · exact ⟨d196, v196, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d197, v197, h⟩
                · exact ⟨d198, v198, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d199, v199, h⟩
                · rcases Bool.or_eq_true_iff.mp h with h | h
                  · exact ⟨d200, v200, h⟩
                  · exact ⟨d201, v201, h⟩
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d202, v202, h⟩
                · exact ⟨d203, v203, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d204, v204, h⟩
                · exact ⟨d205, v205, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d206, v206, h⟩
                · exact ⟨d207, v207, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d208, v208, h⟩
                · exact ⟨d209, v209, h⟩
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d210, v210, h⟩
                · exact ⟨d211, v211, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d212, v212, h⟩
                · exact ⟨d213, v213, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d214, v214, h⟩
                · exact ⟨d215, v215, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d216, v216, h⟩
                · rcases Bool.or_eq_true_iff.mp h with h | h
                  · exact ⟨d217, v217, h⟩
                  · exact ⟨d218, v218, h⟩
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d219, v219, h⟩
                · exact ⟨d220, v220, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d221, v221, h⟩
                · exact ⟨d222, v222, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d223, v223, h⟩
                · exact ⟨d224, v224, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d225, v225, h⟩
                · exact ⟨d226, v226, h⟩
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d227, v227, h⟩
                · exact ⟨d228, v228, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d229, v229, h⟩
                · exact ⟨d230, v230, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d231, v231, h⟩
                · exact ⟨d232, v232, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d233, v233, h⟩
                · rcases Bool.or_eq_true_iff.mp h with h | h
                  · exact ⟨d234, v234, h⟩
                  · exact ⟨d235, v235, h⟩
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d236, v236, h⟩
                · exact ⟨d237, v237, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d238, v238, h⟩
                · exact ⟨d239, v239, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d240, v240, h⟩
                · exact ⟨d241, v241, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d242, v242, h⟩
                · exact ⟨d243, v243, h⟩
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d244, v244, h⟩
                · exact ⟨d245, v245, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d246, v246, h⟩
                · exact ⟨d247, v247, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d248, v248, h⟩
                · exact ⟨d249, v249, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d250, v250, h⟩
                · rcases Bool.or_eq_true_iff.mp h with h | h
                  · exact ⟨d251, v251, h⟩
                  · exact ⟨d252, v252, h⟩
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d253, v253, h⟩
                · exact ⟨d254, v254, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d255, v255, h⟩
                · exact ⟨d256, v256, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d257, v257, h⟩
                · exact ⟨d258, v258, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d259, v259, h⟩
                · exact ⟨d260, v260, h⟩
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d261, v261, h⟩
                · exact ⟨d262, v262, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d263, v263, h⟩
                · exact ⟨d264, v264, h⟩
            · rcases Bool.or_eq_true_iff.mp h with h | h
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d265, v265, h⟩
                · exact ⟨d266, v266, h⟩
              · rcases Bool.or_eq_true_iff.mp h with h | h
                · exact ⟨d267, v267, h⟩
                · rcases Bool.or_eq_true_iff.mp h with h | h
                  · exact ⟨d268, v268, h⟩
                  · exact ⟨d269, v269, h⟩

end OpenGoatSprint.DictionaryCover


/- Adapted from Clb395FiveProfiles.lean by engineerA314 (Apache License 2.0),
commit 883696d9e26c757640458653c678c2da7a5f58e2. Modified for six groups,
arbitrary AND/OR subset programs, and the 32-gate budget. See LICENSE. -/

namespace PEqualNP.Outside.SixProfileLift
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev Mask := Fin 8 → Fin 8 → Bool
def bor (f g : Mask) : Mask := fun i j => f i j || g i j
def band (f g : Mask) : Mask := fun i j => f i j && g i j
def zm : Mask := fun _ _ => false
def row (i : Fin 8) : Mask := fun u _ => decide (i = u)
def col (i : Fin 8) : Mask := fun _ v => decide (i = v)
private def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
private def wires (gs : List Gate) (u v : Fin 8) := gs.foldl step (oneEach u v)
private theorem wlen_aux (gs : List Gate) (s : List Bool) :
    (gs.foldl step s).length = s.length + gs.length := by
  induction gs generalizing s with
  | nil => simp
  | cons g gs ih => simp [ih,step,Nat.add_left_comm,Nat.add_comm]
private theorem wlen (gs : List Gate) (u v : Fin 8) : (wires gs u v).length = 16 + gs.length := by
  simp [wires,wlen_aux,oneEach]

structure Pool where
  gs : List Gate
  ok : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2
def Has (S : Pool) (m : Mask) : Prop :=
  ∃ i, i < 16+S.gs.length ∧ ∀ u v, (wires S.gs u v).getD i false = m u v
structure Ext (S T : Pool) (k : ℕ) : Prop where
  cost : T.gs.length ≤ S.gs.length+k
  keep : ∀ {m}, Has S m → Has T m
private theorem cat {S T U : Pool} {k l : ℕ} (h : Ext S T k) (t : Ext T U l) :
    Ext S U (k+l) := ⟨by have := h.cost; have := t.cost; omega,fun ha => t.keep (h.keep ha)⟩

private theorem empty : ∃ S : Pool, S.gs.length = 0 ∧ (∀ i, Has S (row i)) ∧ (∀ j, Has S (col j)) := by
  let S : Pool := ⟨[],by simp⟩
  refine ⟨S,rfl,?_,?_⟩
  · intro i
    refine ⟨i.val,by have := i.isLt; change _ < 16+0; omega,?_⟩
    intro u v
    fin_cases i <;> rfl
  · intro j
    refine ⟨8+j.val,by have := j.isLt; change _ < 16+0; omega,?_⟩
    intro u v
    fin_cases j <;> rfl

private theorem appendGate (S : Pool) (g : Gate)
    (hg : g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (m : Mask) (h : ∀ u v, g.op.eval (g.inputs.map fun i => (wires S.gs u v).getD i false) = m u v) :
    ∃ T : Pool, Ext S T 1 ∧ Has T m := by
  let T : Pool := ⟨S.gs++[g], by
    intro t ht
    rcases List.mem_append.mp ht with hh | hh
    · exact S.ok _ hh
    · simpa [List.mem_singleton.mp hh] using hg⟩
  have eqw (u v : Fin 8) : wires T.gs u v = wires S.gs u v ++ [m u v] := by
    change ((S.gs++[g]).foldl step (oneEach u v)) = _
    rw [List.foldl_append]
    change wires S.gs u v ++ [_] = _
    rw [← h u v]
    rfl
  refine ⟨T,⟨by simp [T],?_⟩, ?_⟩
  · rintro f ⟨i,hi,hf⟩
    refine ⟨i,by simp [T]; omega,?_⟩
    intro u v
    have hl : i < (wires S.gs u v).length := by simpa [wlen] using hi
    rw [eqw]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append,hl] using hf u v
  · refine ⟨16+S.gs.length,by simp [T],?_⟩
    intro u v
    rw [eqw,← wlen S.gs u v]
    simp [List.getD_eq_getElem?_getD]

private theorem addOr {S : Pool} {f g : Mask} (hf : Has S f) (hg : Has S g) :
    ∃ T : Pool, Ext S T 1 ∧ Has T (bor f g) := by
  obtain ⟨i,_,hi⟩ := hf
  obtain ⟨j,_,hj⟩ := hg
  apply appendGate S ⟨.or,[i,j]⟩ (by simp)
  intro u v
  simp only [List.getD_eq_getElem?_getD] at hi hj
  simp [GateOp.eval,bor,hi,hj]
private theorem addAnd {S : Pool} {f g : Mask} (hf : Has S f) (hg : Has S g) :
    ∃ T : Pool, Ext S T 1 ∧ Has T (band f g) := by
  obtain ⟨i,_,hi⟩ := hf
  obtain ⟨j,_,hj⟩ := hg
  apply appendGate S ⟨.and,[i,j]⟩ (by simp)
  intro u v
  simp only [List.getD_eq_getElem?_getD] at hi hj
  simp [GateOp.eval,band,hi,hj]
private theorem addZero (S : Pool) : ∃ T : Pool, Ext S T 1 ∧ Has T zm :=
  appendGate S ⟨.or,[]⟩ (by simp) zm (by intros; rfl)

def update (f : Fin 6 → Mask) (slot : Fin 6) (g : Mask) (i : Fin 6) : Mask :=
  if i=slot then bor (f i) g else f i
private theorem addGroup {S : Pool} (f : Fin 6 → Mask) (slot : Fin 6) (g : Mask)
    (hf : ∀ i, Has S (f i)) (hg : Has S g) :
    ∃ T : Pool, Ext S T 1 ∧ ∀ i, Has T (update f slot g i) := by
  obtain ⟨T,h,hr⟩ := addOr (hf slot) hg
  refine ⟨T,h,?_⟩
  intro i
  by_cases hi : i=slot
  · subst i; simpa [update] using hr
  · simpa [update,hi] using h.keep (hf i)

def first (i : Fin 6) : Fin 8 := ⟨i.val,by omega⟩
def extras (g : Fin 2 → Fin 6) (i : Fin 8) : Fin 6 :=
  if h : i.val < 6 then ⟨i.val,h⟩ else g ⟨i.val-6,by omega⟩
def tag (f : Fin 8 → Fin 6) (s : ℕ) : Mask := fun u _ => s.testBit (f u).val
private theorem update_eval (f : Fin 6 → Mask) (s i : Fin 6) (π : Fin 8 ≃ Fin 8) (a z v : Fin 8) :
    update f s (row (π a)) i (π z) v = (f i (π z) v || (decide (i=s) && decide (a=z))) := by
  by_cases h : i=s <;> simp [update,h,bor,row]

/-- Two OR gates group the eight physical row wires into six labels. -/
private theorem rows6 (π : Fin 8 ≃ Fin 8) (g : Fin 2 → Fin 6) :
    ∃ S : Pool, S.gs.length ≤ 2 ∧ (∀ i : Fin 6, Has S (tag (fun u => extras g (π.symm u)) (2^i.val))) ∧
      (∀ j, Has S (col j)) := by
  obtain ⟨S,hs,hr,hc⟩ := empty
  let a := fun i => row (π (first i))
  let b := update a (g 0) (row (π 6))
  obtain ⟨T,e1,h1⟩ := addGroup a (g 0) _ (fun i => hr (π (first i))) (hr (π 6))
  obtain ⟨U,e2,h2⟩ := addGroup b (g 1) _ h1 (e1.keep (hr (π 7)))
  refine ⟨U,by have := (cat e1 e2).cost; omega,?_,fun j => e2.keep (e1.keep (hc j))⟩
  intro i
  have eq : update b (g 1) (row (π 7)) i = tag (fun u => extras g (π.symm u)) (2^i.val) := by
    funext u v
    obtain ⟨z,rfl⟩ := π.surjective u
    simp only [b,update_eval,a,row,Equiv.apply_eq_iff_eq,tag,Equiv.symm_apply_apply,Nat.testBit_two_pow]
    fin_cases z <;> fin_cases i <;> simp [first,extras,Fin.ext_iff,eq_comm]
  exact eq ▸ h2 i

private theorem addMask {S : Pool} {f : Fin 8 → Fin 6} {a b : ℕ}
    (ha : Has S (tag f a)) (hb : Has S (tag f b)) :
    ∃ T, Ext S T 1 ∧ Has T (tag f (a ||| b)) := by
  obtain ⟨T,e,h⟩ := addOr ha hb
  have he : bor (tag f a) (tag f b) = tag f (a ||| b) := by
    funext u v
    simp [tag,bor,Nat.testBit_or]
  exact ⟨T,e,he ▸ h⟩

abbrev Op := Bool × Nat × Nat
def applyOp (op : Op) (w : List Nat) : List Nat :=
  let a := w.getD op.2.1 0
  let b := w.getD op.2.2 0
  w ++ [if op.1 then a &&& b else a ||| b]
def run (ops : List Op) (w : List Nat) : List Nat := ops.foldl (fun ws op => applyOp op ws) w
def Wf (n : Nat) : List Op → Prop
  | [] => True
  | op :: ops => op.2.1 < n ∧ op.2.2 < n ∧ Wf (n+1) ops

private theorem realize (ops : List Op) {S : Pool} {f : Fin 8 → Fin 6} (w : List Nat)
    (hw : Wf w.length ops) (stock : ∀ m ∈ w, Has S (tag f m)) :
    ∃ T, Ext S T ops.length ∧ ∀ m ∈ run ops w, Has T (tag f m) := by
  induction ops generalizing S w with
  | nil => exact ⟨S,⟨by simp,fun h => h⟩,stock⟩
  | cons op ops ih =>
    obtain ⟨left,right,rest⟩ := hw
    let a := w.getD op.2.1 0
    let b := w.getD op.2.2 0
    have ha : Has S (tag f a) := stock _ (by simp [a,List.getD_eq_getElem?_getD,left])
    have hb : Has S (tag f b) := stock _ (by simp [b,List.getD_eq_getElem?_getD,right])
    have step : ∃ U, Ext S U 1 ∧ Has U (tag f (if op.1 then a &&& b else a ||| b)) := by
      cases hp : op.1 with
      | false => simpa using addMask ha hb
      | true =>
        obtain ⟨T,e,h⟩ := addAnd ha hb
        have eq : band (tag f a) (tag f b) = tag f (a &&& b) := by
          funext u v; simp [band,tag,Nat.testBit_and]
        exact ⟨T,e,eq ▸ h⟩
    obtain ⟨U,e,h⟩ := step
    have hu : ∀ m ∈ applyOp op w, Has U (tag f m) := by
      intro m hm
      rcases List.mem_append.mp hm with old | new
      · exact e.keep (stock _ old)
      · simpa [List.mem_singleton.mp new,a,b] using h
    have hw' : Wf (applyOp op w).length ops := by simpa [applyOp] using rest
    obtain ⟨T,d,ht⟩ := ih (applyOp op w) hw' hu
    exact ⟨T,by simpa [Nat.add_comm] using cat e d,ht⟩

def initial : List Nat := [1,2,4,8,16,32]
def Supplies (ops : List Op) (M : Fin 8 → Fin 64) : Prop :=
  Wf 6 ops ∧ ops.length ≤ 15 ∧ ∀ j, M j ≠ 0 → M j ≠ 63 → (M j).val ∈ run ops initial
def Ready (S : Pool) (f : Fin 8 → Fin 6) (M : Fin 8 → Fin 64) : Prop :=
  (∀ j, M j ≠ 0 → M j ≠ 63 → Has S (tag f (M j).val)) ∧ ∀ j, Has S (col j)
private theorem ready_ext {S T : Pool} {f : Fin 8 → Fin 6} {M : Fin 8 → Fin 64} {k : ℕ}
    (e : Ext S T k) (h : Ready S f M) : Ready T f M :=
  ⟨fun j a b => e.keep (h.1 j a b),fun j => e.keep (h.2 j)⟩
def term (f : Fin 8 → Fin 6) (M : Fin 8 → Fin 64) (j : Fin 8) := band (tag f (M j).val) (col j)
private theorem buildTerm {S : Pool} {f : Fin 8 → Fin 6} {M : Fin 8 → Fin 64} (ready : Ready S f M)
    (j : Fin 8) : ∃ T, Ext S T 1 ∧ Has T (term f M j) := by
  by_cases z : M j = 0
  · obtain ⟨T,e,h⟩ := addZero S
    have eq : term f M j = zm := by funext u v; simp [term,band,tag,z,zm]
    exact ⟨T,e,eq ▸ h⟩
  by_cases full : M j = 63
  · have hh : ∀ k : Fin 6, (63 : Nat).testBit k.val = true := by decide
    have eq : term f M j = col j := by funext u v; simp [term,band,tag,full,hh]
    exact ⟨S,⟨by omega,fun h => h⟩,eq ▸ ready.2 j⟩
  exact addAnd (ready.1 j z full) (ready.2 j)

def remTerms (f : Fin 8 → Fin 6) (M : Fin 8 → Fin 64) (acc : Mask) : List (Fin 8) → Mask
  | [] => acc
  | j :: js => remTerms f M (bor acc (term f M j)) js
private theorem extendTerms {S : Pool} {f : Fin 8 → Fin 6} (M : Fin 8 → Fin 64)
    (js : List (Fin 8)) (ready : Ready S f M) {acc : Mask} (ha : Has S acc) :
    ∃ T, Ext S T (2 * js.length) ∧ Has T (remTerms f M acc js) := by
  induction js generalizing S acc with
  | nil => exact ⟨S,⟨by simp, fun h => h⟩,ha⟩
  | cons j js ih =>
    obtain ⟨A,ea,ht⟩ := buildTerm ready j
    obtain ⟨B,eb,hb⟩ := addOr (ea.keep ha) ht
    have ab := cat ea eb
    obtain ⟨T,e,fHas⟩ := ih (ready_ext ab ready) hb
    have eq : 1+1+2*js.length = 2*(j::js).length := by simp; omega
    exact ⟨T,eq ▸ cat ab e,fHas⟩

def family (π : Fin 8 ≃ Fin 8) (g : Fin 2 → Fin 6) (M : Fin 8 → Fin 64) : Mask :=
  fun u v => (M v).val.testBit (extras g (π.symm u)).val

theorem family_circuit (π : Fin 8 ≃ Fin 8) (g : Fin 2 → Fin 6) (M : Fin 8 → Fin 64)
    (ops : List Op) (hyp : Supplies ops M) : RepSizeAtMost (family π g M) 32 := by
  let f := fun u => extras g (π.symm u)
  obtain ⟨A,hA,hin,hcol⟩ := rows6 π g
  have hs0 : ∀ m ∈ initial, Has A (tag f m) := by
    intro m hm
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hin 0
    · exact hin 1
    · exact hin 2
    · exact hin 3
    · exact hin 4
    · exact hin 5
  obtain ⟨S,es,hs⟩ := realize ops initial hyp.1 hs0
  have hready : Ready S f M := ⟨fun j a b => hs _ (hyp.2.2 j a b),fun j => es.keep (hcol j)⟩
  obtain ⟨T,et,ht⟩ := buildTerm hready 0
  let js : List (Fin 8) := [1,2,3,4,5,6,7]
  obtain ⟨U,eu,hu⟩ := extendTerms M js (ready_ext et hready) ht
  obtain ⟨out,_,hout⟩ := hu
  refine ⟨⟨U.gs,out⟩,U.ok,?_,?_⟩
  · change U.gs.length ≤ 32
    have e := (cat et eu).cost
    change U.gs.length ≤ S.gs.length + (1+2*7) at e
    have hcost := es.cost
    have hlen := hyp.2.1
    omega
  · intro u v
    change (wires U.gs u v).getD out false = _
    rw [hout u v]
    fin_cases v <;> simp [js,remTerms,term,bor,band,col,tag,family,f]


/-- Pick one representative of each row, augment to exactly six indices,
and use a permutation to move those indices to the front. -/
private theorem representatives (A : Mask) (h : (Finset.univ.image A).card ≤ 6) :
    ∃ π : Fin 8 ≃ Fin 8, ∀ u, ∃ k : Fin 6, A (π (first k)) = A u := by
  classical
  let im := Finset.univ.image A
  have pre (v : ↥im) : ∃ i, A i = v.val := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp v.property
    exact ⟨i,hi⟩
  let pick (v : ↥im) := (pre v).choose
  let chosen := Finset.univ.image pick
  have hchosen : chosen.card ≤ 6 := calc
    _ ≤ Fintype.card ↥im := by simpa [chosen] using (Finset.card_image_le (f:=pick) (s:=Finset.univ))
    _ = im.card := Fintype.card_coe _
    _ ≤ _ := h
  obtain ⟨all,hsub,_,h5⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ chosen) hchosen (show 6 ≤ (Finset.univ : Finset (Fin 8)).card by decide)
  let a : Fin 6 ≃ {i : Fin 8 // i ∈ all} := (Fintype.equivFinOfCardEq (by simpa using h5)).symm
  let b : Fin 2 ≃ {i : Fin 8 // i ∉ all} := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl (fun i : Fin 8 => i ∈ all)]
    simp [h5])).symm
  let e : Fin 6 ⊕ Fin 2 ≃ Fin 8 := (a.sumCongr b).trans (Equiv.sumCompl (fun i => i ∈ all))
  let π : Fin 8 ≃ Fin 8 := finSumFinEquiv.symm.trans e
  have hp (k : Fin 6) : π (first k) = (a k).val := by
    change e (finSumFinEquiv.symm (Fin.castAdd 2 k)) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  refine ⟨π,?_⟩
  intro u
  let v : ↥im := ⟨A u,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hm : pick v ∈ all := hsub (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  let z : ↥all := ⟨pick v,hm⟩
  exact ⟨a.symm z,by rw [hp,a.apply_symm_apply]; exact (pre v).choose_spec⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem mask_exists : ∀ bs : Fin 6 → Bool,
    ∃ m : Fin 64, ∀ i : Fin 6, m.val.testBit i.val = bs i := by decide

theorem smallRows (supply : ∀ M, ∃ ops, Supplies ops M) (A : Mask) (hm : (Finset.univ.image A).card ≤ 6) : RepSizeAtMost A 32 := by
  classical
  obtain ⟨π,hπ⟩ := representatives A hm
  let g (j : Fin 2) := (hπ (π (Fin.natAdd 6 j))).choose
  have hg (j : Fin 2) : A (π (first (g j))) = A (π (Fin.natAdd 6 j)) := (hπ _).choose_spec
  let bs (v : Fin 8) (i : Fin 6) := A (π (first i)) v
  let M (v : Fin 8) := (mask_exists (bs v)).choose
  have hM (v : Fin 8) (i : Fin 6) : (M v).val.testBit i.val = A (π (first i)) v :=
    (mask_exists (bs v)).choose_spec i
  have he : family π g M = A := by
    funext u v
    obtain ⟨z,rfl⟩ := π.surjective u
    simp only [family,Equiv.symm_apply_apply,hM]
    by_cases hz : z.val < 6
    · have hf : first (extras g z) = z := Fin.ext (by simp [first,extras,hz])
      rw [hf]
    · let j : Fin 2 := ⟨z.val-6,by omega⟩
      have hj : Fin.natAdd 6 j = z := Fin.ext (by simp [j]; omega)
      have ha : extras g z = g j := by simp [extras,hz,j]
      rw [ha,hg,hj]
  obtain ⟨ops,hops⟩ := supply M
  exact he ▸ family_circuit π g M ops hops


private def flipWire (i : ℕ) := if i<8 then i+8 else if i<16 then i-8 else i
private def flipGate (g : Gate) : Gate := ⟨g.op,g.inputs.map flipWire⟩
private theorem flip_read (u v : Fin 8) (s : List Bool) (i : ℕ) :
    (oneEach v u ++ s).getD (flipWire i) false = (oneEach u v ++ s).getD i false := by
  by_cases h : i < 16
  · have small (j : Fin 16) :
        (oneEach v u ++ s).getD (flipWire j.val) false = (oneEach u v ++ s).getD j.val false := by
      fin_cases j <;> rfl
    exact small ⟨i,h⟩
  · have h8 : ¬ i<8 := by omega
    have hlen (a b : Fin 8) : (oneEach a b).length = 16 := by simp [oneEach]
    simp [flipWire,h,h8,List.getD_eq_getElem?_getD,List.getElem?_append,hlen]

private theorem flip_run (gs : List Gate) (u v : Fin 8) (s : List Bool) :
    ∃ t, (gs.map flipGate).foldl step (oneEach v u ++ s) = oneEach v u ++ t ∧
      gs.foldl step (oneEach u v ++ s) = oneEach u v ++ t := by
  induction gs generalizing s with
  | nil => exact ⟨s,rfl,rfl⟩
  | cons g gs ih =>
    let z := g.op.eval (g.inputs.map fun i => (oneEach u v ++ s).getD i false)
    have hval : g.op.eval ((g.inputs.map flipWire).map fun i => (oneEach v u ++ s).getD i false) = z := by
      simp only [List.map_map,Function.comp_def,flip_read]
      rfl
    obtain ⟨t,ht,hu⟩ := ih (s++[z])
    refine ⟨t,?_,?_⟩
    · simpa only [List.map_cons,List.foldl_cons,step,flipGate,hval,List.append_assoc] using ht
    · simpa only [List.foldl_cons,step,z,List.append_assoc] using hu

theorem transpose {A : Mask} {k : ℕ} (h : RepSizeAtMost A k) :
    RepSizeAtMost (fun i j => A j i) k := by
  obtain ⟨C,hf,hs,hr⟩ := h
  let D : Circuit := ⟨C.gates.map flipGate,flipWire C.output⟩
  refine ⟨D,?_,by simpa [D,Circuit.size] using hs,?_⟩
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    simpa [flipGate] using hf x hx
  · intro i j
    obtain ⟨t,ht,hu⟩ := flip_run C.gates j i []
    simp only [List.append_nil] at ht hu
    have hh : D.eval (oneEach i j) = C.eval (oneEach j i) := by
      change ((C.gates.map flipGate).foldl step _).getD _ false = (C.gates.foldl step _).getD _ false
      rw [ht,hu,flip_read]
    exact hh.trans (hr j i)

theorem sixProfileBoundOfSupply (supply : ∀ M, ∃ ops, Supplies ops M) (A : Mask)
    (h : (Finset.univ.image A).card ≤ 6 ∨ (Finset.univ.image (fun j i => A i j)).card ≤ 6) :
    RepSizeAtMost A 32 := by
  rcases h with rows | cols
  · exact smallRows supply A rows
  · exact transpose (smallRows supply (fun j i => A i j) cols)

end PEqualNP.Outside.SixProfileLift


/- Bridge the checked dictionary cover to the 32-gate statement on physical inputs. -/
namespace OpenGoatSprint
open DictionaryCover
open PEqualNP.Outside.SixProfileLift
open PEqualNP.Represents
set_option maxRecDepth 65536
set_option maxHeartbeats 900000

private theorem bitsetRead (xs : List Nat) (i : Nat) (hi : i < 64) :
    (bitset xs).getLsbD i = decide (i ∈ xs) := by
  have aux (ys : List Nat) (s : BitVec 64) :
      (ys.foldl (fun t k => t ||| ((1 : BitVec 64) <<< k)) s).getLsbD i =
      (s.getLsbD i || decide (i ∈ ys)) := by
    induction ys generalizing s with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons,ih]
      by_cases h : i=y
      · subst y; simp [hi]
      · by_cases lt : i < y
        · simp [hi,h,lt]
        · have pos : i-y ≠ 0 := by omega
          simp [hi,h,lt,pos]
  simpa [bitset] using aux xs 0

private theorem popCard (s : Finset Nat) (bounded : ∀ i ∈ s, i < 64) :
    (bitset s.toList).cpop.toNat = s.card := by
  let f := bitset s.toList
  have countBelow (n : Nat) (hn : n ≤ 64) : f.cpopNatRec n 0 = (s.filter (· < n)).card := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hl : n < 64 := by omega
      have he := ih (by omega)
      rw [BitVec.cpopNatRec_succ,BitVec.cpopNatRec_eq (acc := 0 + _),he]
      have bit : f.getLsbD n = decide (n ∈ s) := by simp [f,bitsetRead _ _ hl]
      rw [bit]
      by_cases h : n ∈ s
      · have e : s.filter (· < n+1) = insert n (s.filter (· < n)) := by
          ext x; by_cases hx : x=n <;> simp [hx,h] ; omega
        rw [e,Finset.card_insert_of_notMem (by simp)]
        simp [h]
      · have e : s.filter (· < n+1) = s.filter (· < n) := by
          ext x; by_cases hx : x=n <;> simp [hx,h] ; omega
        rw [e]
        simp [h]
  have e : s.filter (· < 64) = s := Finset.filter_eq_self.2 bounded
  rw [BitVec.toNat_cpop,countBelow 64 (by decide),e]

private theorem readSubset {x y : BitVec 64} (h : x &&& ~~~y = 0)
    {i : Nat} (hi : i<64) (hx : x.getLsbD i = true) : y.getLsbD i = true := by
  have hj := congrArg (fun v : BitVec 64 => v.getLsbD i) h
  simpa [hi,hx] using hj

private theorem wfZip (ops : List DictionaryCover.Op) (offset : Nat)
    (h : ∀ p ∈ ops.zipIdx offset, p.1.2.1 < 6+p.2 ∧ p.1.2.2 < 6+p.2) :
    Wf (6+offset) ops := by
  induction ops generalizing offset with
  | nil => trivial
  | cons op ops ih =>
    rw [List.zipIdx_cons] at h
    have hh := h (op,offset) (by simp)
    refine ⟨hh.1,hh.2,?_⟩
    apply ih (offset+1)
    intro p hp
    exact h p (List.mem_cons_of_mem _ hp)

private theorem wfAppend (p q : List DictionaryCover.Op) (n : Nat)
    (hp : Wf n p) (hq : Wf (n+p.length) q) : Wf n (p++q) := by
  induction p generalizing n with
  | nil => simpa using hq
  | cons a p ih =>
    refine ⟨hp.1,hp.2.1,ih (n+1) hp.2.2 ?_⟩
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hq

private theorem lenRun (p : List DictionaryCover.Op) (w : List Nat) :
    (run p w).length = w.length + p.length := by
  induction p generalizing w with
  | nil => simp [run]
  | cons a p ih =>
    change (run p (applyOp a w)).length = _
    simp [ih,applyOp,Nat.add_comm,Nat.add_left_comm]

private theorem addMissing (w needs : List Nat)
    (hr : ∀ m ∈ needs, ∃ a ∈ w, ∃ b ∈ w, a ||| b = m) :
    ∃ ps, Wf w.length ps ∧ ps.length = needs.length ∧
      ∀ m ∈ w ++ needs, m ∈ run ps w := by
  induction needs generalizing w with
  | nil => exact ⟨[],trivial,rfl,by simp [run]⟩
  | cons m ns ih =>
    obtain ⟨a,ha,b,hb,hab⟩ := hr m (by simp)
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem ha
    obtain ⟨j,hj,hj'⟩ := List.getElem_of_mem hb
    let op : DictionaryCover.Op := (false,i,j)
    have es : applyOp op w = w ++ [m] := by simp [applyOp,op,List.getD_eq_getElem?_getD,hi,hj,he,hj',hab]
    have h2 : ∀ m' ∈ ns, ∃ a ∈ w++[m], ∃ b ∈ w++[m], a ||| b = m' := by
      intro m' hm'
      obtain ⟨a,ha,b,hb,e⟩ := hr m' (List.mem_cons_of_mem _ hm')
      exact ⟨a,by simp [ha],b,by simp [hb],e⟩
    obtain ⟨ps,hw,hl,hs⟩ := ih (w++[m]) h2
    refine ⟨op::ps,⟨hi,hj,by simpa using hw⟩,by simp [hl],?_⟩
    intro t ht
    change t ∈ run ps (applyOp op w)
    rw [es]
    exact hs t (by simpa [List.mem_append,List.mem_cons,or_assoc] using ht)

private theorem pairFromExtended {m : Nat} {w : List Nat} (nw : m ∉ w)
    (h : m ∈ w ++ w.flatMap (fun a => w.map (fun b => a ||| b))) :
    ∃ a ∈ w, ∃ b ∈ w, a ||| b = m := by
  rcases List.mem_append.mp h with old | pair
  · exact (nw old).elim
  · obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp pair
    exact ⟨a,ha,List.mem_map.mp hb⟩

private theorem supplyAll (M : Fin 8 → Fin 64) : ∃ p, Supplies p M := by
  classical
  let raw := Finset.univ.image (fun j => (M j).val)
  let s := raw.filter (fun m => m ≠ 0 ∧ m ≠ 63)
  let f := bitset s.toList
  have bounded (i) (h : i ∈ s) : i < 64 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    exact (M j).isLt
  have hcard : s.card ≤ 8 := calc
    _ ≤ raw.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_image_le
    _ = 8 := by decide
  have readF (i) (hi : i < 64) : f.getLsbD i = decide (i ∈ s) := by simp [f,bitsetRead _ _ hi]
  have small : f.cpop ≤ 8 := by
    rw [BitVec.le_def,popCard s bounded]; exact hcard
  have proper : f &&& 9223372036854775809 = 0 := by
    have bits : ∀ i : Fin 64, (9223372036854775809 : BitVec 64).getLsbD i.val =
        decide (i.val = 0 ∨ i.val = 63) := by decide
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and,readF i hi,bits ⟨i,hi⟩]
    by_cases h0 : i=0
    · subst i; simp [s]
    by_cases h63 : i=63
    · subst i; simp [s]
    simp [h0,h63]
  obtain ⟨d,hv,ha⟩ := properMaskCover f small proper
  let w := evalCore d.ops
  let ext := w ++ w.flatMap (fun a => w.map (fun b => a ||| b))
  simp only [valid,Bool.and_eq_true,List.all_eq_true,Bool.beq_eq_decide_eq,decide_eq_true_eq] at hv
  have wf : Wf 6 d.ops := by
    apply wfZip d.ops 0
    intro p hp
    simpa using hv.1.1.1 p hp
  have av : d.avail = bitset w := by simpa [w] using hv.1.1.2
  have re : d.reach = bitset ext := by simpa [ext,w] using hv.1.2
  let missing := s.filter (fun m => m ∉ w)
  have memS (m) (hm : m ∈ s) : f.getLsbD m = true := by simp [readF m (bounded m hm),hm]
  have reduce : (f &&& d.avail != 0) = true → missing.card < s.card := by
    intro h
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩
    intro eq
    have both : f &&& d.avail = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases hs : i ∈ s
      · have hm : i∈missing := eq ▸ hs
        have no := (Finset.mem_filter.mp hm).2
        simp [readF i hi,hs,av,bitsetRead _ _ hi,no]
      · simp [readF i hi,hs]
    simp [both] at h
  have miss_le : missing.card ≤ s.card := Finset.card_le_card (Finset.filter_subset _ _)
  have data : d.ops.length + missing.card ≤ 15 ∧
      (∀ m ∈ missing, m ∈ ext) := by
    by_cases mode0 : d.mode=0
    · have cert : f &&& ~~~d.reach = 0 ∧ (f.cpop ≤ 7 ∨ f &&& d.avail ≠ 0) := by
        simpa [accepts,mode0] using ha
      have len : d.ops.length ≤ 8 := by simpa [mode0] using hv.2
      constructor
      · rcases cert.2 with short|hit
        · have hc : s.card ≤ 7 := by
            rw [BitVec.le_def,popCard s bounded] at short; exact short
          omega
        · have lt := reduce (by simpa using hit); omega
      · intro m hm
        have hin := (Finset.mem_filter.mp hm).1
        have val := readSubset cert.1 (bounded m hin) (memS m hin)
        simpa [re,bitsetRead _ _ (bounded m hin)] using val
    · by_cases mode1 : d.mode=1
      · have eq : f &&& ~~~d.reach = 0 := by simpa [accepts,mode0,mode1] using ha
        have len : d.ops.length ≤ 7 := by simpa [mode0,mode1] using hv.2
        refine ⟨by omega,?_⟩
        intro m hm
        have hin := (Finset.mem_filter.mp hm).1
        have val := readSubset eq (bounded m hin) (memS m hin)
        simpa [re,bitsetRead _ _ (bounded m hin)] using val
      · have eq : f &&& ~~~d.avail = 0 := by simpa [accepts,mode0,mode1] using ha
        have len : d.ops.length ≤ 15 := by simpa [mode0,mode1] using hv.2
        have empty : missing = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro m hm
          obtain ⟨hin,notin⟩ := Finset.mem_filter.mp hm
          have val := readSubset eq (bounded m hin) (memS m hin)
          exact notin (by simpa [av,bitsetRead _ _ (bounded m hin)] using val)
        simpa [empty] using len
  have hr : ∀ m ∈ missing.toList, ∃ a ∈ w, ∃ b ∈ w, a ||| b = m := by
    intro m hm
    have hmiss : m ∈ missing := Finset.mem_toList.mp hm
    have hnot : m ∉ w := (Finset.mem_filter.mp hmiss).2
    exact pairFromExtended hnot (data.2 m hmiss)
  have wdef : w = run d.ops initial := rfl
  have wl : w.length = 6+d.ops.length := by rw [wdef,lenRun];rfl
  obtain ⟨ps,wp,lenp,stock⟩ := addMissing w missing.toList hr
  refine ⟨d.ops++ps,wfAppend d.ops ps 6 wf (wl ▸ wp),?_,?_⟩
  · simpa [lenp] using data.1
  · intro j nz nf
    have hin : (M j).val ∈ s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,by simp,rfl⟩,?_,?_⟩
      · intro e; exact nz (Fin.ext e)
      · intro e; exact nf (Fin.ext e)
    have e : run (d.ops ++ ps) initial = run ps w := by simp [run,wdef,List.foldl_append]
    rw [e]
    apply stock
    by_cases old : (M j).val ∈ w
    · simp [old]
    · have m : (M j).val ∈ missing := Finset.mem_filter.mpr ⟨hin,old⟩
      simp [m]

theorem sixProfiles (A : Fin 8 → Fin 8 → Bool)
    (h : (Finset.univ.image A).card ≤ 6 ∨ (Finset.univ.image (fun j i => A i j)).card ≤ 6) :
    RepSizeAtMost A 32 := sixProfileBoundOfSupply supplyAll A h

#print axioms sixProfiles
end OpenGoatSprint
