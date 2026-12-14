import MixedRows

/- Jasonodomjr2 with ChatGPT. Representatives of disjoint grid row families. -/
namespace Packing43.Mixed
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

def m200_0 : List TRow := [r120,r267]
def m200_1 : List TRow := [r120,r271]
def m200_2 : List TRow := [r120,r273]
def m200_3 : List TRow := [r120,r295]
def m200_4 : List TRow := [r120,r297]
def m200_5 : List TRow := [r120,r301]
def m200_6 : List TRow := [r120,r303]
def m200_7 : List TRow := [r120,r305]
def stage200 : Array (List TRow) := #[
  m200_0,m200_1,m200_2,m200_3,m200_4,m200_5,m200_6,m200_7]
end Packing43.Mixed
