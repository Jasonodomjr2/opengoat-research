import InstanceData

namespace HalvingInstance

-- Check the graph data as an undirected simple graph, and check each step
-- of the deletion certificate before measuring the induced 3-core.
def vertexIds := List.range rows.size
def active (mask : Array Bool) (v : Nat) := mask[v]?.getD false
def neighbors (v : Nat) : List Nat := rows[v]?.getD []
def degree (mask : Array Bool) (v : Nat) :=
  ((neighbors v).filter (active mask)).length

def graphOK : Bool := vertexIds.all fun v =>
  let ns := neighbors v
  decide ns.Nodup && ns.all fun w =>
    w < rows.size && w != v && (neighbors w).contains v

def peel : Bool × Array Bool :=
  removed.foldl (fun (s : Bool × Array Bool) v =>
    (s.1 && active s.2 v && degree s.2 v ≤ 2, s.2.setIfInBounds v false))
    (true, Array.replicate rows.size true)

def full := Array.replicate rows.size true
def surviving (mask : Array Bool) := vertexIds.filter (active mask)

-- With all lists initially full, a single pin narrows the pivot and its
-- neighbors. Each such neighbor still has two colors, so propagation stops.
def maxNarrowed (mask : Array Bool) :=
  ((surviving mask).map (fun v => degree mask v + 1)).foldl max 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem instance_check :
    graphOK = true ∧ rows.size = 640 ∧ (rows.toList.map List.length).sum = 2952 ∧
    maxNarrowed full = 14 ∧ peel.1 = true ∧ (surviving peel.2).length = 525 ∧
    ((surviving peel.2).all fun v => degree peel.2 v ≥ 3) = true ∧
    maxNarrowed peel.2 = 13 := by native_decide

#print axioms HalvingInstance.instance_check
end HalvingInstance
