import Advance46
import ExtendA02169To21601
import ExtendG01552To52666
namespace Packing46.KernelContinuation
open CaseA.Reciprocal CaseB.Core CaseB.Core.Direct
set_option maxRecDepth 350000
set_option maxHeartbeats 1900000000
set_option format.width 200
theorem maximum_46_kernel
    : IsGreatest {n | HasBlocks 46 n} 45 :=
  Advance.remaining ExtendA02169To21601_ok
    (fun i lo _ => ExtendG01552To52666_ok i lo i.isLt)
#check maximum_46_kernel
#print axioms maximum_46_kernel
end Packing46.KernelContinuation
