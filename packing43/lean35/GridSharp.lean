import GridFinal
import GridExamples

/- Jasonodomjr2 with ChatGPT. The abstract grid bounds are tight.
   This concerns the chart constraints after selecting a distinguished
   class, independently of realizability as a packing. -/
namespace Packing43.Mixed.Examples

theorem maximum : IsGreatest {n : ℕ | attainable n} 17 :=
  sharp (fun _ _ sz seed => noMixed sz seed)

end Packing43.Mixed.Examples
#print axioms Packing43.Mixed.Examples.maximum
