import Terminal24
import SeedSix24Big

/- Jasonodomjr2 with ChatGPT.
   Excluding a triple of mutually deranged neighbors caps the class
   through the selected row at three. Otherwise use the matching price. -/
namespace Packing43.Seeds

def tripleExists (V : List Tail) : Bool :=
  V.any fun a => V.any fun b => noAgreement a b &&
    V.any fun c => noAgreement a c && noAgreement b c

def price13 (U : List Tail) (w : Tail) : ℕ :=
  let V := U.filter (noAgreement w)
  if tripleExists V then pairPrice U w else V.length - 2

def terminalOK13 (U : List Tail) : Bool :=
  U.length == 18 && decide (26 < (U.map (price13 U)).sum)

end Packing43.Seeds
