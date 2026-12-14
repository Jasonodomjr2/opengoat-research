import RunCore

/- Jasonodomjr2 with ChatGPT. A sequence of consecutively numbered
   label classes, with increasing keys inside each class. -/
namespace Packing43.Run

def Tagged (g : T → Fin 6) (k : Nat) : List (List T) → Prop
  | [] => True
  | l :: ls => (∀ w ∈ l, (g w).val = k) ∧ Tagged g (k+1) ls

def Sorted (R : List (List T)) : Prop :=
  ∀ l ∈ R, l.Pairwise fun a b => key a < key b

end Packing43.Run
