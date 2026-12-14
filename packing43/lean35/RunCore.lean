import Std

/- Jasonodomjr2 with ChatGPT. Finite search on six coordinates. -/
namespace Packing43.Run

abbrev T := Fin 6 → Fin 6
abbrev Pair := T × Nat

@[inline] def key (w : T) : Nat :=
  (((((w 0).val * 6 + (w 1).val) * 6 + (w 2).val) * 6 + (w 3).val) * 6 + (w 4).val) * 6 + (w 5).val

@[inline] def agr (w v : T) : Nat :=
  (if w 0 = v 0 then 1 else 0) +
  (if w 1 = v 1 then 1 else 0) +
  (if w 2 = v 2 then 1 else 0) +
  (if w 3 = v 3 then 1 else 0) +
  (if w 4 = v 4 then 1 else 0) +
  (if w 5 = v 5 then 1 else 0)

def vals : List (Fin 6) := [0,1,2,3,4,5]
def tuple (a b c d e f : Fin 6) : T :=
  fun i => match i.val with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f
def allRows : List T := vals.flatMap fun a => vals.flatMap fun b =>
  vals.flatMap fun c => vals.flatMap fun d => vals.flatMap fun e =>
    vals.map (fun f => tuple a b c d e f)
def perms : List T := allRows.filter fun w =>
  vals.all fun i => vals.all fun j => w i != w j || i == j
def extras : List T := allRows.filter fun w =>
  (vals.filter (fun i => w i == 0)).length == 2 &&
  vals.all fun i => vals.all fun j => w i != w j || i == j || w i == 0
end Packing43.Run
