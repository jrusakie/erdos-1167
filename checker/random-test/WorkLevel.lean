import Lean4Lean.Level
open Lean Lean.Level

def evalL (ρ : Name → Nat) : Level → Nat
  | .zero => 0 | .succ l => evalL ρ l + 1
  | .max a b => Nat.max (evalL ρ a) (evalL ρ b)
  | .imax a b => let v := evalL ρ b; if v = 0 then 0 else Nat.max (evalL ρ a) v
  | .param n => ρ n | .mvar _ => 0

def names : Array Name := #[`u, `v, `w]
partial def gen (d : Nat) : IO Level := do
  let k ← IO.rand 0 (if d = 0 then 3 else 9)
  match k with
  | 0 => return .zero
  | 1 => return .param `u | 2 => return .param `v | 3 => return .param `w
  | 4 | 5 => return .succ (← gen (d-1))
  | 6 | 7 => return .max (← gen (d-1)) (← gen (d-1))
  | _ => return .imax (← gen (d-1)) (← gen (d-1))

def asg : List (Name → Nat) := Id.run do
  let mut r := []
  for a in [0,1,2,3,5] do for b in [0,1,2,3,5] do for c in [0,1,2,4] do
    r := (fun n => if n == `u then a else if n == `v then b else c) :: r
  return r

def main : IO Unit := do
  let mut acc := 0; let mut accg := 0; let mut bad := 0; let mut inc := 0
  for i in [0:400000] do
    let d ← IO.rand 1 4
    let a ← gen d; let b ← gen d
    let all (p : (Name → Nat) → Bool) : Bool := asg.all p
    let e := all fun ρ => evalL ρ a == evalL ρ b
    if Level.isEquiv a b || Level.isEquiv' a b then
      acc := acc + 1
      if !e then bad := bad + 1; IO.println s!"UNSOUND isEquiv {a} {b}"
    else if e then inc := inc + 1
    if Level.geq a b || Level.geq' a b then
      accg := accg + 1
      if !(all fun ρ => evalL ρ a ≥ evalL ρ b) then bad := bad + 1; IO.println s!"UNSOUND geq {a} {b}"
    let chk (n : String) (x : Level) (f : (Name → Nat) → Nat) : IO Nat := do
      if all fun ρ => evalL ρ x == f ρ then return 0 else IO.println s!"UNSOUND {n} {a} {b}"; return 1
    bad := bad + (← chk "mkMax'" (mkLevelMax' a b) fun ρ => evalL ρ (.max a b))
    bad := bad + (← chk "mkIMax'" (mkLevelIMax' a b) fun ρ => evalL ρ (.imax a b))
    bad := bad + (← chk "normalize" a.normalize fun ρ => evalL ρ a)
    bad := bad + (← chk "subst" (b.instantiateParams [`u] [a]) fun ρ => evalL (fun n => if n == `u then evalL ρ a else ρ n) b)
    if a.isNeverZero && !(all fun ρ => evalL ρ a > 0) then bad := bad+1; IO.println "neverzero"
    if a.isAlwaysZero && !(all fun ρ => evalL ρ a = 0) then bad := bad+1; IO.println "alwayszero"
  IO.println s!"equiv accepted {acc}, geq accepted {accg}, incomplete equiv {inc}, bad {bad}"
