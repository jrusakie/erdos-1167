import ForcingToolkit.Sentence

/-!
# Problem 1167 as a sentence of first-order set theory

The syntax (`Formula`: only `∈` and `=`), the calculus `Derives` and the axioms `ZF`, `AC` are those of `openai/math`, `lean/OAI/SetTheory/PartitionConsistency`
(Apache License 2.0). A quantifier binds the last variable: in a formula of arity `n` the free variables are `0, …, n - 1`, and the variable of a quantifier is `n`.

`Q` says: for every `r ∈ ω` with two different members, every infinite set `L`, every set `Γ` with two different members, and every family of sets `T_i`, `i ∈ Γ`, that have at
least `r + 1` elements: if `P(L) → (T_i + 1)^{r+1}_{i ∈ Γ}`, then `L → (T_i)^r_{i ∈ Γ}`. Here the source and the targets are sets instead of cardinals.
`FirstOrder/Reading.lean` proves that `Q`, read in the universe of sets, is the statement `erdos_1167` of Formal Conjectures.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage Formula
open Erdos1176.Sent (bAll bEx isOmega injects ZFC)

namespace Erdos1167.FO

/-- `a` has two different members. -/
def two {n} (a : Fin n) : Formula n := rename ![a] (bEx 0 (bEx 0 (Formula.equal 1 2).neg) : Formula 1)

/-- `a` is the set of all subsets of `L`. -/
def isPow {n} (a L : Fin n) : Formula n := rename ![a, L] (.all ((Formula.mem 2 0).iff (subset 2 1)) : Formula 2)

/-- There is a bijection from `k` to `s`. -/
def size {n} (k s : Fin n) : Formula n :=
  rename ![k, s] (.ex ((injection 2 0 1).conj (bAll 1 (bEx 0 (edge 2 4 3)))) : Formula 2)

/-- `F` colours the subsets of `X` with `k` elements: to each of them it assigns exactly one `i`, and `i ∈ Γ`. -/
def colouring {n} (F X k Γ : Fin n) : Formula n :=
  rename ![F, X, k, Γ] (.all (((subset 4 1).conj (size 2 4)).imp (bEx 3 (.all ((edge 0 4 6).iff (Formula.equal 6 5))))) : Formula 4)

/-- All subsets of `Y` with `k` elements have the colour `i`. -/
def homog {n} (F Y k i : Fin n) : Formula n :=
  rename ![F, Y, k, i] (.all (((subset 4 1).conj (size 2 4)).imp (edge 0 4 3)) : Formula 4)

/-- There is an injection from `T` into `Y` that is not onto: `|T| + 1 ≤ |Y|`. -/
def injects1 {n} (T Y : Fin n) : Formula n :=
  rename ![T, Y] (.ex ((injection 2 0 1).conj (bEx 1 (bAll 0 (edge 2 4 3).neg))) : Formula 2)

/-- `X → (T_i)^k_{i ∈ Γ}`, where `T` is a function with domain `Γ`: for every colouring `F` there are `i ∈ Γ` and `Y ⊆ X` with `|T_i| ≤ |Y|`, all of whose subsets
with `k` elements have the colour `i`. Variables: `0 = X`, `1 = k`, `2 = Γ`, `3 = T`; then `4 = F`, `5 = i`, `6 = T_i`, `7 = Y`. -/
def arrow {n} (X k Γ T : Fin n) : Formula n :=
  rename ![X, k, Γ, T] (.all ((colouring 4 0 1 2).imp (bEx 2 (.ex ((edge 3 5 6).conj (.ex ((subset 7 0).conj ((injects 6 7).conj (homog 4 7 1 5)))))))) : Formula 4)

/-- `X → (T_i + 1)^k_{i ∈ Γ}`: the same with `|T_i| + 1 ≤ |Y|`. -/
def arrow1 {n} (X k Γ T : Fin n) : Formula n :=
  rename ![X, k, Γ, T] (.all ((colouring 4 0 1 2).imp (bEx 2 (.ex ((edge 3 5 6).conj (.ex ((subset 7 0).conj ((injects1 6 7).conj (homog 4 7 1 5)))))))) : Formula 4)

/-- **Problem 1167.** Variables: `0 = ω`, `1 = r`, `2 = r + 1`, `3 = L`, `4 = Γ`, `5 = T`, `6 = P(L)`; in the condition on `T`: `6 = i`, `7 = T_i`. -/
def Q : Sentence :=
  .all ((isOmega 0).imp (bAll 0 ((two 1).imp (.all ((successor 2 1).imp (.all ((injects 0 3).imp (.all ((two 4).imp (.all ((functionOn 5 4).imp
    ((Formula.all (.all ((edge 5 6 7).imp (injects 2 7)))).imp (.all ((isPow 6 3).imp ((arrow1 6 2 4 5).imp (arrow 3 1 4 5))))))))))))))))

end Erdos1167.FO
