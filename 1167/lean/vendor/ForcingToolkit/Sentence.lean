import OAI.SetTheory.PartitionConsistency.Logic.GroundModels

/-!
# ZFC, bounded quantifiers, `ω`, injections, as formulas of first-order set theory

The syntax (`Formula`: `∈` and `=` only), the calculus `Derives` and the axioms `ZF`, `AC` are those of
`openai/math`, `lean/OAI/SetTheory/PartitionConsistency` (Apache 2.0). A quantifier binds the last variable.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage Formula

namespace Erdos1176.Sent

/-- ZFC. -/
def ZFC : Theory := ZF ∪ {AC}

/-- `∀ x ∈ a, φ`. -/
def bAll {n} (a : Fin n) (φ : Formula (n + 1)) : Formula n :=
  .all ((Formula.mem (Fin.last n) a.castSucc).imp φ)

/-- `∃ x ∈ a, φ`. -/
def bEx {n} (a : Fin n) (φ : Formula (n + 1)) : Formula n :=
  .ex ((Formula.mem (Fin.last n) a.castSucc).conj φ)

/-- `z` contains `∅` and is closed under successor. -/
def inductive' {n} (z : Fin n) : Formula n :=
  rename ![z] ((bEx 0 (empty 1)).conj (bAll 0 (bEx 0 (successor 2 1))) : Formula 1)

/-- `w = ω`, the least inductive set. -/
def isOmega {n} (w : Fin n) : Formula n :=
  rename ![w] ((inductive' 0).conj (.all ((inductive' 1).imp (subset 0 1))) : Formula 1)

/-- There is an injection from `a` into `b`. -/
def injects {n} (a b : Fin n) : Formula n := rename ![a, b] (.ex (injection 2 0 1) : Formula 2)

/-! ## Reading the formulas in `ZFSet` -/

section read
universe u
open ZFUniverse
variable {n : ℕ} (v : Fin n → ZFSet.{u})

@[simp] theorem realize_bAll (a : Fin n) (φ : Formula (n + 1)) :
    Realize E.{u} v (bAll a φ) ↔ ∀ x ∈ v a, Realize E.{u} (Fin.snoc v x) φ := by
  simp [bAll, Realize, E]

@[simp] theorem realize_bEx (a : Fin n) (φ : Formula (n + 1)) :
    Realize E.{u} v (bEx a φ) ↔ ∃ x ∈ v a, Realize E.{u} (Fin.snoc v x) φ := by
  simp [bEx, Realize, E]

end read

end Erdos1176.Sent
