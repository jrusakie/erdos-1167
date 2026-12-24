import Erdos1167.Cases
import Erdos1167.SquareCase
import Erdos1167.StepUpA
import Erdos1167.StepUpB
import Erdos1167.StepSimple

/-!
# The positive side: the statement of problem 1167 follows from GCH and Jensen's square

In particular it holds in Gödel's constructible universe `L`, by the theorems of Gödel (`L` satisfies GCH) and Jensen (`L` satisfies `□_κ` for all `κ`).
-/

open Cardinal
universe u
namespace Erdos1167

/-- **The positive side.** GCH, together with `□_κ` for all singular cardinals `κ`, implies the statement of problem 1167. -/
theorem statement_of_gch_of_square (hG : GCH.{u}) (hsq : ∀ κ : Cardinal.{u}, Singular κ → Square κ) : Statement.{u} :=
  statement_of_facts hG k1big k1fin k1three k1two k2 k3 k3' k5 k6 k7
    fun κ τ hκ hτ hcf _ hJ => not_arrow_of_square hκ hτ hcf (hG τ hτ.1) (hsq κ hκ) hJ

end Erdos1167
