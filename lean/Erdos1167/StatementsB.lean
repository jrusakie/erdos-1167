import Erdos1167.Stepping

/-! Target statements for Theorem B (work file with `sorry`; the proofs go to `Cases.lean`, `SquareCase.lean`, `StepUpA.lean`,
`StepUpB.lean`, `StepSimple.lean`). -/

open Cardinal Set
universe u
namespace Erdos1167

/-! ### `Cases.lean` (sections 2 and 4 of `positive.md`) -/

theorem statement_of_facts (hG : GCH.{u}) (h1 : K1big.{u}) (h1f : K1fin.{u}) (h13 : K1three.{u}) (h12 : K1two.{u})
    (h2 : K2.{u}) (h3 : K3.{u}) (h3' : K3'.{u}) (h5 : K5.{u}) (h6 : K6.{u}) (h7 : K7.{u}) (hH : HypH.{u}) :
    Statement.{u} := by
  sorry

/-! ### `SquareCase.lean` (section 3 of `positive.md`) -/

theorem not_arrow_of_square {κ τ : Cardinal.{u}} (hκ : Singular κ) (hτ : Singular τ) (hcf : κ.ord.cof = Order.succ τ)
    (h2 : 2 ^ τ = Order.succ τ) (hsq : Square κ) {J : Type u} (hJ : #J = τ.ord.cof) :
    ¬ Arrow (Order.succ κ) 3 (tg (J := J) κ 4) := by
  sorry

/-! ### `StepUpA.lean` (EHMR84, Lemma 24.1: condition a), relations (4) and (6)) -/

theorem k1two : K1two.{u} := by sorry
theorem k2 : K2.{u} := by sorry
theorem k5 : K5.{u} := by sorry

/-! ### `StepUpB.lean` (EHMR84, Lemma 24.1: conditions b)–e), relation (3)) -/

theorem k1big : K1big.{u} := by sorry
theorem k1fin : K1fin.{u} := by sorry
theorem k1three : K1three.{u} := by sorry
theorem k6 : K6.{u} := by sorry

/-! ### `StepSimple.lean` (EHMR84, Corollary 25.7, relation (11) on p. 142, Corollary 19.8, Theorem 25.1) -/

theorem k3 : K3.{u} := by sorry
theorem k3' : K3'.{u} := by sorry
theorem k7 : K7.{u} := by sorry

end Erdos1167
