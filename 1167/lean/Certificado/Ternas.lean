import Certificado.Cuadruplas

/-! The complete internal stepping-up implication for triples. -/
namespace Puente.Partition
open StdTypes
noncomputable section

theorem step_three {M : Type} [SetModel M] [Founded M] (ch : CHolds M) : Step M 3 := by
  intro l hi Γ _ _ _ k dk low bad
  rcases finite_or_infinite Γ with fin|inf
  · by_cases big : ∃ i, l < k i
    · obtain ⟨i,h⟩ := big
      exact oversized (by decide : 2 ≤ 3) hi low i h
    push Not at big
    by_cases h : ∃ a, Ic.omega M ≤ k a
    · obtain ⟨a,ha⟩ := h
      by_cases other : ∃ b, b ≠ a ∧ Ic.omega M ≤ k b
      · obtain ⟨b,ne,hb⟩ := other
        exact cond_c (by decide : 3 ≤ 3) hi low a b ne.symm ha hb bad
      push Not at other
      rcases Ic.dichotomy ha with r|s
      · exact cond_b (by decide : 3 ≤ 3) hi low a r bad
      rcases (big a).eq_or_lt with e|lt
      · subst l
        exact k7 ch s a le_rfl low
      · exact (edm ch ha a le_rfl other
          (triple_reduce ch s.gt (finite_lt.trans_le ha) lt bad)).elim
    · push Not at h
      exact (not_finite_iff_infinite.mpr (finite_targets hi h bad) fin).elim
  · exact step_three_many hi low dk bad

theorem step_above_pairs {M : Type} [SetModel M] [Founded M] (ch : CHolds M)
    (r : ℕ) (hr : 3 ≤ r) : Step M r := by
  rcases hr.eq_or_lt with rfl|lt
  · exact step_three ch
  · exact step_high M r lt

end
end Puente.Partition
