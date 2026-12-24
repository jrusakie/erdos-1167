import Fragmento.Potencias

/-!
Comparison of the three internal cardinals across both steps.
No use of GCH and no claim that the current beth function agrees
with the old one.
-/
namespace Puente.Bounded
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M X : Type} [SetModel M] [Countable M] [Cod M X] [Small M X] {k : Ic M}

theorem interval (H : GenericFilter (Cohen k X)) [Fact (Gen M H)]
    [Countable (Ext M H)] {χ : Ic (Ext M H)} (c : Mag.Sequence (target H k) χ)
    (G : GenericFilter c.Forcing) [Fact (Gen (Ext M H) G)] (a : k.Inacc)
    {d : ℕ} (u : 1 ≤ d) (s : Ic.mk M X = k.tower d) :
    let l := target G (target H k)
    next l d ≤ l.exp ∧
    l.exp = Ic.mk (Ext (Ext M H) G) (Ck (Ext M H) G (Ck M H (Cohen.SiteSet k d))) := by
  have e : (target H k).exp = target H (k.tower d) := by
    obtain ⟨n,t⟩ : ∃ n, d = n+1 := ⟨d-1,by omega⟩
    rw [t,Ic.tower_succ] at s ⊢
    exact cohen_power a (k.tower_ge _) s H
  dsimp only
  rw [mag_power c G,e]
  refine ⟨?_,?_⟩
  · rw [c.chain.successors G c.a.inf, (Chain.cohen a).successors H a.inf]
    exact target_mono G (target_mono H (next_le _ _))
  have eq := Ic.mk_V (target H (k.tower d))
  exact le_antisymm (lift_le G eq.le) (lift_le G eq.ge)

omit [Countable M] in
theorem large_gap (k : Ic M) {d : ℕ} (i : 2 ≤ d) : k.succ < next k d := by
  have h : Monotone (next k) :=
    monotone_nat_of_le_succ (fun i => (Ic.lt_succ (next k i)).le)
  exact lt_of_lt_of_le (Ic.lt_succ k.succ) (h i)

end
end Puente.Bounded
