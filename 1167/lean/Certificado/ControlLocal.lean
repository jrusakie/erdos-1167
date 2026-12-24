import Certificado.Preservacion

open Puente OAI.PartitionConsistency.ForcingQuotient
open Erdos1167.Certificate OAI.PartitionConsistency
namespace Control1167

theorem internal_preparation {M : Type} [SetModel M] [Countable M]
    (hs : Formula.Realize SetModel.E (Fin.elim0 : Fin 0 → M) SC) :
    ∃ k : Ic M, Ic.omega M < k ∧ ∀ l, l < k → ∀ n : ℕ,
    ∃ c : Prepare.Schedule M, c.k = k ∧ c.low = l ∧ c.depth = n ∧
    ∀ (G : GenericFilter c.Cond) [Fact (Gen M G)],
      (target G k).Inacc ∧ ∀ j : ℕ, PartialSC (target G k) ((target G k).tower j) := by
  obtain ⟨K,h⟩ := (Internal.sc_iff _).mp hs
  have g := internal_super h
  refine ⟨_,g.uncountable,fun l lt n => ?_⟩
  let c : Prepare.Schedule M := ⟨_,g.inacc,l,lt,n⟩
  exact ⟨c,rfl,rfl,rfl,fun G _ =>
    ⟨Prepare.Schedule.critical G g,Prepare.Schedule.local_sc G g⟩⟩

#check @internal_preparation
#print axioms internal_preparation
#print axioms Puente.Prepare.Schedule.local_sc
#print axioms Puente.Prepare.Schedule.two_powers
#print axioms Puente.Action.normal
#print axioms Puente.Prepare.Schedule.Base.action
#print axioms Puente.Prepare.Schedule.Base.master_exists
#print axioms Puente.Sky.power
end Control1167
