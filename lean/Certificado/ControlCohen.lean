import Certificado.Preparada

open Puente OAI.PartitionConsistency.ForcingQuotient
open Erdos1167.Certificate OAI.PartitionConsistency
namespace Control1167

theorem prepared_cohen {M : Type} [SetModel M] [Countable M]
    (hs : Formula.Realize SetModel.E (Fin.elim0 : Fin 0 → M) SC) :
    ∃ k : Ic M, Ic.omega M < k ∧ ∀ l, l < k → ∀ n : ℕ,
    ∃ c : Prepare.Schedule M, c.k = k ∧ c.low = l ∧ c.depth = n ∧
    ∃ (F : GenericFilter c.Low) (_ : Fact (Gen M F)), NoFold F k ∧ (target F k).Inacc ∧
      Ic.mk (Ext M F) (Prepare.Schedule.Site F) = (target F k).tower n ∧
    ∃ (H : GenericFilter (Cohen (target F k) (Prepare.Schedule.Site F)))
        (_ : Fact (Gen (Ext M F) H)),
    NoFold H (target F k) ∧ (target H (target F k)).Inacc ∧
    ∀ j : ℕ, PartialSC (target H (target F k)) ((target H (target F k)).beth.tower j) := by
  obtain ⟨K,h⟩ := (Internal.sc_iff _).mp hs
  have g := internal_super h
  refine ⟨_,g.uncountable,fun l lt n => ?_⟩
  let c : Prepare.Schedule M := ⟨_,g.inacc,l,lt,n⟩
  obtain ⟨F,hF,v,a,w⟩ := Prepare.Schedule.prepared (c := c) g
  exact ⟨c,rfl,rfl,rfl,F,hF,v,a,Prepare.Schedule.site_size F,w⟩

#check @prepared_cohen
#print axioms prepared_cohen
#print axioms Puente.Prepare.Schedule.prepared
#print axioms Puente.Prepare.Schedule.Factor.sufficient
#print axioms Puente.Prepare.Schedule.Factor.normal
#print axioms Puente.Prepare.Schedule.Projects.upper_gen
#print axioms Puente.Prepare.Schedule.Projects.high
#print axioms Puente.Prepare.Schedule.represent
#print axioms Puente.Prepare.Schedule.complete_eval
end Control1167
