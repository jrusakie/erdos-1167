import Enlace.Positiva

/-! Independent spelling of the theories, including free variables,
without the abbreviations of the construction. -/
namespace Control1167
open OAI.PartitionConsistency

theorem positive :
    (∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} : Theory).at n) Formula.bot) →
    ∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Erdos1167.FO.Q} : Theory).at n)
      Formula.bot :=
  Erdos1167.Certificate.positive_relative_consistency

theorem nonrefutation :
    (∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} : Theory).at n) Formula.bot) →
      ¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) (Formula.imp Erdos1167.FO.Q Formula.bot) :=
  Erdos1167.Certificate.positive_nonrefutability

#check @Erdos1167.Certificate.positive_relative_consistency
#check @Erdos1167.Certificate.positive_nonrefutability
#print axioms Erdos1167.Certificate.positive_consistency
#print axioms Erdos1167.Certificate.positive_relative_consistency
#print axioms Erdos1167.Certificate.positive_nonrefutability
#print axioms Control1167.positive
#print axioms Control1167.nonrefutation
end Control1167
