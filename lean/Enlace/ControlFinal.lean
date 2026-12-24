import Enlace.Conclusion
import Enlace.ControlPositivo

/-! Explicit consumers. No abbreviated theories or consistency
predicates. Even the negation is spelt out in the base language. -/
namespace Control1167
open OAI.PartitionConsistency

theorem negative :
    (∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Erdos1167.Certificate.SC} :
      Theory).at n) Formula.bot) →
    ∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪
      {Formula.imp Erdos1167.FO.Q Formula.bot} : Theory).at n) Formula.bot :=
  Erdos1167.Certificate.negative_relative_consistency

theorem joint :
    (∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Erdos1167.Certificate.SC} :
      Theory).at n) Formula.bot) →
    (∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Erdos1167.FO.Q} : Theory).at n)
      Formula.bot) ∧
    (∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪
      {Formula.imp Erdos1167.FO.Q Formula.bot} : Theory).at n) Formula.bot) :=
  Erdos1167.Certificate.joint_relative_consistency

theorem independence :
    (∀ n, ¬ Derives ((SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Erdos1167.Certificate.SC} :
      Theory).at n) Formula.bot) →
    (¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) Erdos1167.FO.Q) ∧
    (¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) (Formula.imp Erdos1167.FO.Q Formula.bot)) :=
  Erdos1167.Certificate.independence_of_zfc

#check @Erdos1167.Certificate.positive_relative_consistency
#check @Erdos1167.Certificate.negative_relative_consistency
#check @Erdos1167.Certificate.joint_relative_consistency
#check @Erdos1167.Certificate.independence_of_zfc
#check @Erdos1167.Certificate.positive_nonrefutability
#print axioms Erdos1167.Certificate.positive_relative_consistency
#print axioms Erdos1167.Certificate.negative_relative_consistency
#print axioms Erdos1167.Certificate.joint_relative_consistency
#print axioms Erdos1167.Certificate.independence_of_zfc
#print axioms Erdos1167.Certificate.positive_nonrefutability
#print axioms Control1167.positive
#print axioms Control1167.negative
#print axioms Control1167.joint
#print axioms Control1167.independence
#print axioms Control1167.nonrefutation
end Control1167
