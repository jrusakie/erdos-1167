import Enlace.Positiva
import Certificado.Negativa

/-! The two syntactic consistency extensions and non-derivability
statements for the original first-order sentence. -/
namespace Erdos1167.Certificate
open OAI.PartitionConsistency

theorem joint_relative_consistency :
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {SC}) →
      Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Erdos1167.FO.Q}) ∧
      Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Erdos1167.FO.Q.neg}) := by
  intro h
  exact ⟨positive_relative_consistency (weaken_consistency Set.subset_union_left h),
    negative_relative_consistency h⟩

theorem independence_of_zfc :
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {SC}) →
      (¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) Erdos1167.FO.Q) ∧
      (¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) Erdos1167.FO.Q.neg) := by
  intro h
  obtain ⟨a,b⟩ := joint_relative_consistency h
  exact assemble a b

end Erdos1167.Certificate
