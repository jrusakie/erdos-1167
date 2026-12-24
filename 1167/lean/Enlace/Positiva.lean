import Enlace.Nucleo
import Certificado.Caminatas
import Certificado.Logica

/-!
The positive certificate. The premise of the relative statement is
redundant in Lean's metatheory. We construct a model of the positive
extension from a proved well-founded ground model. There is no
extraction of well-foundedness from syntactic consistency here.
-/
namespace Erdos1167.Certificate
open OAI.PartitionConsistency

theorem positive_consistency :
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Erdos1167.FO.Q}) := by
  apply Puente.Enlace.positive_of_nsu
  intro M m founded ch sq
  exact Puente.Walk.nsu ch (fun k s => sq k s.inf)

theorem positive_relative_consistency :
    Consistent (SetLanguage.ZF ∪ {SetLanguage.AC}) →
      Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Erdos1167.FO.Q}) :=
  fun _ => positive_consistency

theorem positive_nonrefutability :
    Consistent (SetLanguage.ZF ∪ {SetLanguage.AC}) →
      ¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) Erdos1167.FO.Q.neg :=
  fun h d => closed_consistency (positive_relative_consistency h) (add_true_of_refutation d)

end Erdos1167.Certificate
