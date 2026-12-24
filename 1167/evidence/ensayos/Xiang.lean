import Erdos623.Syntax
import Erdos623.Forcing.ZFC
import Erdos623.Constructible.Condensation
import Erdos623.Prikry.NormalMeasure

/- Test the exact semantic rather than syntactic strength of the interface. -/
set_option autoImplicit false
set_option pp.universes true
universe u
open FirstOrder FirstOrder.Language Erdos623
open scoped FirstOrder
open Erdos623.L_ZFC

namespace Compare436
#check @Erdos623.L_ZFC.exists_countable_model_of_consistent
#print axioms Erdos623.L_ZFC.exists_countable_model_of_consistent
#check @Erdos623.L_ZFC.consistent_of_model
#print axioms Erdos623.L_ZFC.consistent_of_model
#check @Erdos623.L_ZFC.models_iff_not_consistent
#print axioms Erdos623.L_ZFC.models_iff_not_consistent
#check @Erdos623.Constructible.LModel_models_ZFC
#print axioms Erdos623.Constructible.LModel_models_ZFC
#check @Erdos623.Constructible.condensation_L
#print axioms Erdos623.Constructible.condensation_L
#check @Erdos623.Forcing.forcingExt_models_ZFC
#print axioms Erdos623.Forcing.forcingExt_models_ZFC
#check @Erdos623.Prikry.measurable_isStronglyInaccessible
#print axioms Erdos623.Prikry.measurable_isStronglyInaccessible
#check @Erdos623.Prikry.exists_normal_ultrafilter
#print axioms Erdos623.Prikry.exists_normal_ultrafilter

theorem smallModels {T : L_ZFC.Theory} (h : ZFC ⊆ T) :
    Erdos623.L_ZFC.Consistent T ↔
    ∃ (M : Type) (_ : L_ZFC.Structure M), Nonempty M ∧ Countable M ∧ M ⊨ T := by
  refine ⟨exists_countable_model_of_consistent h, ?_⟩
  rintro ⟨M, s, ne, _, t⟩
  exact consistent_of_model T M

theorem measureFragment {M : Type u} [L_ZFC.Structure M] [M ⊨ ZFC] {κ : M}
    (hm : Erdos623.Model.IsMeasurableM κ) :
    Erdos623.Prikry.IsStronglyInaccessibleM κ ∧
    ∃ U : M, Erdos623.Prikry.IsNormalUltrafilterM κ U :=
  ⟨Erdos623.Prikry.measurable_isStronglyInaccessible hm,
   Erdos623.Prikry.exists_normal_ultrafilter hm⟩

#check @smallModels
#print axioms smallModels
#check @measureFragment
#print axioms measureFragment

end Compare436
