import PaperLib.SetTheory.FineStructureDeterminacy.JensenGCH
import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquare
import PaperLib.SetTheory.IteratedProperForcing.Supercompact
import PaperLib.SetTheory.IteratedProperForcing.ModelSupercompact
import PaperLib.SetTheory.IteratedProperForcing.ModelForcing.Supercompact
import PaperLib.SetTheory.IteratedProperForcing.ModelLaver
import PaperLib.SetTheory.IteratedProperForcing.ModelEmbedding
import PaperLib.SetTheory.IteratedProperForcing.ModelMeasure
import PaperLib.SetTheory.IteratedProperForcing.ModelUltrapower
import PaperLib.SetTheory.IteratedProperForcing.ModelFactor
import PaperLib.SetTheory.IteratedProperForcing.ModelZFC
import PaperLib.SetTheory.IteratedProperForcing.CohenForcing

/- Native consumers of the pinned 4.37 interfaces. Diagnostic only. -/
set_option autoImplicit false
set_option pp.universes true
universe u
open Cardinal ZFSet
namespace Compare437
#check @ZFSet.hasSquare_of_constructibleClass_eq_univ_aux
#print axioms ZFSet.hasSquare_of_constructibleClass_eq_univ_aux
#check @ZFSet.satisfiesGCH_constructibleClass_aux
#print axioms ZFSet.satisfiesGCH_constructibleClass_aux
#check @ZFClass.satisfiesGCH_iff
#print axioms ZFClass.satisfiesGCH_iff
#check @Cardinal.isLambdaSupercompact_iff
#print axioms Cardinal.isLambdaSupercompact_iff
#check @Cardinal.isSupercompact_iff
#print axioms Cardinal.isSupercompact_iff
#check @Cardinal.IsSupercompact.isInaccessible
#print axioms Cardinal.IsSupercompact.isInaccessible
#check @ZFClass.isLambdaSupercompactEmbedding_iff
#print axioms ZFClass.isLambdaSupercompactEmbedding_iff
#check @ZFClass.isModelSupercompact_univ_iff
#print axioms ZFClass.isModelSupercompact_univ_iff
#check @ZFClass.IsZFModel.isInnerModelRegularCardinal_of_isModelSupercompact
#print axioms ZFClass.IsZFModel.isInnerModelRegularCardinal_of_isModelSupercompact
#check @ZFClass.IsZFCModel.modelCard_powersetM_lt_of_isModelSupercompact
#print axioms ZFClass.IsZFCModel.modelCard_powersetM_lt_of_isModelSupercompact
#check @ZFClass.IsZFCModel.exists_laver_function
#print axioms ZFClass.IsZFCModel.exists_laver_function
#check @ZFClass.IsSupercompactMeasure.project
#print axioms ZFClass.IsSupercompactMeasure.project
#check @PaperLib.SetTheory.exists_ultCollapse
#print axioms PaperLib.SetTheory.exists_ultCollapse
#check @PaperLib.SetTheory.UltCollapse.mem_N_of_trcl_card_le
#print axioms PaperLib.SetTheory.UltCollapse.mem_N_of_trcl_card_le
#check @PaperLib.SetTheory.UltCollapse.factorMap_jApp
#print axioms PaperLib.SetTheory.UltCollapse.factorMap_jApp
#check @ZFClass.IsZFModel.zfImage_mem
#print axioms ZFClass.IsZFModel.zfImage_mem
#check @ZFClass.forces_formula_truth_iff
#print axioms ZFClass.forces_formula_truth_iff

-- This conclusion still depends on the ambient V = L.
theorem square {κ : Cardinal.{u}} (hinf : ℵ₀ ≤ κ)
    (hVL : constructibleClass.{u} = Set.univ) : Cardinal.HasSquare κ :=
  hasSquare_of_constructibleClass_eq_univ_aux hVL hinf

-- Both the power set and the successor are internal here.
theorem powers {α : Ordinal.{u}} (hi : Ordinal.omega0 ≤ α)
    (hc : constructibleClass.IsInnerModelCardinal α) :
    ∃ f ∈ constructibleClass, ZFSet.IsZFBijection
      (α.toZFSet.powerset.sep (· ∈ constructibleClass))
      (constructibleClass.innerModelOrdSucc α).toZFSet f :=
  satisfiesGCH_constructibleClass_aux α hi hc

theorem measure {κ lam : Cardinal.{u}}
    (hs : ZFClass.IsModelSupercompact (Set.univ : ZFClass.{u}) κ.ord)
    (hl : κ ≤ lam) :
    κ.IsInaccessible ∧ ∃ U : Ultrafilter (Cardinal.SmallSubsets κ lam),
      U.IsFineNormalOnSmallSubsets := by
  have h := ZFClass.isModelSupercompact_univ_iff.mp hs
  exact ⟨h.isInaccessible, (h.2 lam hl).2.2⟩

-- Extract a model function and simultaneously the inaccessibility bounds.
theorem laverAndBounds {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) :
    M.IsInnerModelRegularCardinal κ ∧ M.modelOmegaOne < κ ∧
    (∀ α < κ, M.modelCard (ZFClass.powersetM M α.toZFSet) < κ) ∧
    ∃ ℓ ∈ M, ZFSet.IsFunc κ.toZFSet (ZFClass.rankSlice M κ) ℓ := by
  obtain ⟨ℓ, hm, hf, _⟩ := hM.exists_laver_function hκ
  exact ⟨hM.isZFModel.isInnerModelRegularCardinal_of_isModelSupercompact hκ,
    hM.modelOmegaOne_lt_of_isModelSupercompact hκ,
    fun _ h => hM.modelCard_powersetM_lt_of_isModelSupercompact hκ h, ℓ, hm, hf⟩

#check @square
#print axioms square
#check @powers
#print axioms powers
#check @measure
#print axioms measure
#check @laverAndBounds
#print axioms laverAndBounds

end Compare437
