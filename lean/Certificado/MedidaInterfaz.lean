import Mathlib

/-!
Interface excerpts from Google DeepMind formal-papers, Apache 2.0.
Commit 6dd67a89b48d42cb9023f599d9554b65ef5cd032, in PaperLib/SetTheory,
FineStructureDeterminacy/LargeCardinals.lean and
IteratedProperForcing/Supercompact.lean. Imports and comments changed.
These are the six definitions alone, without external lemmas.
-/
universe u
open Cardinal Ordinal

namespace Filter

def IsKappaComplete (κ : Cardinal.{u}) {α : Type u} (F : Filter α) : Prop :=
  ∀ {ι : Type u}, #ι < κ → ∀ f : ι → Set α, (∀ i, f i ∈ F) → (⋂ i, f i) ∈ F

end Filter

namespace Cardinal

abbrev SmallSubsets (κ lam : Cardinal.{u}) : Type u :=
  {x : Set lam.ord.ToType // #x < κ}

def smallSubsetsDiagInter {κ lam : Cardinal.{u}}
    (A : lam.ord.ToType → Set (SmallSubsets κ lam)) : Set (SmallSubsets κ lam) :=
  {x | ∀ a ∈ x.val, x ∈ A a}

end Cardinal

namespace Ultrafilter

def IsFineNormalOnSmallSubsets {κ lam : Cardinal.{u}}
    (U : Ultrafilter (Cardinal.SmallSubsets κ lam)) : Prop :=
  (U : Filter (Cardinal.SmallSubsets κ lam)).IsKappaComplete κ ∧
  (∀ a : lam.ord.ToType, {x : Cardinal.SmallSubsets κ lam | a ∈ x.val} ∈ U) ∧
  (∀ A : lam.ord.ToType → Set (Cardinal.SmallSubsets κ lam),
    (∀ a, A a ∈ U) → Cardinal.smallSubsetsDiagInter A ∈ U)

end Ultrafilter

namespace Cardinal

def IsLambdaSupercompact (κ lam : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ κ ≤ lam ∧ ∃ U : Ultrafilter (SmallSubsets κ lam), U.IsFineNormalOnSmallSubsets

def IsSupercompact (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ ∀ lam : Cardinal.{u}, κ ≤ lam → IsLambdaSupercompact κ lam

end Cardinal
