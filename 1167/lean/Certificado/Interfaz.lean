import Mathlib

/-!
Interface excerpt from Google DeepMind formal-papers, Apache 2.0.
Commit 6dd67a89b48d42cb9023f599d9554b65ef5cd032, file
PaperLib/SetTheory/FineStructureDeterminacy/CombinatorialPrinciples.lean.
Only the two definitions below are reproduced as-is. Imports and comments
changed for Lean 4.34.1. No theorem from that library is assumed.
-/
universe u

namespace Ordinal

def IsLimitPoint (C : Set Ordinal.{u}) (β : Ordinal.{u}) : Prop :=
  0 < β ∧ ∀ ξ < β, ∃ η ∈ C, ξ < η ∧ η < β

end Ordinal
namespace Cardinal

def HasSquare (κ : Cardinal.{u}) : Prop :=
  ∃ C : Ordinal.{u} → Set Ordinal.{u},
    ∀ α : Ordinal.{u}, κ.ord < α → α < (Order.succ κ).ord → Order.IsSuccLimit α →
      C α ⊆ Set.Iio α ∧
      (∀ ξ < α, ∃ η ∈ C α, ξ ≤ η) ∧
      (∀ β < α, Ordinal.IsLimitPoint (C α) β → β ∈ C α) ∧
      Ordinal.type (· < · : C α → C α → Prop) ≤ Ordinal.lift.{u + 1} κ.ord ∧
      ∀ β < α, Ordinal.IsLimitPoint (C α) β → C β = C α ∩ Set.Iio β

end Cardinal
