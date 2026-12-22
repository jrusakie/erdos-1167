import Mathlib

/-!
# Coherent sequences of normal ultrafilters

`L` is a well-ordered type of order type `lam`, and `I` one of order type `chi`. An ordinal `α ≤ lam` is an element of
`WithTop L`, and `lam` is `⊤`. An ultrafilter on `α` is given by an ultrafilter on `L` that contains `{γ | γ < α}`.
-/

open Cardinal Set
universe u
namespace Erdos1167

/-- The cardinality of the ordinal `α ≤ lam`. -/
abbrev cardBelow {L : Type u} [LinearOrder L] (α : WithTop L) : Cardinal.{u} :=
  #{γ : L // (γ : WithTop L) < α}

/-- A coherent sequence of normal ultrafilters `U α i` (`α ≤ lam`, `i < o(α)`) with `o(lam) = chi`.
`U α i` is an ultrafilter on `lam` that contains `α`. -/
structure CoherentSeq (L I : Type u) [LinearOrder L] [LinearOrder I] where
  o : L → I
  U : WithTop L → I → Ultrafilter L
  below : ∀ {α : WithTop L} {i : I}, (i : WithTop I) < α.map o → {γ : L | (γ : WithTop L) < α} ∈ U α i
  tail : ∀ {α : WithTop L} {i : I}, (i : WithTop I) < α.map o → ∀ b : L, (b : WithTop L) < α →
    {γ : L | b < γ} ∈ U α i
  complete : ∀ {α : WithTop L} {i : I}, (i : WithTop I) < α.map o →
    CardinalInterFilter (U α i : Filter L) (cardBelow α)
  normal : ∀ {α : WithTop L} {i : I}, (i : WithTop I) < α.map o → ∀ B : L → Set L,
    (∀ b : L, (b : WithTop L) < α → B b ∈ U α i) → {γ : L | ∀ b < γ, γ ∈ B b} ∈ U α i
  /-- `U α i` concentrates on the points of order `i` -/
  order : ∀ {α : WithTop L} {i : I}, (i : WithTop I) < α.map o → {γ : L | o γ = i} ∈ U α i
  /-- coherence: `U α j` is represented by `γ ↦ U γ j` in the ultrapower by `U α i` -/
  coherent : ∀ {α : WithTop L} {i j : I}, j < i → (i : WithTop I) < α.map o → ∀ X : Set L,
    (X ∈ U α j ↔ {γ : L | X ∈ U (γ : WithTop L) j} ∈ U α i)
  /-- the cardinals that carry measures are strong limits above `2 ^ chi` -/
  strong : ∀ {α : WithTop L} {i : I}, (i : WithTop I) < α.map o →
    ∀ c < cardBelow α, 2 ^ c < cardBelow α
  large : ∀ {α : WithTop L} {i : I}, (i : WithTop I) < α.map o → 2 ^ #I < cardBelow α

end Erdos1167
