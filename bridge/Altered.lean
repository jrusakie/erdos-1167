-- Written by make_bridge.py from ../lean/Erdos1167/Partition.lean. Do not edit.
-- One condition is altered: `<` in the hypothesis on `κ` is `≤`. This file must not compile.
import FormalConjectures.ErdosProblems.«1167»

open Cardinal Set Ordinal
universe u

namespace ThisRepository

def cardinalPartitionRel (μ : Cardinal.{u}) (r : ℕ) (γ : Ordinal.{u})
    (ν : γ.ToType → Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A = μ →
    ∀ col : {s : Finset A // s.card = r} → γ.ToType,
      ∃ (i : γ.ToType) (H : Set A),
        #H = ν i ∧
        ∀ (s : Finset A) (hs : s.card = r), (↑s : Set A) ⊆ H → col ⟨s, hs⟩ = i

def Statement : Prop :=
    ∀ (r : ℕ), 2 ≤ r →
    ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam →
    ∀ (γ : Ordinal.{u}), 2 ≤ γ →
    ∀ (κ : γ.ToType → Cardinal.{u}), (∀ α, (r : Cardinal.{u}) ≤ κ α) →
      cardinalPartitionRel ((2 : Cardinal.{u}) ^ lam) (r + 1) γ (fun α => κ α + 1) →
      cardinalPartitionRel lam r γ κ

end ThisRepository

/-- The partition relation of this repository is that of Formal Conjectures. -/
theorem relation_eq :
    @ThisRepository.cardinalPartitionRel.{u} = @Combinatorics.cardinalPartitionRel.{u} :=
  rfl

/-- The statement of this repository is the proposition that `erdos_1167` asserts in Formal Conjectures.
`type_of%` takes the type of that theorem from the compiled library. -/
theorem statement_eq :
    ThisRepository.Statement.{u} = type_of% @Erdos1167.erdos_1167.{u} :=
  rfl
