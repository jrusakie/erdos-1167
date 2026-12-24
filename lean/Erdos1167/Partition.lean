import Mathlib

/-!
# The partition relation and the statement of problem 1167

`Combinatorics.cardinalPartitionRel` and `Erdos1167.Statement` are copied from Formal Conjectures
(google-deepmind/formal-conjectures, commit e67fd72ee1f47cc0f1056536be90f642ba124d55, Apache License 2.0, files
`FormalConjecturesForMathlib/Combinatorics/SetTheory/PartitionRelation.lean` and `FormalConjectures/ErdosProblems/1167.lean`).
`Arrow` is the same relation with an arbitrary type of colours.
-/

open Cardinal Set Ordinal
universe u

namespace Combinatorics

/-- `μ → (ν_α)^r_{α<γ}`, as in Formal Conjectures. -/
def cardinalPartitionRel (μ : Cardinal.{u}) (r : ℕ) (γ : Ordinal.{u})
    (ν : γ.ToType → Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A = μ →
    ∀ col : {s : Finset A // s.card = r} → γ.ToType,
      ∃ (i : γ.ToType) (H : Set A),
        #H = ν i ∧
        ∀ (s : Finset A) (hs : s.card = r), (↑s : Set A) ⊆ H → col ⟨s, hs⟩ = i

end Combinatorics

namespace Erdos1167
open Combinatorics

/-- The statement of `erdos_1167` in Formal Conjectures. -/
def Statement : Prop :=
    ∀ (r : ℕ), 2 ≤ r →
    ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam →
    ∀ (γ : Ordinal.{u}), 2 ≤ γ →
    ∀ (κ : γ.ToType → Cardinal.{u}), (∀ α, (r : Cardinal.{u}) < κ α) →
      cardinalPartitionRel ((2 : Cardinal.{u}) ^ lam) (r + 1) γ (fun α => κ α + 1) →
      cardinalPartitionRel lam r γ κ

/-- `μ → (ν_i)^r_{i ∈ Γ}` for an arbitrary type `Γ` of colours; only the values of `f` on sets with `r` elements matter. -/
def Arrow (μ : Cardinal.{u}) (r : ℕ) {Γ : Type u} (ν : Γ → Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A = μ → ∀ f : Finset A → Γ,
    ∃ (i : Γ) (H : Set A), #H = ν i ∧ ∀ s : Finset A, s.card = r → ↑s ⊆ H → f s = i

theorem cardinalPartitionRel_iff {μ : Cardinal.{u}} {r : ℕ} {γ : Ordinal.{u}} [hγ : Nonempty γ.ToType]
    {ν : γ.ToType → Cardinal.{u}} : cardinalPartitionRel μ r γ ν ↔ Arrow μ r ν := by
  classical
  constructor
  · intro h A hA f
    obtain ⟨i, H, hH, h1⟩ := h A hA fun s => f s.1
    exact ⟨i, H, hH, fun s hs hsH => h1 s hs hsH⟩
  · intro h A hA col
    obtain ⟨i, H, hH, h1⟩ := h A hA fun s => if hs : s.card = r then col ⟨s, hs⟩ else hγ.some
    refine ⟨i, H, hH, fun s hs hsH => ?_⟩
    have := h1 s hs hsH
    rwa [dif_pos hs] at this

/-- Renaming the colours. -/
theorem Arrow.congr {μ : Cardinal.{u}} {r : ℕ} {Γ Γ' : Type u} (e : Γ ≃ Γ') {ν : Γ → Cardinal.{u}}
    {ν' : Γ' → Cardinal.{u}} (h : ∀ i, ν' (e i) = ν i) (hA : Arrow μ r ν) : Arrow μ r ν' := by
  intro A hAc f
  obtain ⟨i, H, hH, h1⟩ := hA A hAc fun s => e.symm (f s)
  exact ⟨e i, H, by rw [hH, h], fun s hs hsH => by rw [← h1 s hs hsH, Equiv.apply_symm_apply]⟩

/-- It is enough to find homogeneous sets that are at least as large as required. -/
theorem arrow_of_le {μ : Cardinal.{u}} {r : ℕ} {Γ : Type u} {ν : Γ → Cardinal.{u}} {A : Type u} (hA : #A = μ)
    (h : ∀ f : Finset A → Γ, ∃ (i : Γ) (H : Set A), ν i ≤ #H ∧ ∀ s : Finset A, s.card = r → ↑s ⊆ H → f s = i) :
    Arrow μ r ν := by
  classical
  intro B hB f
  obtain ⟨e⟩ : Nonempty (A ≃ B) := Cardinal.eq.1 (hA.trans hB.symm)
  obtain ⟨i, H, hH, h1⟩ := h fun s => f (s.map e.toEmbedding)
  obtain ⟨H', hH', hc⟩ := Cardinal.le_mk_iff_exists_subset.1 hH
  refine ⟨i, e '' H', by rw [Cardinal.mk_image_eq e.injective, hc], fun s hs hsH => ?_⟩
  have h2 := h1 (s.map e.symm.toEmbedding) (by simpa using hs) ?_
  · rw [← h2]; congr 1; ext x; simp
  · intro x hx
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨z, hz, rfl⟩ := hsH hy
    simpa using hH' hz

/-- A positive relation is preserved if the first cardinal increases. -/
theorem Arrow.mono_left {Γ : Type u} {μ μ' : Cardinal.{u}} (h : μ ≤ μ') {r : ℕ} {ν : Γ → Cardinal.{u}} (hA : Arrow μ r ν) : Arrow μ' r ν := by
  classical
  intro A hAc f
  obtain ⟨B, hB⟩ := le_mk_iff_exists_set.1 (h.trans hAc.ge)
  obtain ⟨i, H, hH, h1⟩ := hA B hB fun s => f (s.map (Function.Embedding.subtype _))
  refine ⟨i, Subtype.val '' H, by rw [mk_image_eq Subtype.val_injective, hH], fun s hs hsH => ?_⟩
  have hsB : ∀ x ∈ s, x ∈ B := fun x hx => by
    obtain ⟨z, -, rfl⟩ := hsH hx
    exact z.2
  have h2 : (s.subtype (· ∈ B)).map (Function.Embedding.subtype _) = s := Finset.subtype_map_of_mem hsB
  rw [← h2]
  refine h1 _ (by rw [← hs, ← Finset.card_map (Function.Embedding.subtype (· ∈ B)), h2]) fun x hx => ?_
  obtain ⟨z, hz, hzx⟩ := hsH (Finset.mem_subtype.1 (Finset.mem_coe.1 hx))
  rwa [← Subtype.ext hzx]

end Erdos1167
