import Erdos1167.Partition

/-!
# The two hypotheses `2 ≤ γ` and `r < κ α` cannot be omitted

The statement in Formal Conjectures assumes that there are at least two colours and that all targets are larger than `r`. Each of the two assumptions is needed: without
it there is a counterexample in ZFC. So the independence result is about the statement with both assumptions.
-/

open Cardinal Set Ordinal
universe u
namespace Erdos1167
open Combinatorics

/-- Without `2 ≤ γ` the statement is false: `γ = 1`, `r = 2`, `lam = ℵ₀`, `κ₀ = ℵ₁`. -/
theorem not_statement_without_two_colours :
    ¬ ∀ (r : ℕ), 2 ≤ r → ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam → ∀ (γ : Ordinal.{u}) (κ : γ.ToType → Cardinal.{u}), (∀ α, (r : Cardinal.{u}) < κ α) →
      cardinalPartitionRel ((2 : Cardinal.{u}) ^ lam) (r + 1) γ (fun α => κ α + 1) → cardinalPartitionRel lam r γ κ := by
  intro h
  have hsub : ∀ i j : (1 : Ordinal.{u}).ToType, i = j := fun i j => by
    have : Subsingleton (1 : Ordinal.{u}).ToType := by rw [← le_one_iff_subsingleton]; simp
    exact Subsingleton.elim i j
  have hne : Nonempty (1 : Ordinal.{u}).ToType := by rw [← mk_ne_zero_iff]; simp
  have h1 : ℵ₀ ≤ ℵ₁ := aleph0_lt_aleph_one.le
  obtain ⟨i, H, hH, -⟩ := h 2 le_rfl ℵ₀ le_rfl 1 (fun _ => ℵ₁) (fun _ => (natCast_lt_aleph0 (n := 2)).trans_le h1) (fun A hA col => by
    obtain ⟨H, hH⟩ : ∃ H : Set A, #H = ℵ₁ + 1 := by
      rw [add_one_eq h1, ← le_mk_iff_exists_set, hA, ← succ_aleph0]
      exact Order.succ_le_of_lt (cantor _)
    exact ⟨hne.some, H, hH, fun _ _ _ => hsub _ _⟩) (ULift.{u} ℕ) (by simp) fun _ => hne.some
  have h2 := mk_set_le H
  rw [hH] at h2
  exact absurd h2 (not_le.2 (by simp))

/-- Without `r < κ α` the statement is false: `γ = 2`, `r = 2`, `lam = ℵ₀`, `κ = (2, ℵ₁)`. -/
theorem not_statement_with_small_target :
    ¬ ∀ (r : ℕ), 2 ≤ r → ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam → ∀ (γ : Ordinal.{u}), 2 ≤ γ → ∀ (κ : γ.ToType → Cardinal.{u}), (∀ α, (r : Cardinal.{u}) ≤ κ α) →
      cardinalPartitionRel ((2 : Cardinal.{u}) ^ lam) (r + 1) γ (fun α => κ α + 1) → cardinalPartitionRel lam r γ κ := by
  classical
  intro h
  have h1 : ℵ₀ ≤ ℵ₁ := aleph0_lt_aleph_one.le
  have hc : #(2 : Ordinal.{u}).ToType = 2 := by simp
  obtain ⟨a, b, hab, hall⟩ := mk_eq_two_iff.1 hc
  have hall : ∀ i, i = a ∨ i = b := fun i => by
    have : i ∈ ({a, b} : Set _) := hall ▸ mem_univ i
    simpa using this
  obtain ⟨k, hka, hkb⟩ : ∃ k : (2 : Ordinal.{u}).ToType → Cardinal.{u}, k a = 2 ∧ ∀ i, i ≠ a → k i = ℵ₁ :=
    ⟨fun i => if i = a then 2 else ℵ₁, by simp, fun i hi => by simp [hi]⟩
  obtain ⟨i, H, hH, hhom⟩ := h 2 le_rfl ℵ₀ le_rfl 2 le_rfl k
    (fun i => by
      by_cases hi : i = a
      · rw [hi, hka]; exact le_rfl
      · rw [hkb i hi]; exact (natCast_lt_aleph0 (n := 2)).le.trans h1) (fun A hA col => by
      by_cases hex : ∃ s : {s : Finset A // s.card = 2 + 1}, col s = a
      · obtain ⟨s, hs⟩ := hex
        refine ⟨a, s.1, by change _ = k a + 1; rw [hka]; simp [s.2]; norm_num, fun t ht hts => ?_⟩
        have : t = s.1 := Finset.eq_of_subset_of_card_le (by exact_mod_cast hts) (by rw [ht, s.2])
        subst this
        exact hs
      · push Not at hex
        obtain ⟨H, hH⟩ : ∃ H : Set A, #H = ℵ₁ + 1 := by
          rw [add_one_eq h1, ← le_mk_iff_exists_set, hA, ← succ_aleph0]
          exact Order.succ_le_of_lt (cantor _)
        exact ⟨b, H, by change _ = k b + 1; rw [hH, hkb b hab.symm], fun t ht _ => (hall _).resolve_left (hex ⟨t, ht⟩)⟩) (ULift.{u} ℕ) (by simp) fun _ => b
  by_cases hi : i = a
  · rw [hi, hka] at hH
    obtain ⟨t, ht, ht2⟩ := mk_set_eq_nat_iff_finset.1 (hH : #H = (2 : ℕ))
    exact hab (hi ▸ (hhom t ht2 ht.le).symm)
  · rw [hkb i hi] at hH
    have h2 := mk_set_le H
    rw [hH] at h2
    exact absurd h2 (not_le.2 (by simp))

end Erdos1167
