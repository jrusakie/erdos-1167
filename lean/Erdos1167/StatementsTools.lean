import Erdos1167.Stepping

/-! Target statements for the tools on pairs (work file with `sorry`; the proofs go to `PairTools1.lean` and `PairTools2.lean`). -/

open Cardinal Set
universe u
namespace Erdos1167

/-! ### `PairTools1.lean` -/

/-- Monotonicity in the targets. -/
theorem Arrow.mono {μ : Cardinal.{u}} {r : ℕ} {Γ : Type u} {ν ν' : Γ → Cardinal.{u}} (h : ∀ i, ν' i ≤ ν i)
    (hA : Arrow μ r ν) : Arrow μ r ν' := by
  sorry

/-- Fewer colours: if the colours are mapped injectively and the targets do not decrease, a negative relation is preserved. -/
theorem not_arrow_of_injective {μ : Cardinal.{u}} {r : ℕ} {Γ Γ' : Type u} {ν : Γ → Cardinal.{u}} {ν' : Γ' → Cardinal.{u}}
    (e : Γ → Γ') (he : Function.Injective e) (h : ∀ i, ν i ≤ ν' (e i)) (hr : ∀ i, (r : Cardinal.{u}) ≤ ν' i)
    (hA : ¬ Arrow μ r ν) : ¬ Arrow μ r ν' := by
  sorry

/-- The infinite Ramsey theorem. -/
theorem ramsey (r : ℕ) {F : Type u} [Nonempty F] (hF : #F < ℵ₀) : Arrow (ℵ₀ : Cardinal.{u}) r fun _ : F => ℵ₀ := by
  sorry

/-- The Erdős–Dushnik–Miller theorem, for all infinite cardinals. -/
theorem erdos_dushnik_miller {lam : Cardinal.{u}} (h : ℵ₀ ≤ lam) {J : Type u} (hJ : #J = 1) :
    Arrow lam 2 (tg (J := J) lam ℵ₀) := by
  sorry

/-- Lemma 1.1 of `positive.md`. -/
theorem ramification {ν τ : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hντ : ν < τ) (h2 : ∀ σ < τ, 2 ^ σ ≤ τ) {Γ : Type u}
    (hΓ : #Γ ≤ ν) (J : Set Γ) (hJ : #J < τ.ord.cof) {A : Type u} (hA : #A = Order.succ τ) (f : Finset A → Γ) :
    ∃ (i : Γ) (H : Set A), (∀ s : Finset A, s.card = 2 → ↑s ⊆ H → f s = i) ∧
      ((i ∈ J ∧ #H = τ) ∨ (i ∉ J ∧ #H = Order.succ ν)) := by
  sorry

/-- The corresponding fact for triples and finitely many colours; see the proof of Proposition 2.2 in `positive.md`. -/
theorem arrow_three {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (h2 : ∀ σ < κ, 2 ^ σ ≤ κ) {F : Type u} (hF : #F < ℵ₀) :
    Arrow (Order.succ κ) 3 (tg (J := F) κ ℵ₀) := by
  sorry

/-! ### `PairTools2.lean` -/

/-- Lemma 1.2 of `positive.md`. -/
theorem arrow_regular {χ μ : Cardinal.{u}} (hχ : χ.IsRegular) (hμ : ℵ₀ ≤ μ) (h : ∀ ν < χ, ν ^ μ < χ) {M : Type u}
    (hM : #M ≤ μ) : Arrow χ 2 (tg (J := M) χ (Order.succ μ)) := by
  sorry

/-- Lemma 1.3 (a) of `positive.md`. -/
theorem not_arrow_of_cof {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {Γ : Type u} [DecidableEq Γ] (a₁ : Γ) (t : Γ → Cardinal.{u})
    (ht : ∀ a, 2 ≤ t a) (h1 : t a₁ = κ.ord.cof) (h : ¬ Arrow κ.ord.cof 2 t) :
    ¬ Arrow κ 2 (Function.update t a₁ κ) := by
  sorry

/-- Lemma 1.3 (b) of `positive.md`. -/
theorem not_arrow_cof {κ : Cardinal.{u}} (hκ : Singular κ) (hs : ∀ c < κ, 2 ^ c < κ) {Γ : Type u} [DecidableEq Γ]
    (hΓ : #Γ < κ) (a₁ : Γ) (t : Γ → Cardinal.{u}) (h1 : t a₁ = κ) (hσ : ∃ σ < κ, ∀ a ≠ a₁, t a ≤ σ)
    (h : ¬ Arrow κ 2 t) : ¬ Arrow κ.ord.cof 2 (Function.update t a₁ κ.ord.cof) := by
  sorry

/-- Lemma 1.4 (a) of `positive.md`. -/
theorem not_arrow_succ {τ : Cardinal.{u}} (hτ : Singular τ) {J : Type u} (hJ : #J = 1) :
    ¬ Arrow (Order.succ τ) 2 (tg (J := J) (Order.succ τ) (Order.succ τ.ord.cof)) := by
  sorry

/-- Lemma 1.4 (b) of `positive.md`. -/
theorem not_arrow_prod {τ : Cardinal.{u}} (hτ : Singular τ) {J : Type u} (hJ : #J = τ.ord.cof) :
    ∃ t : J → Cardinal.{u}, (∀ j, ℵ₀ ≤ t j ∧ t j < τ) ∧ ¬ Arrow (Order.succ τ) 2 fun j => Order.succ (t j) := by
  sorry

/-- Pairs of `2 ^ ρ` with `ρ` colours, without homogeneous triangles. -/
theorem not_arrow_two_pow {Γ : Type u} (hΓ : ℵ₀ ≤ #Γ) : ¬ Arrow (2 ^ #Γ) 2 fun _ : Γ => 3 := by
  sorry

end Erdos1167
