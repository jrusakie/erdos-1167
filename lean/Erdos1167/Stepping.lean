import Erdos1167.Partition

/-!
# Definitions for the positive side: GCH, Jensen's square, and the classical facts on stepping up

`Option Γ` is the set of colours `Γ` with one more colour `none`.
-/

open Cardinal Set
universe u
namespace Erdos1167

/-- The generalized continuum hypothesis. -/
def GCH : Prop := ∀ c : Cardinal.{u}, ℵ₀ ≤ c → 2 ^ c = Order.succ c

/-- A singular cardinal. -/
def Singular (κ : Cardinal.{u}) : Prop := ℵ₀ ≤ κ ∧ κ.ord.cof < κ

/-- `t` is a limit point of `A`. -/
def IsLimPt {X : Type u} [LinearOrder X] (t : X) (A : Set X) : Prop :=
  (∃ x, x < t) ∧ ∀ x < t, ∃ y ∈ A, x < y ∧ y < t

/-- Jensen's principle `□_κ`: on a well-order `X` of type `κ⁺` there are sets `C t` (`t` a limit point of `X`) such that `C t` is closed and
unbounded in `t`, has order type at most `κ`, and `C s = C t ∩ s` for every limit point `s < t` of `C t`. -/
def Square (κ : Cardinal.{u}) : Prop :=
  ∃ C : (Order.succ κ).ord.ToType → Set (Order.succ κ).ord.ToType, ∀ t, IsLimPt t univ →
    C t ⊆ Iio t ∧ IsLimPt t (C t) ∧ Ordinal.type (α := C t) (· < ·) ≤ κ.ord ∧
    ∀ s < t, IsLimPt s (C t) → s ∈ C t ∧ C s = C t ∩ Iio s

/-- The targets `(a, (b)_J)`. -/
def tg {J : Type u} (a b : Cardinal.{u}) : Option J → Cardinal.{u} := fun i => i.elim a fun _ => b

/-- The remaining case of the positive side (a conjecture of Erdős, Hajnal and Rado under GCH):
`κ⁺ ↛ (κ, (4)_{cf τ})³` for singular `κ`, `τ` with `cf κ = τ⁺`. -/
def HypH : Prop := ∀ κ τ : Cardinal.{u}, Singular κ → Singular τ → κ.ord.cof = Order.succ τ →
  ∀ J : Type u, #J = τ.ord.cof → ¬ Arrow (Order.succ κ) 3 (tg (J := J) κ 4)

/-! ### The classical facts (K1)–(K7) on stepping up

They are quoted from P. Erdős, A. Hajnal, A. Máté, R. Rado, *Combinatorial set theory: partition relations for cardinals*, 1984 (EHMR84).
In the statement of Lemma 24.1 (p. 132) the exponent `r` is our `r + 1`. The hypothesis `κ a ≤ lam` is not in the book; it makes the facts weaker,
and it is satisfied in our applications. -/

/-- (K1), `r ≥ 4`: EHMR84 Lemma 24.1, conditions d) and e). -/
def K1big : Prop := ∀ (r : ℕ), 4 ≤ r → ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam → ∀ (Γ : Type u) (κ : Γ → Cardinal.{u}),
  2 ≤ #Γ → (∀ a, (r : Cardinal.{u}) < κ a) → (∀ a, κ a ≤ lam) → ¬ Arrow lam r κ → ¬ Arrow (2 ^ lam) (r + 1) fun a => κ a + 1

/-- (K1), all targets finite: EHMR84 Lemma 24.1, condition e). -/
def K1fin : Prop := ∀ (r : ℕ), 2 ≤ r → ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam → ∀ (Γ : Type u) (κ : Γ → Cardinal.{u}),
  2 ≤ #Γ → (∀ a, (r : Cardinal.{u}) < κ a) → (∀ a, κ a < ℵ₀) → ¬ Arrow lam r κ → ¬ Arrow (2 ^ lam) (r + 1) fun a => κ a + 1

/-- (K1), `r = 3`, and two targets are infinite or some infinite target is regular: EHMR84 Lemma 24.1, conditions b) and c). -/
def K1three : Prop := ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam → ∀ (Γ : Type u) (κ : Γ → Cardinal.{u}),
  2 ≤ #Γ → (∀ a, 3 < κ a) → (∀ a, κ a ≤ lam) → ((∃ a b, a ≠ b ∧ ℵ₀ ≤ κ a ∧ ℵ₀ ≤ κ b) ∨ ∃ a, (κ a).IsRegular) →
  ¬ Arrow lam 3 κ → ¬ Arrow (2 ^ lam) 4 fun a => κ a + 1

/-- (K1), `r = 2`, two targets are infinite and one of them is regular: EHMR84 Lemma 24.1, condition a). -/
def K1two : Prop := ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam → ∀ (Γ : Type u) (κ : Γ → Cardinal.{u}),
  (∀ a, 2 < κ a) → (∀ a, κ a ≤ lam) → (∃ a b, a ≠ b ∧ (κ a).IsRegular ∧ ℵ₀ ≤ κ b) →
  ¬ Arrow lam 2 κ → ¬ Arrow (2 ^ lam) 3 fun a => κ a + 1

/-- (K2): EHMR84 Lemma 24.1, relation (4), for exponent `3` (Erdős–Hajnal–Rado 1965, Lemma 5E). The new colour `none` has target `4`. -/
def K2 : Prop := ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam → ∀ (Γ : Type u) (κ : Γ → Cardinal.{u}),
  (∀ a, 2 < κ a) → (∀ a, κ a ≤ lam) → (∃ a, (κ a).IsRegular) →
  ¬ Arrow lam 2 κ → ¬ Arrow (2 ^ lam) 3 fun a : Option Γ => a.elim 4 fun a => κ a + 1

/-- (K3), first part: `2 ^ κ ↛ (κ, (4)_ρ)³` if `cf κ ≤ 2 ^ ρ`: EHMR84 Corollary 25.7 (p. 144). -/
def K3 : Prop := ∀ (κ : Cardinal.{u}), ℵ₀ ≤ κ → ∀ J : Type u, κ.ord.cof ≤ 2 ^ #J → ¬ Arrow (2 ^ κ) 3 (tg (J := J) κ 4)

/-- (K3), second part: `2 ^ 2 ^ ρ ↛ (4)³_ρ` for infinite `ρ`: EHMR84, relation (11), p. 142. -/
def K3' : Prop := ∀ J : Type u, ℵ₀ ≤ #J → ¬ Arrow (2 ^ (2 ^ #J : Cardinal.{u})) 3 fun _ : J => 4

/-- (K5): `2 ^ lam ↛ (lam⁺, r + 2)^{r+1}` for `r ≥ 2`: EHMR84 Lemma 24.1, relation (6). -/
def K5 : Prop := ∀ (r : ℕ), 2 ≤ r → ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam → ∀ J : Type u, #J = 1 →
  ¬ Arrow (2 ^ lam) (r + 1) (tg (J := J) (Order.succ lam) ((r + 2 : ℕ) : Cardinal.{u}))

/-- (K6): `2 ^ lam ↛ ((5)_8, (κ_a + 1)_a)⁴` if `lam ↛ (κ_a)³_a`: EHMR84 Lemma 24.1, relation (3), for exponent `4` (so `m = 8`). -/
def K6 : Prop := ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam → ∀ (Γ : Type u) (κ : Γ → Cardinal.{u}),
  (∀ a, 3 < κ a) → (∀ a, κ a ≤ lam) → ¬ Arrow lam 3 κ →
  ¬ Arrow (2 ^ lam) 4 fun a : ULift.{u} (Fin 8) ⊕ Γ => a.elim (fun _ => 5) fun a => κ a + 1

/-- (K7): `2 ^ κ ↛ (κ, 5)⁴` for singular `κ`: EHMR84, Corollary 19.8, relation (15), p. 109, and Theorem 25.1, relation (4), p. 138. -/
def K7 : Prop := ∀ (κ : Cardinal.{u}), Singular κ → ∀ J : Type u, #J = 1 → ¬ Arrow (2 ^ κ) 4 (tg (J := J) κ 5)

end Erdos1167
