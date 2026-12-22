import Erdos1167.Basic

/-! Target statements (work file; the proofs go to `Typical.lean` and `Levels.lean`). -/

open Cardinal Set
universe u
namespace Erdos1167

/-- The Erdős–Rado theorem. -/
theorem erdos_rado (n : ℕ) {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) {W : Type u} [LinearOrder W]
    [WellFoundedLT W] (hW : Order.succ (expn ν n) ≤ #W) {C : Type u} (hC : #C ≤ ν)
    (f : Finset W → C) :
    ∃ H : Set W, #H = Order.succ ν ∧
      ∃ c, ∀ s : Finset W, ↑s ⊆ H → s.card = n + 1 → f s = c := by
  sorry

/-- T1, first part. In `V₀`: genericity of the system given by a frame. -/
theorem forces_isGen {W L B : Type u} [LinearOrder W] [LinearOrder L]
    (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L)
    (pt : Finset W → L → B) (hpt : IsFrame pt) (y : W)
    (hy : ∀ Z ⊆ Iio y, #Z < #L → ∃ w < y, ∀ z ∈ Z, z < w)
    (Z : Set W) (hyZ : y ∉ Z) (hZ : #Z < #L) (d : L) (r : Finset W → L → Prop)
    (p : Cond B #L) :
    ∃ q ≤ p, ∃ w < y, SamePos Z w y ∧
      ∀ v : Finset W, ↑v ⊆ insert y Z → v.card ≤ 2 → ∀ x < d, q.Dec (pt (insert w v) x) (r v x) := by
  sorry

/-- T1, second part. In `V₀`: after shrinking, a given function of `V₀[g]` is captured. -/
theorem forces_captures {W W' L B : Type u} [LinearOrder W] [WellFoundedLT W]
    [LinearOrder W'] [WellFoundedLT W'] [LinearOrder L] [WellFoundedLT L]
    (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L)
    (hLs : ∀ c < #L, 2 ^ c < #L)
    {ν : Cardinal.{u}} (hν : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #L) ≤ ν) (hW : Order.succ (expn ν 5) ≤ #W)
    (hW' : #W' = Order.succ ν) (hWi : ∀ a : W', #(Iio a) < #W')
    (pt : Finset W → L → B) (hpt : IsFrame pt) (Fd : Finset W → L → PName (Cond B #L) L) :
    ∃ (g : W' ↪o W) (pt' : Finset W' → L → B) (i : ℕ → L → L),
      IsFrame pt' ∧ (∀ n, Function.Injective (i n)) ∧
      (∀ v : Finset W', v.card ≤ 3 → ∀ x, pt (v.map g.toEmbedding) x = pt' v (i v.card x)) ∧
      ForcesCaptures pt' (fun t a => Fd (t.map g.toEmbedding) a) := by
  sorry

/-- T2. In `V`: generic systems and strong compactness give typical points. -/
theorem typicalPoints_of_cohenClass {K L : Type u} [LinearOrder K] [WellFoundedLT K]
    [LinearOrder L] [WellFoundedLT L]
    (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L) (hsc : StronglyCompact L)
    (C : CohenClass K L) : TypicalPoints K L := by
  sorry

/-- T3. In `V`: typical points give the positive relation in the extension by `𝕄`. -/
theorem positive_relation {K L I Γ : Type u} [LinearOrder K] [WellFoundedLT K]
    [LinearOrder L] [WellFoundedLT L] [LinearOrder I] [WellFoundedLT I]
    (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L)
    (hI : (#I).IsRegular) (hIi : ∀ i : I, #(Iio i) < #I) (hIL : #I < #L)
    (hΓ : 2 ^ #Γ < #I) (hΓ0 : ℵ₀ ≤ #Γ)
    (F : Filter L) (hFc : CardinalInterFilter F #L) (hFn : NormalFilter F)
    (S : MagidorSystem L I F) (hTP : TypicalPoints K L)
    (o : Γ) (c : Finset K → PName S.M Γ) (p₀ : S.M) :
    (∃ p ≤ p₀, ∃ n, n ≠ o ∧ ∃ s : Finset K, s.card = 4 ∧
      ∀ t ⊆ s, t.card = 3 → (c t).Val p n) ∨
    (∃ p ≤ p₀, ∃ (y : K) (H : S.M → Set K),
      (∀ q r, r ≤ q → H q ⊆ H r) ∧
      (∀ q, ∀ x ∈ H q, x < y) ∧
      (∀ q ≤ p, ∀ t : Finset K, ↑t ⊆ insert y (H q) → t.card = 3 → (c t).Val q o) ∧
      (∀ q ≤ p, ∀ b : L, ∃ r ≤ q, #(Iio b) ≤ #(H r))) := by
  sorry

end Erdos1167
