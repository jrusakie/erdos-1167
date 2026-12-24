import Transfer.Cohen

/-!
# Summary: the formulas in plain words, names, and an abstract transfer theorem

The proof of the independence theorem in the paper uses `forced_PhiV` in a ground model `V₀`, and `FO.exists_model` in the Cohen extension `V = V₀[g]`. The passage from `V₀` to `V` is
made on paper, by the forcing theorem and by a lemma on names; `exists_name_of_table` is the combinatorial part of that lemma. The theorems `PhiV_holds_iff`, `stepF_holds_iff` and
`PhiW_holds_iff` say what it means that the formulas are true.

`holds_of_generic` is an abstract form of the passage from "forced" to "true" inside one universe, which the paper does not use. Its hypotheses are: `G` is a filter; it meets the
dense sets in the list `sets`; every name in `𝒩` has a value; and every function is the evaluation of a name in `𝒩`. `not_statement_of_generic` is the case `Φ = PhiW K L`, for an arbitrary
preorder `P` of which every condition forces `PhiW K L`.
-/

open Cardinal Set
universe u
namespace Erdos1167
open Fm PName

/-- A closed formula that is forced by every condition is true, if there are a filter and a set of names with the properties that are listed as hypotheses. -/
theorem holds_of_generic (Φ : Closed.{u}) {P : Type u} [Preorder P] {G : Set P} {𝒩 : ∀ X S : Type u, Set (X → PName P S)} (hne : G.Nonempty)
    (dir : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q)
    (total : ∀ X S, ∀ c ∈ 𝒩 X S, ∃ f : X → S, ∀ x, ∃ q ∈ G, (c x).forces q (f x))
    (onto : ∀ X S, ∀ f : X → S, ∃ c ∈ 𝒩 X S, ∀ x, ∃ q ∈ G, (c x).forces q (f x))
    (meets : ∀ D ∈ (Φ.fm (Sub 𝒩)).sets (subNm 𝒩), (∀ p, ∃ q ≤ p, q ∈ D) → ∃ p ∈ G, p ∈ D)
    (h : ∀ p, (Φ.fm (Sub 𝒩)).forced (subNm 𝒩) p) : Φ.Holds :=
  Φ.transfer hne dir ⟨total, onto⟩ (fun D hD => meets D hD (dense_sets D hD)) h

/-- If every condition forces `PhiW K L`, and there are a filter and names as in `holds_of_generic`, then the statement of problem 1167 is false. -/
theorem not_statement_of_generic {K L P : Type u} [LinearOrder L] [Preorder P] {G : Set P} {𝒩 : ∀ X S : Type u, Set (X → PName P S)} (hne : G.Nonempty)
    (dir : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q)
    (total : ∀ X S, ∀ c ∈ 𝒩 X S, ∃ f : X → S, ∀ x, ∃ q ∈ G, (c x).forces q (f x))
    (onto : ∀ X S, ∀ f : X → S, ∃ c ∈ 𝒩 X S, ∀ x, ∃ q ∈ G, (c x).forces q (f x))
    (meets : ∀ D ∈ ((PhiW K L).fm (Sub 𝒩)).sets (subNm 𝒩), (∀ p, ∃ q ≤ p, q ∈ D) → ∃ p ∈ G, p ∈ D)
    (h : ∀ p, ((PhiW K L).fm (Sub 𝒩)).forced (subNm 𝒩) p) : ¬ Statement.{u} :=
  not_statement_of_holds (holds_of_generic _ hne dir total onto meets h)

/-! ### Names for new functions -/

/-- The combinatorial part of the lemma on names. `D x q s` is the relation "`q ≤ p₀` and `q ⊩ τ(x) = s`". The names `c x` are total: a condition that is incompatible with `p₀`
decides the default value `s₀`. They have the value `f x`, simultaneously for all `x`. -/
theorem exists_name_of_table {P X S : Type u} [Preorder P] (p₀ : P) (s₀ : S) (D : X → P → S → Prop) (below : ∀ x q s, D x q s → q ≤ p₀)
    (down : ∀ x q r s, r ≤ q → D x q s → D x r s) (unique : ∀ x q s t, D x q s → D x q t → s = t) (dense : ∀ x, ∀ q ≤ p₀, ∃ r ≤ q, ∃ s, D x r s) :
    ∃ c : X → PName P S, (∀ x q s, (c x).forces q s ↔ D x q s ∨ ((¬ ∃ r, r ≤ q ∧ r ≤ p₀) ∧ s = s₀)) ∧
      ∀ (G : Set P) (f : X → S), (∀ x, ∃ q ∈ G, D x q (f x)) → ∀ x, ∃ q ∈ G, (c x).forces q (f x) := by
  refine ⟨fun x =>
    { forces := fun q s => D x q s ∨ ((¬ ∃ r, r ≤ q ∧ r ≤ p₀) ∧ s = s₀)
      mono := ?_
      func := ?_
      dense := ?_ }, fun _ _ _ => Iff.rfl, fun G f h x => (h x).imp fun q hq => ⟨hq.1, Or.inl hq.2⟩⟩
  · rintro p q s hq (h | ⟨h, rfl⟩)
    · exact Or.inl (down x _ _ _ hq h)
    · exact Or.inr ⟨fun ⟨r, h1, h2⟩ => h ⟨r, h1.trans hq, h2⟩, rfl⟩
  · rintro p s s' (h | ⟨h, rfl⟩) (h' | ⟨h', rfl⟩)
    · exact unique x _ _ _ h h'
    · exact absurd ⟨p, le_rfl, below x _ _ h⟩ h'
    · exact absurd ⟨p, le_rfl, below x _ _ h'⟩ h
    · rfl
  · intro p
    by_cases h : ∃ r, r ≤ p ∧ r ≤ p₀
    · obtain ⟨r, h1, h2⟩ := h
      obtain ⟨r', hr', s, hs⟩ := dense x r h2
      exact ⟨r', hr'.trans h1, s, Or.inl hs⟩
    · exact ⟨p, le_rfl, s₀, Or.inr ⟨h, rfl⟩⟩

/-- Two incompatible conditions. -/
structure TwoConditions : Type u where
  b : Bool

instance : Preorder TwoConditions.{u} where
  le p q := p = q
  le_refl _ := rfl
  le_trans _ _ _ h h' := h.trans h'

/-- **The default value is needed.** For two incompatible conditions `p₀`, `p₁` and a constant function, the relation "`q ≤ p₀` and `q` decides the value" alone is not a name. -/
theorem default_needed : ¬ ∃ c : PName TwoConditions.{u} PUnit.{u + 1}, ∀ q s, c.forces q s ↔ q ≤ (⟨true⟩ : TwoConditions.{u}) := by
  rintro ⟨c, hc⟩
  obtain ⟨q, hq, s, hs⟩ := c.dense ⟨false⟩
  have h1 : q = ⟨false⟩ := hq
  have h2 : q = ⟨true⟩ := (hc q s).1 hs
  rw [h1] at h2
  exact absurd (congrArg TwoConditions.b h2) (by simp)

/-! ### The ground-model theorems, collected -/

/-- `forced_PhiV` and `exists_forced_PhiW`, in one statement. -/
theorem ground_theorems (L : Type u) [LinearOrder L] [WellFoundedLT L] (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L) :
    (PhiV (cohenW #L 3) L (cohenW #L 3) (frameSystems (cohenW #L 3) L (cohenW #L 3) (cohenW #L))).Forced (Cond (cohenW #L 3) #L) ∧
    ∀ (K B : Type u) (_ : LinearOrder K) (D : Systems K L B), (PhiV K L B D).Holds → SupercompactUpTo (Order.succ (bethOmega #L)) L →
      ∃ (I : Type u) (_ : LinearOrder I) (C : CoherentSeq L I), Nonempty (C.Cnd ⊤) ∧ #(C.Cnd ⊤) ≤ 2 ^ #L ∧ (PhiW K L).Forced (C.Cnd ⊤) :=
  ⟨forced_PhiV hL hω hLi hLs, fun _ _ _ _ h hsc => exists_forced_PhiW h hsc⟩

/-! ### The two formulas in plain words

The following statements hold by definition (`Iff.rfl`). They show what `Holds` means, without the language `Fm`. -/

/-- `PhiW K L` in plain words. -/
theorem PhiW_holds_iff {K L : Type u} [LinearOrder L] : (PhiW K L).Holds ↔
    -- `L` is infinite
    (∀ s : Finset L, ∃ x, x ∉ s) ∧
    -- `L` is well-ordered
    (∀ H : L → Bit.{u}, (∃ x, H x = tt) → ∃ x, H x = tt ∧ ∀ y, y < x → ¬ H y = tt) ∧
    -- no function from an initial segment to `L` is onto
    (∀ b : L, ∀ g : {x // x < b} → L, ∃ y, ∀ j, ¬ g j = y) ∧
    -- the negative relation
    (∃ f : Finset L → Colour.{u},
      (∀ n : Colour.{u}, n ≠ none → ∀ x y z : L, x < y ∧ y < z → ¬ (f {x, y} = n ∧ f {x, z} = n ∧ f {y, z} = n)) ∧
      (∀ H : L → Bit.{u}, (∀ x y : L, x < y → H x = tt → H y = tt → f {x, y} = none) → ∃ b : L, ∃ g : {x // x < b} → L, ∀ x, H x = tt → ∃ j, g j = x)) ∧
    -- the positive relation
    (∀ F : Finset K → Colour.{u},
      (∃ n : Colour.{u}, n ≠ none ∧ ∃ s : Finset K, s.card = 4 ∧ ∀ t : Finset K, t ⊆ s ∧ t.card = 3 → F t = n) ∨
      (∃ H : K → Bit.{u}, (∀ t : Finset K, t.card = 3 → (∀ x, x ∈ t → H x = tt) → F t = none) ∧
        ∀ b : L, ∀ g : {x // x < b} → K, ∃ x, H x = tt ∧ ∀ j, ¬ g j = x)) ∧
    -- `K` indexes different subsets of `L`
    (∃ R : K × L → Bit.{u}, ∀ y y' : K, y ≠ y' → ∃ x : L, ∃ b : Bit.{u}, R (y, x) = b ∧ ¬ R (y', x) = b) := Iff.rfl

/-- The clause `stepF` of `PhiV` in plain words: for every function `F` of the extension. -/
theorem stepF_holds_iff {K L B : Type u} [LinearOrder K] [LinearOrder L] {D : Systems K L B} {g : B → Bit.{u}} {n : ℕ} {σ : D.Fr (n + 1)} :
    (stepF (V := Fn) D g n σ).holds ↔ ∀ F : Finset K × L → L, ∃ σ' : D.Fr n,
      (∀ x, x ∈ D.X n σ' → x ∈ D.X (n + 1) σ ∧
        ∀ b : L, ∀ z : {x // x < b} → K, (∀ j u, z j = u → u ∈ D.X (n + 1) σ ∧ u < x) → ∃ w, (w ∈ D.X (n + 1) σ ∧ w < x) ∧ ∀ j u, z j = u → u < w) ∧
      (∃ i : ULift.{u} ℕ × L → L, (∀ m x x' z, i (m, x) = z → i (m, x') = z → x = x') ∧
        ∀ v : Finset K, ↑v ⊆ D.X n σ' ∧ v.card ≤ 3 → ∀ x z, i (⟨v.card⟩, x) = z → D.pt (n + 1) σ v x = D.pt n σ' v z) ∧
      (∀ (y : K) (t : Finset K), y ∈ D.X n σ' ∧ ↑t ⊆ D.X n σ' ∧ y ∉ t ∧ t.card ≤ 2 → ∀ a : L, ∃ d : L, ∀ w : K, w ∈ D.X n σ' ∧ SamePos (t : Set K) w y →
        (∀ v : Finset K, v ⊆ t → ∀ x : L, x < d → ∃ s, g (D.pt n σ' (insert w v) x) = s ∧ g (D.pt n σ' (insert y v) x) = s) →
        ∃ s, F (insert w t, a) = s ∧ F (insert y t, a) = s) := Iff.rfl

/-- Every subset of `X ∩ {u | u < y}` that is the range of a function on some `{x // x < b}` is bounded in `X ∩ {u | u < y}`. -/
def LimW {K : Type u} (L : Type u) [LT K] [LT L] (X : Set K) (y : K) : Prop :=
  ∀ b : L, ∀ z : {x // x < b} → K, (∀ j u, z j = u → u ∈ X ∧ u < y) → ∃ w, (w ∈ X ∧ w < y) ∧ ∀ j u, z j = u → u < w

/-- `PhiV K L B D` in plain words (for the last clause see `stepF_holds_iff`). -/
theorem PhiV_holds_iff {K L B : Type u} [LinearOrder K] [LinearOrder L] {D : Systems K L B} : (PhiV K L B D).Holds ↔
    (∀ H : K → Bit.{u}, (∃ x, H x = tt) → ∃ x, H x = tt ∧ ∀ y, y < x → ¬ H y = tt) ∧
    (∀ H : L → Bit.{u}, (∃ x, H x = tt) → ∃ x, H x = tt ∧ ∀ y, y < x → ¬ H y = tt) ∧
    (∀ b : L, ∀ g : {x // x < b} → L, ∃ d, ∀ j y, g j = y → y < d) ∧
    (∃ b : L, ∀ s : Finset L, ∃ x, x < b ∧ x ∉ s) ∧
    (∀ b : L, ∃ d : L, ∃ E : {x // x < d} × {x // x < b} → Bit.{u}, ∀ H : {x // x < b} → Bit.{u}, ∃ j, ∀ x s, H x = s → E (j, x) = s) ∧
    (∃ R : K × L → Bit.{u}, ∀ y y' : K, y ≠ y' → ∃ x : L, ∃ b : Bit.{u}, R (y, x) = b ∧ ¬ R (y', x) = b) ∧
    ∃ g : B → Bit.{u}, (∃ _ : D.Fr 3, True) ∧
      (∀ n : ULift.{u} ℕ, ∀ σ : D.Fr n.down,
        (∀ y, y ∈ D.X _ σ → LimW L (D.X _ σ) y → ∀ b : L, ∀ z : {x // x < b} → K, (∀ j u, z j = u → u ∈ D.X _ σ ∧ u ≠ y) →
          ∀ d : L, ∀ r : Finset K × L → Bit.{u}, ∃ w, (w ∈ D.X _ σ ∧ w < y) ∧ (∀ j u, z j = u → u ≠ w ∧ (u < w ↔ u < y)) ∧
            ∀ v : Finset K, v.card ≤ 2 → (∀ u, u ∈ v ∧ u ≠ y → ∃ j, z j = u) → ∀ x, x < d → ∃ s, g (D.pt _ σ (insert w v) x) = s ∧ r (v, x) = s) ∧
        ∃ y, y ∈ D.X _ σ ∧ LimW L (D.X _ σ) y) ∧
      ∀ n : ULift.{u} ℕ, ∀ σ : D.Fr (n.down + 1), (stepF (V := Fn) D g n.down σ).holds := Iff.rfl

end Erdos1167
