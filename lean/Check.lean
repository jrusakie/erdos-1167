import Erdos1167

/-!
Run `lake env lean Check.lean` after `lake build`. This file restates the main theorems, and it prints the axioms on which they depend.
The expected answer is `[propext, Classical.choice, Quot.sound]` each time (17 times). It also prints the main definitions.
-/

open Cardinal Set Combinatorics
universe u
namespace Erdos1167

/-! ### The statement of the problem (compare with `erdos_1167` in Formal Conjectures) -/

example : Statement.{u} ↔
    ∀ (r : ℕ), 2 ≤ r →
    ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam →
    ∀ (γ : Ordinal.{u}), 2 ≤ γ →
    ∀ (κ : γ.ToType → Cardinal.{u}), (∀ α, (r : Cardinal.{u}) < κ α) →
      cardinalPartitionRel ((2 : Cardinal.{u}) ^ lam) (r + 1) γ (fun α => κ α + 1) →
      cardinalPartitionRel lam r γ κ := Iff.rfl

/-! ### Theorem B -/

example (hG : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → 2 ^ c = Order.succ c) (hsq : ∀ κ : Cardinal.{u}, Singular κ → Square κ) : Statement.{u} :=
  statement_of_gch_of_square hG hsq

#print axioms statement_of_gch_of_square

/-! ### The definitions in the statements below (the full list is in `README.md`) -/

#print PName
#print PName.Val
#print Cond
#print Cond.Dec
#print IsFrame
#print SamePos
#print HighCof
#print ForcesCaptures
#print CohenExtension
#print SupercompactUpTo
#print Forces
#print MagidorExtension

/-! ### Theorem A, applied in `V₀` -/

variable {K L B W W' : Type u} [LinearOrder K] [WellFoundedLT K] [LinearOrder L] [WellFoundedLT L] [LinearOrder W] [WellFoundedLT W]
  [LinearOrder W'] [WellFoundedLT W']

/-- the Cohen forcing is `lam`-directed closed -/
example (hL : (#L).IsRegular) (D : Set (Cond B #L)) (hD : #D < #L) (hdir : ∀ p ∈ D, ∀ q ∈ D, ∃ r ∈ D, r ≤ p ∧ r ≤ q) :
    ∃ q : Cond B #L, ∀ p ∈ D, q ≤ p := directed_closed hL D hD hdir

/-- there are frames -/
example (hW : ℵ₀ ≤ #W) (hWi : ∀ a : W, #(Iio a) < #W) (hWK : #W ≤ #K) (hWB : #W ≤ #B) (hLB : #L ≤ #B) :
    ∃ (_ : W ↪o K) (pt : Finset W → L → B), IsFrame pt := by
  obtain ⟨⟨f, pt⟩, h⟩ := frames_nonempty (K := K) (L := L) (B := B) hW hWi hWK hWB hLB
  exact ⟨f, pt, h⟩

/-- there are points of cofinality `lam` -/
example (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L) (hW : (#W).IsRegular) (hWi : ∀ a : W, #(Iio a) < #W) (hLW : #L < #W) (η : W) :
    ∃ y, η < y ∧ ∀ Z ⊆ Iio y, #Z < #L → ∃ w < y, ∀ z ∈ Z, z < w := exists_highCof_gt hL hLi hW hWi hLW η

/-- genericity of the system given by a frame -/
example (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L) (pt : Finset W → L → B) (hpt : IsFrame pt) (y : W) (hy : HighCof L y)
    (Z : Set W) (hyZ : y ∉ Z) (hZ : #Z < #L) (d : L) (r : Finset W → L → Prop) (p : Cond B #L) :
    ∃ q ≤ p, ∃ w < y, SamePos Z w y ∧ ∀ v : Finset W, ↑v ⊆ insert y Z → v.card ≤ 2 → ∀ x < d, q.Dec (pt (insert w v) x) (r v x) :=
  forces_isGen hL hLi pt hpt y hy Z hyZ hZ d r p

/-- the generic function gives different subsets of `lam` for different elements of `K` -/
example (hL : ℵ₀ ≤ #L) (row : K × L ↪ B) {y y' : K} (hne : y ≠ y') (p : Cond B #L) :
    ∃ q ≤ p, ∃ (x : L) (r : Prop), q.Dec (row (y, x)) r ∧ q.Dec (row (y', x)) (¬ r) := ground_rows hL row hne p

/-- after thinning out, a given function of the extension is captured -/
example (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L)
    {ν ν' : Cardinal.{u}} (hν : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #L) ≤ ν) (hνν : expn ν 5 ≤ ν')
    (hW : #W = Order.succ ν') (hWi : ∀ a : W, #(Iio a) < #W) (hW' : #W' = Order.succ ν) (hWi' : ∀ a : W', #(Iio a) < #W')
    (s : (W ↪o K) × (Finset W → L → B)) (hs : IsFrame s.2) (F : Finset K → L → PName (Cond B #L) L) :
    ∃ s' : (W' ↪o K) × (Finset W' → L → B), IsFrame s'.2 ∧ ∃ i : ℕ → L → L,
      (∀ m, Function.Injective (i m)) ∧
      (∀ ξ, ∃ η, HighCof L η ∧ s'.1 ξ = s.1 η) ∧
      (∀ (v : Finset W') (u : Finset W), v.card ≤ 3 → u.map s.1.toEmbedding = v.map s'.1.toEmbedding →
        ∀ x, s.2 u x = s'.2 v (i v.card x)) ∧
      ForcesCaptures s'.2 (fun t a => F (t.map s'.1.toEmbedding) a) :=
  ground_step hL hω hLi hLs hν hνν hW hWi hW' hWi' s hs F

#print axioms directed_closed
#print axioms frames_nonempty
#print axioms exists_highCof_gt
#print axioms forces_isGen
#print axioms ground_rows
#print axioms ground_step

/-! ### Theorem A, applied in `V` -/

example (E : CohenExtension K L B) (hsc : SupercompactUpTo (Order.succ (bethOmega #L)) L) (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L)
    (hLs : ∀ c < #L, 2 ^ c < #L) :
    #K ≤ 2 ^ #L ∧ ∃ μ : Cardinal.{u}, ℵ₀ < μ ∧ μ < #L ∧ μ.ord.cof = ℵ₀ ∧ 2 ^ μ = Order.succ μ ∧
      ∃ C : CoherentSeq L (Order.succ μ).ord.ToType,
        ∀ (o : Colour.{u}) (c : Finset K → PName (C.Cnd ⊤) Colour.{u}) (p₀ : C.Cnd ⊤), ∃ p ≤ p₀, Forces (L := L) c o p :=
  theorem_V E hsc hL hω hLi hLs

variable {I : Type u} [LinearOrder I] [WellFoundedLT I]

/-- no new functions from `chi` to sets of size at most `2 ^ chi` -/
example (C : CoherentSeq L I) {S : Type u} (hS : #S ≤ 2 ^ #I) (τ : I → PName (C.Cnd ⊤) S) (p : C.Cnd ⊤) :
    ∃ p' ≤ p, ∀ i, ∃ s, (τ i).Val p' s := CoherentSeq.dense_decide hS ⊤ τ p

/-- `lam` remains a limit cardinal -/
example (C : CoherentSeq L I) [Nonempty I] (hω : ℵ₀ < #L) (b : L) (p : C.Cnd ⊤) :
    ∃ p' ≤ p, ∃ d : L, #(Iio b) < #(Iio d) ∧ ∀ τ : Iio b → PName (C.Cnd ⊤) (Iio d), ∀ q ≤ p', ∃ r ≤ q, ∃ s : Iio d, ∀ j, ∀ r' ≤ r, ¬ (τ j).forces r' s :=
  CoherentSeq.limit_cardinal hω b p

/-- Magidor's forcing is not empty, and has at most `2 ^ lam` conditions -/
example (C : CoherentSeq L I) (hL : ℵ₀ ≤ #L) : Nonempty (C.Cnd ⊤) ∧ #(C.Cnd ⊤) ≤ 2 ^ #L := ⟨C.nonempty_cnd, C.mk_cnd_top_le hL⟩

/-- the generic club -/
example (C : CoherentSeq L I) [Nonempty I] (hI : ℵ₀ < #I) (hIi : ∀ i : I, #(Iio i) < #I) :
    ∃ pt : C.Cnd ⊤ → L → I → Prop, (∀ p p' a i, p' ≤ p → pt p a i → pt p' a i) ∧
      (∀ p a a' i i', pt p a i → pt p a' i' → (a < a' ↔ i < i')) ∧
      (∀ p i, ∃ p' ≤ p, ∃ a, pt p' a i) ∧ (∀ p b, ∃ p' ≤ p, ∃ a i, pt p' a i ∧ b < a) := CoherentSeq.exists_club hI hIi

#print axioms theorem_V
#print axioms CoherentSeq.dense_decide
#print axioms CoherentSeq.limit_cardinal
#print axioms CoherentSeq.exists_club
#print axioms CoherentSeq.nonempty_cnd
#print axioms CoherentSeq.mk_cnd_top_le

/-! ### Theorem A, applied in `W` -/

example {Γ P : Type u} [Preorder P] (E : MagidorExtension K L I Γ P) (e : Γ ≃ Option (ULift.{u} ℕ)) (hK : #K ≤ 2 ^ #L)
    {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) (hcof : μ.ord.cof = ℵ₀) (h2 : 2 ^ μ = Order.succ μ) (hI : #I = Order.succ μ)
    (hIi : ∀ i : I, #(Iio i) < #I) : ¬ Statement.{u} := E.not_statement e hK hμ hcof h2 hI hIi

/-- the two relations; `targets a b` is `(a, b, b, b, …)`, indexed by `ω` -/
example {Γ P : Type u} [Preorder P] (E : MagidorExtension K L I Γ P) (e : Γ ≃ Option (ULift.{u} ℕ)) (hK : #K ≤ 2 ^ #L)
    {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) (hcof : μ.ord.cof = ℵ₀) (h2 : 2 ^ μ = Order.succ μ) (hI : #I = Order.succ μ)
    (hIi : ∀ i : I, #(Iio i) < #I) :
    ℵ₀ < #L ∧ (#L).ord.cof < #L ∧ (∀ c < #L, Order.succ c < #L) ∧
      ¬ cardinalPartitionRel #L 2 Ordinal.omega0 (targets #L 3) ∧ cardinalPartitionRel (2 ^ #L) 3 Ordinal.omega0 (targets #L 4) :=
  E.relations e hK hμ hcof h2 hI hIi

#print axioms MagidorExtension.relations
#print axioms MagidorExtension.not_statement

/-! ### The control of the two passages (sections 4.4 and 5.3 of `proof.md`); the statements are in `Passages.lean` -/

#print axioms Passages.exists_cohenExtension
#print axioms Passages.exists_magidorExtension

end Erdos1167
