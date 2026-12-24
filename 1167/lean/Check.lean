import Enlace.ControlFinal
import Fragmento.Control
import Erdos1167
import FirstOrder.Final
import FirstOrder.Textbook

/-!
# The theorems of this project

Run `lake env lean Check.lean` after `lake build`. Every statement below is written out again and is proved by a reference to the theorem of the library, or by `Iff.rfl`
if it only unfolds a definition. So this file compiles only if the theorems say what is written here. At the end the axioms are printed.

The hypotheses are visible: there is no axiom for a large cardinal, for GCH or for a square principle, and no axiom that says something about forcing or about generic filters.
The original conditional statements follow the five new conclusions. See also Enlace.ControlFinal.
-/

open Erdos1167

#check @Erdos1167.Certificate.independence_of_zfc
#check @Erdos1167.Certificate.joint_relative_consistency
#check @Erdos1167.Certificate.positive_relative_consistency
#check @Erdos1167.Certificate.negative_relative_consistency
#check @Erdos1167.Certificate.positive_nonrefutability
#print axioms Certificate.independence_of_zfc
#print axioms Certificate.joint_relative_consistency
#print axioms Certificate.positive_relative_consistency
#print axioms Certificate.negative_relative_consistency
#print axioms Certificate.positive_nonrefutability

open Cardinal Set Filter Erdos1167
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula
universe u

/-! ### (a) The statement -/

/-- `Statement` is `erdos_1167` of Formal Conjectures. Here `cardinalPartitionRel` is unfolded too, so that only notions of Mathlib remain. The hypothesis is
`2 ^ lam → (κ α + 1)^{r+1}` and the conclusion is `lam → (κ α)^r`; the index `α` runs through a well-order of type `γ`. -/
example : Statement.{u} ↔
    ∀ (r : ℕ), 2 ≤ r →
    ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam →
    ∀ (γ : Ordinal.{u}), 2 ≤ γ →
    ∀ (κ : γ.ToType → Cardinal.{u}), (∀ α, (r : Cardinal.{u}) < κ α) →
      (∀ (A : Type u), #A = 2 ^ lam →
        ∀ col : {s : Finset A // s.card = r + 1} → γ.ToType,
          ∃ (i : γ.ToType) (H : Set A), #H = κ i + 1 ∧
            ∀ (s : Finset A) (hs : s.card = r + 1), (s : Set A) ⊆ H → col ⟨s, hs⟩ = i) →
      ∀ (A : Type u), #A = lam →
        ∀ col : {s : Finset A // s.card = r} → γ.ToType,
          ∃ (i : γ.ToType) (H : Set A), #H = κ i ∧
            ∀ (s : Finset A) (hs : s.card = r), (s : Set A) ⊆ H → col ⟨s, hs⟩ = i := Iff.rfl

/-! ### (b) The first-order sentence -/

/-- `FO.Q` is a sentence in the language of set theory (`FirstOrder/Sentence.lean`). In the universe of sets, that is, in Mathlib's `ZFSet` with its membership relation, it is
true if and only if the statement of Formal Conjectures is true. -/
example : Realize (fun x y : ZFSet.{u} => x ∈ y) Fin.elim0 FO.Q ↔ Statement.{u} := FO.faithful

/-! ### (c) The first extension -/

/-- Every condition of the Cohen forcing forces the formula `PhiV`. An element of `Cond B c` is a partial function from `B` to the truth values with fewer than `c` arguments, given
as a domain and a function whose values outside the domain do not matter. All hypotheses are visible: `L` is a well-order whose proper initial segments are smaller than `L`, and its size is regular, uncountable and a strong limit, that is, strongly
inaccessible. It is not assumed that `#L` is supercompact, measurable or weakly compact. -/
example : ∀ {L : Type u} [LinearOrder L] [WellFoundedLT L],
    (#L).IsRegular → ℵ₀ < #L → (∀ a : L, #(Iio a) < #L) → (∀ c < #L, 2 ^ c < #L) →
    (PhiV (cohenW #L 3) L (cohenW #L 3) (frameSystems (cohenW #L 3) L (cohenW #L 3) (cohenW #L))).Forced (Cond (cohenW #L 3) #L) := @forced_PhiV

/-! ### (d) The hypothesis of the negative side -/

#print FO.CohenSupercompact

/-- The same with `SupercompactUpTo` and `bethOmega` unfolded: the formula `PhiV` is true for some `K`, `L`, `B` and `D`, and there are normal fine measures on
`{x ⊆ X | #x < #L}` for all sets `X` of size at most `θ⁺`, where `θ` is the supremum of `#L`, `2 ^ #L`, `2 ^ 2 ^ #L`, …. The theorem `PhiV_holds_iff` in `Transfer/Main.lean`
writes out `(PhiV K L B D).Holds`. -/
example : FO.CohenSupercompact.{u} ↔
    ∃ (K L B : Type u) (_ : LinearOrder K) (_ : LinearOrder L) (D : Systems K L B),
      (PhiV K L B D).Holds ∧
      ∀ X : Type u, #X ≤ Order.succ (⨆ n : ℕ, (fun c : Cardinal.{u} => 2 ^ c)^[n] #L) →
        ∃ U : Ultrafilter (Set X),
          -- `U` is closed under intersections of fewer than `#L` sets
          CardinalInterFilter (U : Filter (Set X)) #L ∧
          -- almost every `x` has fewer than `#L` elements
          (∀ᶠ x : Set X in U, #x < #L) ∧
          -- every `a` belongs to almost every `x`
          (∀ a : X, ∀ᶠ x : Set X in U, a ∈ x) ∧
          -- diagonal intersections
          ∀ B : X → Set (Set X), (∀ a, B a ∈ U) → ∀ᶠ x : Set X in U, ∀ a ∈ x, x ∈ B a := Iff.rfl

/-! ### (e) The negative side: ZFC does not prove `Q`

`SetLanguage.ZF` and `SetLanguage.AC` are the usual axioms, `Derives` is a natural deduction calculus, and `Consistent T` means that no contradiction is derivable from `T`,
with any number of free variables (`vendor/OAI/SetTheory/PartitionConsistency/Logic/SetLanguage.lean` and `Proofs.lean`). The hypothesis is `FO.CohenSupercompact` in all three theorems. -/

/-- There is a countable structure in which the axioms of ZFC are true and `Q` is false. -/
example (h : ∃ (K L B : Type u) (_ : LinearOrder K) (_ : LinearOrder L) (D : Systems K L B),
      (PhiV K L B D).Holds ∧ SupercompactUpTo (Order.succ (bethOmega #L)) L) :
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop),
      (∀ φ ∈ SetLanguage.ZF ∪ {SetLanguage.AC}, Realize E Fin.elim0 φ) ∧ ¬ Realize E Fin.elim0 FO.Q := FO.exists_model h

/-- `Q` is not derivable from the axioms of ZFC. -/
example (h : ∃ (K L B : Type u) (_ : LinearOrder K) (_ : LinearOrder L) (D : Systems K L B),
      (PhiV K L B D).Holds ∧ SupercompactUpTo (Order.succ (bethOmega #L)) L) :
    ¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) FO.Q := FO.not_provable h

/-- ZFC and the negation of `Q` are consistent. -/
example (h : ∃ (K L B : Type u) (_ : LinearOrder K) (_ : LinearOrder L) (D : Systems K L B),
      (PhiV K L B D).Holds ∧ SupercompactUpTo (Order.succ (bethOmega #L)) L) :
    Consistent (SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {FO.Q.neg}) := FO.consistent_not_Q h

/-! ### (f) From "forced" to "true" inside one universe

This is not used in the paper. There the passage from "forced" to "true in the extension" is made by the forcing theorem and Proposition 3.2. -/

/-- A closed formula that every condition forces is true, if `G` is nonempty and directed, if `G` meets the dense sets in the list `sets`, if every name in `𝒩` has a value given
by `G`, and if every function between two types is the value of a name in `𝒩`. These properties of `G` and `𝒩` are hypotheses here. -/
example (Φ : Fm.Closed.{u}) {P : Type u} [Preorder P] {G : Set P} {𝒩 : ∀ X S : Type u, Set (X → PName P S)}
    (hne : G.Nonempty)
    (dir : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q)
    (total : ∀ X S, ∀ c ∈ 𝒩 X S, ∃ f : X → S, ∀ x, ∃ q ∈ G, (c x).forces q (f x))
    (onto : ∀ X S, ∀ f : X → S, ∃ c ∈ 𝒩 X S, ∀ x, ∃ q ∈ G, (c x).forces q (f x))
    (meets : ∀ D ∈ (Φ.fm (Fm.Sub 𝒩)).sets (Fm.subNm 𝒩), (∀ p, ∃ q ≤ p, q ∈ D) → ∃ p ∈ G, p ∈ D)
    (h : ∀ p, (Φ.fm (Fm.Sub 𝒩)).forced (Fm.subNm 𝒩) p) : Φ.Holds := holds_of_generic Φ hne dir total onto meets h

/-! ### (g) The positive side: ZFC does not refute `Q`

The hypotheses are GCH and Jensen's principle `□_κ` for all singular cardinals `κ`. -/

/-- `LimOf α A` means that `α` is a limit of elements of `A`. -/
example (α : Ordinal.{u}) (A : Set Ordinal.{u}) : Textbook.LimOf α A ↔ α ≠ 0 ∧ ∀ β < α, ∃ γ ∈ A, β < γ ∧ γ < α := Iff.rfl

/-- Jensen's `□_κ`, written out. For every limit ordinal `α < κ⁺` the set `C α` is closed and unbounded in `α`; its order type is less than `κ` if `cf α < κ`; and if `β < α` is a
limit of elements of `C α`, then `C β = C α ∩ β`. -/
example (κ : Cardinal.{u}) : Textbook.JensenSquare κ ↔
    ∃ C : Ordinal.{u} → Set Ordinal.{u}, ∀ α < (Order.succ κ).ord, Order.IsSuccLimit α →
      (C α ⊆ Iio α ∧ (∀ β < α, ∃ γ ∈ C α, β < γ) ∧ ∀ β < α, Textbook.LimOf β (C α) → β ∈ C α) ∧
      (α.cof < κ → Ordinal.type (α := C α) (· < ·) < Ordinal.lift.{u + 1} κ.ord) ∧
      ∀ β < α, Textbook.LimOf β (C α) → C β = C α ∩ Iio β := Iff.rfl

/-- The statement of Formal Conjectures follows from the two hypotheses, and `Q.neg` is not derivable from the axioms of ZFC. -/
example (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → 2 ^ c = Order.succ c)
    (square : ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ ∧ κ.ord.cof < κ → Textbook.JensenSquare κ) :
    Statement.{u} ∧ ¬ Derives (SetLanguage.ZF ∪ {SetLanguage.AC}) FO.Q.neg :=
  ⟨Textbook.statement_of_gch_of_jensen gch square, Textbook.not_refutable_of_jensen gch square⟩

/-! ### The axioms

Expected for each of the eight theorems: `[propext, Classical.choice, Quot.sound]`. -/

#print axioms FO.faithful
#print axioms forced_PhiV
#print axioms FO.exists_model
#print axioms FO.not_provable
#print axioms FO.consistent_not_Q
#print axioms holds_of_generic
#print axioms Textbook.statement_of_gch_of_jensen
#print axioms Textbook.not_refutable_of_jensen

/-! Additional finite and limit degree results -/
#check @Erdos1167.Certificate.Finite.independence
#print axioms Certificate.Finite.independence
#check @Erdos1167.Certificate.Finite.joint
#print axioms Certificate.Finite.joint
#check @Erdos1167.Certificate.Finite.negative
#print axioms Certificate.Finite.negative
#check @Erdos1167.Certificate.Finite.no_gch
#print axioms Certificate.Finite.no_gch
#check @Erdos1167.Certificate.Finite.retained
#print axioms Certificate.Finite.retained
#check @Erdos1167.Certificate.Finite.not_forced
#print axioms Certificate.Finite.not_forced
#check @Erdos1167.Certificate.Local.negative
#print axioms Certificate.Local.negative
#check @Erdos1167.Certificate.Local.joint
#print axioms Certificate.Local.joint
#check @Erdos1167.Certificate.Local.independence
#print axioms Certificate.Local.independence
