import FirstOrder.Final

/-!
# Comparison with the textbook definitions

Three definitions of this project differ in form from the ones in textbooks. This file proves that the difference does not matter.

* `Add B c`: the partial functions from `B` to `2` with fewer than `c` arguments, ordered by reverse inclusion. `Cond B c` (`Erdos1167/Basic.lean`) consists of pairs of a domain
  and a total function. `denseIn_toAdd` compares the two; `forced_PhiV_add` is `forced_PhiV` for `Add B c`.
* `supercompactUpTo_of_one`: `SupercompactUpTo ρ L` speaks about all sets of size at most `ρ`. It is enough to have an ultrafilter as in `NormalFine` for one set of size at least `ρ`.
* `JensenSquare κ`: Jensen's `□_κ`, with ordinals, and with the clause "`cf α < κ` implies that the order type of `C α` is less than `κ`". `square_of_jensen` derives `Square κ` for singular `κ`.
-/

open Cardinal Set
universe u
namespace Erdos1167.Textbook
open Fm PName FO

/-! ### The Cohen forcing -/

/-- Partial functions from `B` to `2` with fewer than `c` arguments. -/
@[ext] structure Add (B : Type u) (c : Cardinal.{u}) where
  f : B → Option Bool
  small : #{b // f b ≠ none} < c

/-- `p ≤ q` if `p` extends `q`. -/
instance (B : Type u) (c : Cardinal.{u}) : PartialOrder (Add B c) where
  le p q := ∀ b i, q.f b = some i → p.f b = some i
  le_refl _ _ _ h := h
  le_trans _ _ _ h h' b i hi := h b i (h' b i hi)
  le_antisymm p q h h' := by
    ext b i
    exact ⟨h' b i, h b i⟩

open Classical in
/-- The partial function that belongs to a condition of `Cond B c`. -/
noncomputable def toAdd {B : Type u} {c : Cardinal.{u}} (p : Cond B c) : Add B c where
  f b := if b ∈ p.dom then some (decide (p.val b)) else none
  small := by
    refine lt_of_le_of_lt (mk_subtype_mono fun b hb => ?_) p.small
    by_contra h
    exact hb (ite_eq_right h)

/-- The two forcings are the same, except that conditions of `Cond` with the same partial function are identified. -/
theorem denseIn_toAdd {B : Type u} {c : Cardinal.{u}} : DenseIn (toAdd : Cond B c → Add B c) := by
  classical
  have hsurj : ∀ q : Add B c, ∃ p : Cond B c, q = toAdd p := fun q => by
    refine ⟨⟨{b | q.f b ≠ none}, q.small, fun b => q.f b = some true⟩, ?_⟩
    ext b i
    by_cases h : q.f b = none
    · simp [toAdd, h]
    · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h
      cases j <;> simp [toAdd, hj]
  refine ⟨fun {p q} => ?_, fun {a q} _ => hsurj q, fun q => ?_⟩
  · constructor
    · intro h
      have key : ∀ b ∈ q.dom, b ∈ p.dom ∧ (p.val b ↔ q.val b) := fun b hb => by
        have h1 := h b (decide (q.val b)) (ite_eq_left hb)
        change (if b ∈ p.dom then some (decide (p.val b)) else none) = _ at h1
        by_cases hp : b ∈ p.dom
        · rw [ite_eq_left hp, Option.some_inj, decide_eq_decide] at h1
          exact ⟨hp, h1⟩
        · rw [ite_eq_right hp] at h1
          exact absurd h1 (by simp)
      exact ⟨fun b hb => (key b hb).1, fun b hb => (key b hb).2⟩
    · rintro ⟨h1, h2⟩ b i hi
      change (if b ∈ q.dom then some (decide (q.val b)) else none) = _ at hi
      change (if b ∈ p.dom then some (decide (p.val b)) else none) = _
      by_cases hq : b ∈ q.dom
      · rw [ite_eq_left hq] at hi
        rw [ite_eq_left (h1 hq), ← hi, Option.some_inj, decide_eq_decide]
        exact h2 b hq
      · rw [ite_eq_right hq] at hi
        exact absurd hi (by simp)
  · obtain ⟨p, rfl⟩ := hsurj q
    exact ⟨p, le_rfl⟩

/-- **`forced_PhiV` for the textbook forcing.** Every condition of `Add(ν₃(lam)⁺, lam)` forces `PhiV`. -/
theorem forced_PhiV_add {L : Type u} [LinearOrder L] [WellFoundedLT L] (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L) :
    (PhiV (cohenW #L 3) L (cohenW #L 3) (frameSystems (cohenW #L 3) L (cohenW #L 3) (cohenW #L))).Forced (Add (cohenW #L 3) #L) :=
  denseIn_toAdd.forced _ (forced_PhiV hL hω hLi hLs)

/-! ### Supercompactness for one set -/

/-- There is a normal, fine, `#L`-complete ultrafilter on the subsets of `X` of size less than `#L`. -/
def NormalFine (L X : Type u) : Prop :=
  ∃ D : Ultrafilter (Set X), CardinalInterFilter (D : Filter (Set X)) #L ∧
    (∀ᶠ x : Set X in (D : Filter (Set X)), #x < #L) ∧ (∀ a : X, ∀ᶠ x in (D : Filter (Set X)), a ∈ x) ∧
    ∀ B : X → Set (Set X), (∀ a, B a ∈ D) → ∀ᶠ x in (D : Filter (Set X)), ∀ a ∈ x, x ∈ B a

theorem supercompactUpTo_iff {ρ : Cardinal.{u}} {L : Type u} : SupercompactUpTo ρ L ↔ ∀ X : Type u, #X ≤ ρ → NormalFine L X := Iff.rfl

/-- An ultrafilter as in `NormalFine` for `X` gives one for every set that can be embedded into `X`. -/
theorem NormalFine.of_embedding {L X Y : Type u} (h : NormalFine L X) (e : Y ↪ X) : NormalFine L Y := by
  classical
  obtain ⟨D, hc, hs, hf, hn⟩ := h
  refine ⟨D.map fun x => e ⁻¹' x, ⟨fun S hS hSU => ?_⟩, ?_, fun a => hf (e a), fun B hB => ?_⟩
  · have : ∀ᶠ x in (D : Filter (Set X)), ∀ s : S, e ⁻¹' x ∈ s.1 := (Filter.eventually_cardinal_forall hS).2 fun s => hSU s.1 s.2
    exact this.mono fun x hx s hs => hx ⟨s, hs⟩
  · exact hs.mono fun x hx => (mk_preimage_of_injective e x e.injective).trans_lt hx
  · have h1 := hn (fun a => {x | ∀ b, e b = a → e ⁻¹' x ∈ B b}) fun a => by
      by_cases ha : ∃ b, e b = a
      · obtain ⟨b, rfl⟩ := ha
        refine Filter.mem_of_superset (hB b) fun x hx b' hb' => ?_
        rw [e.injective hb']
        exact hx
      · exact Filter.mem_of_superset Filter.univ_mem fun x _ b hb => absurd ⟨b, hb⟩ ha
    exact h1.mono fun x hx b hb => hx (e b) hb b rfl

/-- One set of size at least `ρ` is enough. -/
theorem supercompactUpTo_of_one {ρ : Cardinal.{u}} {L X : Type u} (hX : ρ ≤ #X) (h : NormalFine L X) : SupercompactUpTo ρ L := fun Y hY => by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 (hY.trans hX)
  exact h.of_embedding e

/-! ### Jensen's square -/

/-- `α` is a limit of elements of `A`. -/
def LimOf (α : Ordinal.{u}) (A : Set Ordinal.{u}) : Prop := α ≠ 0 ∧ ∀ β < α, ∃ γ ∈ A, β < γ ∧ γ < α

/-- **Jensen's `□_κ`** (*The fine structure of the constructible hierarchy*, 1972, §5): there is a sequence `C α`, `α < κ⁺` a limit ordinal, such that `C α` is closed and unbounded in `α`;
if `cf α < κ`, then the order type of `C α` is less than `κ`; and if `β < α` is a limit point of `C α`, then `C β = C α ∩ β`. -/
def JensenSquare (κ : Cardinal.{u}) : Prop :=
  ∃ C : Ordinal.{u} → Set Ordinal.{u}, ∀ α < (Order.succ κ).ord, Order.IsSuccLimit α →
    (C α ⊆ Iio α ∧ (∀ β < α, ∃ γ ∈ C α, β < γ) ∧ ∀ β < α, LimOf β (C α) → β ∈ C α) ∧
    (α.cof < κ → Ordinal.type (α := C α) (· < ·) < Ordinal.lift.{u + 1} κ.ord) ∧
    ∀ β < α, LimOf β (C α) → C β = C α ∩ Iio β

/-- If `κ` is singular, then `cf α < κ` for all limit ordinals `α < κ⁺`. So Jensen's principle implies the form that is used in this project. -/
theorem square_of_jensen {κ : Cardinal.{u}} (hκ : Singular κ) (h : JensenSquare κ) : Square κ := by
  obtain ⟨C, hC⟩ := h
  let X := (Order.succ κ).ord.ToType
  let o : X ≃o Iio (Order.succ κ).ord := Ordinal.ToType.mk.symm
  have olt : ∀ {s t : X}, (o s).1 < (o t).1 ↔ s < t := fun {s t} => o.lt_iff_lt
  have osurj : ∀ {t : X} {β : Ordinal.{u}}, β < (o t).1 → ∃ s : X, (o s).1 = β := fun {t β} hβ =>
    ⟨o.symm ⟨β, hβ.trans (o t).2⟩, by rw [OrderIso.apply_symm_apply]⟩
  have hlim : ∀ {t : X}, IsLimPt t univ → Order.IsSuccLimit (o t).1 := by
    rintro t ⟨⟨x, hx⟩, h2⟩
    refine Ordinal.isSuccLimit_iff.2 ⟨fun h0 => ?_, fun β hβ => ?_⟩
    · have h1 := olt.2 hx
      rw [h0] at h1
      exact not_lt_bot h1
    · obtain ⟨s, rfl⟩ := osurj hβ.lt
      obtain ⟨y, -, h3, h4⟩ := h2 s (olt.1 hβ.lt)
      exact hβ.2 (olt.2 h3) (olt.2 h4)
  have hpt : ∀ {s t : X}, s < t → C (o t).1 ⊆ Iio (o t).1 → (IsLimPt s {x | (o x).1 ∈ C (o t).1} ↔ LimOf (o s).1 (C (o t).1)) := by
    intro s t hst hsub
    constructor
    · rintro ⟨⟨x, hx⟩, h2⟩
      refine ⟨fun h0 => ?_, fun β hβ => ?_⟩
      · have h1 := olt.2 hx
        rw [h0] at h1
        exact not_lt_bot h1
      · obtain ⟨b, rfl⟩ := osurj hβ
        obtain ⟨y, h3, h4, h5⟩ := h2 b (olt.1 hβ)
        exact ⟨_, h3, olt.2 h4, olt.2 h5⟩
    · rintro ⟨h0, h2⟩
      refine ⟨?_, fun x hx => ?_⟩
      · obtain ⟨b, hb⟩ := osurj (pos_iff_ne_zero.2 h0)
        exact ⟨b, olt.1 (by rw [hb]; exact pos_iff_ne_zero.2 h0)⟩
      · obtain ⟨γ, h3, h4, h5⟩ := h2 _ (olt.2 hx)
        obtain ⟨y, rfl⟩ := osurj h5
        exact ⟨y, h3, olt.1 h4, olt.1 h5⟩
  refine ⟨fun t => {x | (o x).1 ∈ C (o t).1}, fun t ht => ?_⟩
  have hl := hlim ht
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hC _ (o t).2 hl
  have hcard : (o t).1.card ≤ κ := by
    have := (o t).2
    rw [mem_Iio, lt_ord] at this
    exact Order.lt_succ_iff.1 this
  have hcof : (o t).1.cof < κ := by
    refine lt_of_le_of_ne ((Ordinal.cof_le_card _).trans hcard) fun he => ?_
    have hr := isRegular_cof hl
    rw [he] at hr
    exact absurd hκ.2 (not_lt.2 hr.2)
  refine ⟨fun x hx => olt.1 (h1 hx), ⟨ht.1, fun x hx => ?_⟩, ?_, fun s hs hsl => ?_⟩
  · obtain ⟨γ, h6, h7⟩ := h2 _ (olt.2 hx)
    obtain ⟨y, rfl⟩ := osurj (h1 h6)
    exact ⟨y, h6, olt.1 h7, olt.1 (h1 h6)⟩
  · have h6 := (h4 hcof).le
    rw [← Ordinal.lift_le.{u + 1}]
    refine le_trans ?_ h6
    rw [← Ordinal.type_ulift]
    refine Ordinal.type_le_iff'.2 ⟨RelEmbedding.ofMonotone (fun x => ⟨(o x.down.1).1, x.down.2⟩) fun a b hab => ?_⟩
    exact olt.2 hab
  · have h6 := (hpt hs h1).1 hsl
    refine ⟨h3 _ (olt.2 hs) h6, ?_⟩
    ext x
    have h7 := h5 _ (olt.2 hs) h6
    change (o x).1 ∈ C (o s).1 ↔ (o x).1 ∈ C (o t).1 ∧ x < s
    rw [h7]
    exact and_congr_right fun _ => olt

/-- **The positive side with Jensen's principle.** If GCH and Jensen's `□_κ` hold for all singular `κ`, then the statement of problem 1167 is true. -/
theorem statement_of_gch_of_jensen (hG : GCH.{u}) (hsq : ∀ κ : Cardinal.{u}, Singular κ → JensenSquare κ) : Statement.{u} :=
  statement_of_gch_of_square hG fun κ hκ => square_of_jensen hκ (hsq κ hκ)

/-- The same for first-order proofs. -/
theorem not_refutable_of_jensen (hG : GCH.{u}) (hsq : ∀ κ : Cardinal.{u}, Singular κ → JensenSquare κ) :
    ¬ OAI.PartitionConsistency.Derives (OAI.PartitionConsistency.SetLanguage.ZF ∪ {OAI.PartitionConsistency.SetLanguage.AC}) Q.neg :=
  not_refutable hG fun κ hκ => square_of_jensen hκ (hsq κ hκ)

end Erdos1167.Textbook
