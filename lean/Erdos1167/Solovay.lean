import Erdos1167.Supercompact

/-!
# Solovay's theorem above a supercompact cardinal, and its reflection

Let `lam = #L` be supercompact and let `θ` be the supremum of `lam, 2 ^ lam, 2 ^ 2 ^ lam, …`. Solovay's argument gives
`(θ⁺) ^ ℵ₀ = θ⁺`, hence `2 ^ θ = θ⁺`. A normal fine measure on `P_lam (θ⁺)` reflects this to a cardinal `μ < lam` of
cofinality `ω` with `2 ^ μ = μ⁺`: for almost all `x` we can take the size of the trace on `x` of a set of size `θ`.
-/

open Cardinal Set Filter
universe u
namespace Erdos1167

namespace Solovay

/-! ### Normal fine measures -/

/-- `D` is a normal fine measure on the set of all subsets of `X` of size `< lam`. -/
structure NFM (lam : Cardinal.{u}) {X : Type u} (D : Ultrafilter (Set X)) : Prop where
  complete : CardinalInterFilter (D : Filter (Set X)) lam
  small : ∀ᶠ x : Set X in (D : Filter (Set X)), #x < lam
  fine : ∀ a : X, ∀ᶠ x in (D : Filter (Set X)), a ∈ x
  normal : ∀ B : X → Set (Set X), (∀ a, B a ∈ D) → ∀ᶠ x in (D : Filter (Set X)), ∀ a ∈ x, x ∈ B a

variable {lam : Cardinal.{u}} {X : Type u} {D : Ultrafilter (Set X)}

/-- Normality, for properties instead of sets. -/
theorem NFM.forall_mem (h : NFM lam D) {P : X → Set X → Prop}
    (hP : ∀ a, ∀ᶠ x in (D : Filter (Set X)), P a x) : ∀ᶠ x in (D : Filter (Set X)), ∀ a ∈ x, P a x :=
  h.normal (fun a => {x | P a x}) hP

/-- Normality, in the form of Fodor's lemma: a choice function is constant almost everywhere. -/
theorem NFM.fodor (h : NFM lam D) {g : Set X → X} (hg : ∀ᶠ x in (D : Filter (Set X)), g x ∈ x) :
    ∃ a, ∀ᶠ x in (D : Filter (Set X)), g x = a := by
  by_contra hcon
  have h1 : ∀ a, ∀ᶠ x in (D : Filter (Set X)), g x ≠ a := fun a =>
    Ultrafilter.eventually_not.2 (not_exists.1 hcon a)
  obtain ⟨x, h2, h3⟩ := (hg.and (h.forall_mem h1)).exists
  exact h3 _ h2 rfl

/-! ### Reflection -/

/-- The inequality `2 ^ #S ≤ #T` reflects to the traces of `S` and `T` on almost all `x`. -/
theorem NFM.two_power_le (h : NFM lam D) {S T : Set X} (hST : 2 ^ #S ≤ #T) :
    ∀ᶠ x in (D : Filter (Set X)), 2 ^ #(x ∩ S : Set X) ≤ #(x ∩ T : Set X) := by
  -- `T` enumerates all the subsets of `S`
  obtain ⟨e, he⟩ : ∃ e : T → Set S, Function.Surjective e := by
    rw [← mk_set] at hST
    obtain ⟨f⟩ := hST
    exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩
  -- the trace on `x` of any set is the trace of a set with an index in `x`
  have key : ∀ᶠ x in (D : Filter (Set X)), ∀ B : Set X, ∃ t : T, t.1 ∈ x ∧
      ∀ a : S, a.1 ∈ x → (a.1 ∈ B ↔ a ∈ e t) := by
    refine SCAux.eventually_forall_of_sections fun Z => ?_
    obtain ⟨t, ht⟩ := he {a : S | ∀ᶠ x in (D : Filter (Set X)), a.1 ∈ Z x}
    have h1 : ∀ᶠ x in (D : Filter (Set X)), ∀ a ∈ x, (a ∈ Z x ↔ ∀ᶠ y in (D : Filter (Set X)), a ∈ Z y) :=
      h.forall_mem fun a => SCAux.eventually_iff_eventually D fun x => a ∈ Z x
    filter_upwards [h1, h.fine t.1] with x h1 h2
    exact ⟨t, h2, fun a ha => by rw [h1 _ ha, ht]; rfl⟩
  filter_upwards [key] with x hx
  rw [← mk_set]
  refine mk_le_of_surjective (f := fun t : (x ∩ T : Set X) =>
    {a : (x ∩ S : Set X) | (⟨a.1, a.2.2⟩ : S) ∈ e ⟨t.1, t.2.2⟩}) fun B => ?_
  obtain ⟨t, ht, hB⟩ := hx (Subtype.val '' B)
  refine ⟨⟨t.1, ht, t.2⟩, Set.ext fun a => ?_⟩
  have h1 := hB ⟨a.1, a.2.2⟩ a.2.1
  exact h1.symm.trans (Subtype.val_injective.mem_set_image)

/-- If all the initial segments of `X` have size at most `#S`, then almost all `x` have size at most the successor
of the size of the trace of `S`. -/
theorem NFM.mk_le_succ [LinearOrder X] [WellFoundedLT X] (h : NFM lam D) {S : Set X}
    (hS : ∀ a : X, #(Iio a) ≤ #S) :
    ∀ᶠ x : Set X in (D : Filter (Set X)), #x ≤ Order.succ #(x ∩ S : Set X) := by
  have h0 : ∀ a : X, ∃ f : Iio a → S, Function.Injective f := fun a => by
    obtain ⟨f⟩ := hS a
    exact ⟨f, f.injective⟩
  choose f hf using h0
  -- almost all `x` are closed under the injections
  have h1 : ∀ᶠ x in (D : Filter (Set X)), ∀ a ∈ x, ∀ b ∈ x, ∀ hb : b < a, (f a ⟨b, hb⟩).1 ∈ x :=
    h.forall_mem fun a => h.forall_mem fun b => by
      by_cases hb : b < a
      · exact (h.fine (f a ⟨b, hb⟩).1).mono fun x hx _ => hx
      · exact Eventually.of_forall fun x hb' => absurd hb' hb
  filter_upwards [h1] with x hx
  by_contra hcon
  obtain ⟨a, ha⟩ := SCAux.exists_card_Iio (not_le.1 hcon)
  have h2 : #(Iio a) ≤ #(x ∩ S : Set X) := by
    refine mk_le_of_injective (f := fun b : Iio a => (⟨(f a.1 ⟨b.1.1, b.2⟩).1,
      hx a.1 a.2 b.1.1 b.1.2 b.2, (f a.1 ⟨b.1.1, b.2⟩).2⟩ : (x ∩ S : Set X))) fun b b' hb => ?_
    have h4 : (f a.1 ⟨b.1.1, b.2⟩).1 = (f a.1 ⟨b'.1.1, b'.2⟩).1 :=
      congrArg (fun z : (x ∩ S : Set X) => z.1) hb
    have h3 := hf a.1 (Subtype.ext h4)
    exact Subtype.ext (Subtype.ext (congrArg (fun z : Iio a.1 => z.1) h3))
  rw [ha] at h2
  exact absurd (Order.lt_succ _) (not_lt.2 h2)

/-! ### Solovay's theorem -/

section Count
variable [LinearOrder X] [WellFoundedLT X]

/-- Every small set `x` has a least strict upper bound `s x`, and we choose for every point `b` a small set `A b`
that is cofinal below `b`, if there is one. The set `A (s x)` depends only on the point `s x`, and it interleaves
with `x`. -/
theorem exists_code (hub : ∀ x : Set X, #x < lam → ∃ b, ∀ a ∈ x, a < b) (h0 : 0 < lam) :
    ∃ (s : Set X → X) (A : X → Set X), (∀ b, #(A b) < lam) ∧
      ∀ x : Set X, #x < lam → ∀ e ∈ x, ∃ a ∈ A (s x), e ≤ a ∧ ∃ b ∈ x, a ≤ b := by
  have hs : ∀ x : Set X, ∃ b, #x < lam → (∀ a ∈ x, a < b) ∧ ∀ c < b, ∃ a ∈ x, c ≤ a := fun x => by
    by_cases hx : #x < lam
    · obtain ⟨b, hb, hmin⟩ := (wellFounded_lt (α := X)).has_min {b | ∀ a ∈ x, a < b} (hub x hx)
      refine ⟨b, fun _ => ⟨hb, fun c hc => ?_⟩⟩
      by_contra hcon
      exact hmin c (fun a ha => lt_of_not_ge fun hca => hcon ⟨a, ha, hca⟩) hc
    · obtain ⟨b, -⟩ := hub ∅ (by simpa using h0)
      exact ⟨b, fun h => absurd h hx⟩
  choose s hs using hs
  have hA : ∀ b : X, ∃ A : Set X, #A < lam ∧ ((∃ x : Set X, #x < lam ∧ s x = b) →
      (∀ a ∈ A, a < b) ∧ ∀ c < b, ∃ a ∈ A, c ≤ a) := fun b => by
    by_cases hb : ∃ x : Set X, #x < lam ∧ s x = b
    · obtain ⟨x, hx, rfl⟩ := hb
      exact ⟨x, hx, fun _ => hs x hx⟩
    · exact ⟨∅, by simpa using h0, fun h => absurd h hb⟩
  choose A hA1 hA2 using hA
  refine ⟨s, A, hA1, fun x hx e he => ?_⟩
  obtain ⟨h1, h2⟩ := hA2 (s x) ⟨x, hx, rfl⟩
  obtain ⟨a, ha, hea⟩ := h2 e ((hs x hx).1 e he)
  exact ⟨a, ha, hea, (hs x hx).2 a (h1 a ha)⟩

omit [WellFoundedLT X] in
/-- For every `e` there is an interval `[e, g e]` that meets almost all the sets `A (s x)`. -/
theorem NFM.exists_interval (h : NFM lam D) {s : Set X → X} {A : X → Set X}
    (hA : ∀ x : Set X, #x < lam → ∀ e ∈ x, ∃ a ∈ A (s x), e ≤ a ∧ ∃ b ∈ x, a ≤ b) :
    ∃ g : X → X, ∀ e, ∀ᶠ x in (D : Filter (Set X)), ∃ a ∈ A (s x), e ≤ a ∧ a ≤ g e := by
  have h1 : ∀ e : X, ∃ g, ∀ᶠ x in (D : Filter (Set X)), ∃ a ∈ A (s x), e ≤ a ∧ a ≤ g := fun e => by
    have : Nonempty X := ⟨e⟩
    have h2 : ∀ᶠ x in (D : Filter (Set X)), ∃ b, b ∈ x ∧ ∃ a ∈ A (s x), e ≤ a ∧ a ≤ b := by
      filter_upwards [h.small, h.fine e] with x hx he
      obtain ⟨a, ha, hea, b, hb, hab⟩ := hA x hx e he
      exact ⟨b, hb, a, ha, hea, hab⟩
    obtain ⟨k, hk⟩ := h2.choice
    obtain ⟨b, hb⟩ := h.fodor (hk.mono fun _ h => h.1)
    exact ⟨b, (hk.and hb).mono fun x hx => hx.2 ▸ hx.1.2⟩
  choose g hg using h1
  exact ⟨g, hg⟩

/-- There is a sequence `t` of length `X` such that the intervals `[t i, g (t i)]` are disjoint and increasing. -/
theorem exists_disjoint (hub : ∀ x : Set X, #x < #X → ∃ b, ∀ a ∈ x, a < b) (hI : ∀ a : X, #(Iio a) < #X)
    (g : X → X) : ∃ t : X → X, ∀ i, ∀ j < i, g (t j) < t i := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨id, fun i => isEmptyElim i⟩
  refine SCAux.exists_rec (J := X) (β := X) (fun i f b => ∀ j < i, g (f j) < b) ?_ ?_
  · intro i f f' b hf h j hj
    rw [← hf j hj]
    exact h j hj
  · intro i f _
    obtain ⟨b, hb⟩ := hub ((fun j => g (f j)) '' Iio i) (mk_image_le.trans_lt (hI i))
    exact ⟨b, fun j hj => hb _ ⟨j, hj, rfl⟩⟩

omit [WellFoundedLT X] in
/-- A set `A` meets at most `#A` of the disjoint intervals. -/
theorem mk_meet_le {g t : X → X} (ht : ∀ i, ∀ j < i, g (t j) < t i) (A : Set X) :
    #{i : X | ∃ a ∈ A, t i ≤ a ∧ a ≤ g (t i)} ≤ #A := by
  choose k hk1 hk2 hk3 using fun i : {i : X | ∃ a ∈ A, t i ≤ a ∧ a ≤ g (t i)} => i.2
  refine mk_le_of_injective (f := fun i => (⟨k i, hk1 i⟩ : A)) fun i j hij => ?_
  have hij : k i = k j := congrArg (fun z : A => z.1) hij
  have key : ∀ i j, k i = k j → ¬ i.1 < j.1 := fun i j hij hlt =>
    absurd ((hk2 j).trans (hij ▸ hk3 i)) (not_le.2 (ht _ _ hlt))
  exact Subtype.ext (le_antisymm (not_lt.1 (key j i hij.symm)) (not_lt.1 (key i j hij)))

end Count

/-- If every sequence in `X` lies in one of `#X` sets of size `< lam`, then there are at most `#X` sequences. -/
theorem mk_nat_fun_le_of_cover (hω : ℵ₀ < lam) (hlam : ∀ c < lam, 2 ^ c < lam) (hX : lam ≤ #X) {M : X → Set X}
    (hM : ∀ b, #(M b) < lam) (hc : ∀ f : ℕ → X, ∃ b, ∀ n, f n ∈ M b) : #(ℕ → X) ≤ #X := by
  have h1 : ∀ b, #(ℕ → M b) ≤ lam := fun b => by
    calc #(ℕ → M b) = #(M b) ^ ℵ₀ := by simp
      _ ≤ (2 ^ #(M b)) ^ ℵ₀ := power_le_power_right (cantor _).le
      _ = 2 ^ (#(M b) * ℵ₀) := (power_mul).symm
      _ ≤ lam := (hlam _ (mul_lt_of_lt hω.le (hM b) hω)).le
  calc #(ℕ → X) ≤ #(Σ b : X, (ℕ → M b)) := by
        refine mk_le_of_surjective (f := fun p : (Σ b : X, (ℕ → M b)) => fun n => (p.2 n).1) fun f => ?_
        obtain ⟨b, hb⟩ := hc f
        exact ⟨⟨b, fun n => ⟨f n, hb n⟩⟩, rfl⟩
    _ = Cardinal.sum fun b : X => #(ℕ → M b) := mk_sigma _
    _ ≤ Cardinal.sum fun _ : X => lam := sum_le_sum _ _ h1
    _ = #X * lam := sum_const' _ _
    _ = #X := mul_eq_left (hω.le.trans hX) hX (aleph0_pos.trans hω).ne'

/-- **Solovay's theorem**: if `#X ≥ lam` is regular and there is a normal fine measure on `P_lam X`, then there are
at most `#X` sequences in `X`. -/
theorem NFM.mk_nat_fun_le [LinearOrder X] [WellFoundedLT X] (h : NFM lam D) (hω : ℵ₀ < lam)
    (hlam : ∀ c < lam, 2 ^ c < lam) (hX : lam ≤ #X) (hcof : Order.cof X = #X) (hI : ∀ a : X, #(Iio a) < #X) :
    #(ℕ → X) ≤ #X := by
  have hub : ∀ x : Set X, #x < #X → ∃ b, ∀ a ∈ x, a < b := fun x hx =>
    not_isCofinal_iff.1 fun hc => absurd (Order.cof_le hc) (not_le.2 (hcof.symm ▸ hx))
  obtain ⟨s, A, hA1, hA2⟩ := exists_code (lam := lam) (fun x hx => hub x (hx.trans_le hX)) (aleph0_pos.trans hω)
  obtain ⟨g, hg⟩ := h.exists_interval hA2
  obtain ⟨t, ht⟩ := exists_disjoint hub hI g
  refine mk_nat_fun_le_of_cover hω hlam hX (M := fun b => {i : X | ∃ a ∈ A b, t i ≤ a ∧ a ≤ g (t i)})
    (fun b => (mk_meet_le ht (A b)).trans_lt (hA1 b)) fun f => ?_
  have := h.complete
  have := CardinalInterFilter.toCountableInterFilter (D : Filter (Set X)) hω
  obtain ⟨x, hx⟩ := (eventually_countable_forall.2 fun n => hg (t (f n))).exists
  exact ⟨s x, hx⟩

/-! ### Cardinal arithmetic -/

/-- If `2 ^ t n ≤ c` for all `n`, then `2 ^ sup t n ≤ c ^ ℵ₀`. -/
theorem two_power_iSup_le {t : ℕ → Cardinal.{u}} {c : Cardinal.{u}} (ht : ∀ n, 2 ^ t n ≤ c) :
    2 ^ (⨆ n, t n) ≤ c ^ (ℵ₀ : Cardinal.{u}) := by
  calc (2 : Cardinal.{u}) ^ (⨆ n, t n) ≤ 2 ^ Cardinal.sum t := power_le_power_left two_ne_zero (iSup_le_sum t)
    _ = Cardinal.prod fun n => 2 ^ t n := power_sum _ _
    _ ≤ Cardinal.prod fun _ : ℕ => c := prod_le_prod _ _ ht
    _ = c ^ (ℵ₀ : Cardinal.{u}) := by simp

/-- The size of a countable union, if one of the sets is infinite. -/
theorem mk_iUnion_eq_iSup {S : ℕ → Set X} {n : ℕ} (hn : ℵ₀ ≤ #(S n)) : #(⋃ n, S n) = ⨆ n, #(S n) := by
  refine le_antisymm ?_ iSup_mk_le_mk_iUnion
  have h1 : ℵ₀ ≤ ⨆ n, #(S n) := hn.trans (le_ciSup (f := fun n => #(S n)) (bddAbove_of_small) n)
  have h2 := mk_iUnion_le_lift S
  simp only [mk_nat, lift_aleph0, lift_uzero] at h2
  exact h2.trans_eq (mul_eq_right h1 h1 aleph0_ne_zero)

/-- The supremum of a strictly increasing sequence of cardinals has cofinality `ω`. -/
theorem cof_iSup_nat {m : ℕ → Cardinal.{u}} (hm : StrictMono m) : (⨆ n, m n).ord.cof = ℵ₀ := by
  rw [Ordinal.iSup_ord]
  simpa using Ordinal.lift_cof_iSup (f := fun n => (m n).ord) (ord_strictMono.comp hm)

/-- The computation for one typical set `x`. -/
theorem exists_mu_of_trace {x : Set X} {S : ℕ → Set X} (hx : #x < lam)
    (h0 : 2 ^ (ℵ₀ : Cardinal.{u}) < #(x ∩ S 0 : Set X))
    (h1 : ∀ n, 2 ^ #(x ∩ S n : Set X) ≤ #(x ∩ S (n + 1) : Set X))
    (h2 : 2 ^ #(x ∩ ⋃ n, S n : Set X) ≤ #x) (h3 : #x ≤ Order.succ #(x ∩ ⋃ n, S n : Set X)) :
    ∃ μ : Cardinal.{u}, 2 ^ (ℵ₀ : Cardinal.{u}) < μ ∧ μ < lam ∧ μ.ord.cof = ℵ₀ ∧ 2 ^ μ = Order.succ μ := by
  have hμ : #(x ∩ ⋃ n, S n : Set X) = ⨆ n, #(x ∩ S n : Set X) := by
    rw [inter_iUnion]
    exact mk_iUnion_eq_iSup (S := fun n => x ∩ S n) (n := 0) ((cantor _).trans h0).le
  have hm : StrictMono fun n => #(x ∩ S n : Set X) :=
    strictMono_nat_of_lt_succ fun n => (cantor _).trans_le (h1 n)
  refine ⟨#(x ∩ ⋃ n, S n : Set X), ?_, (mk_le_mk_of_subset inter_subset_left).trans_lt hx, ?_, ?_⟩
  · exact h0.trans_le (mk_le_mk_of_subset (inter_subset_inter_right _ (subset_iUnion S 0)))
  · rw [hμ]
    exact cof_iSup_nat hm
  · exact le_antisymm (h2.trans h3) (Order.succ_le_of_lt (cantor _))

end Solovay

/-- `ℶ_ω(c)`, the supremum of `c, 2 ^ c, 2 ^ 2 ^ c, …`. -/
noncomputable def bethOmega (c : Cardinal.{u}) : Cardinal.{u} := ⨆ n : ℕ, (fun c => 2 ^ c)^[n] c

theorem iterate_le_bethOmega (c : Cardinal.{u}) (n : ℕ) : (fun c : Cardinal.{u} => 2 ^ c)^[n] c ≤ bethOmega c :=
  le_ciSup (f := fun n : ℕ => (fun c : Cardinal.{u} => 2 ^ c)^[n] c) (bddAbove_of_small) n

set_option linter.unusedVariables false in
open Solovay in
/-- Let `lam = #L` be uncountable and a strong limit, and supercompact up to `ℶ_ω(lam)⁺`. Then there is a cardinal `μ < lam` of cofinality `ω` with `2 ^ ℵ₀ < μ` and `2 ^ μ = μ⁺`
(Solovay's theorem on the singular cardinals hypothesis above a supercompact cardinal, and reflection). The hypotheses `hL` (`lam` is regular) and `hLi` are not used in the proof. -/
theorem SupercompactUpTo.exists_mu {L : Type u} [LinearOrder L] [WellFoundedLT L] (hsc : SupercompactUpTo (Order.succ (bethOmega #L)) L) (hL : (#L).IsRegular)
    (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L) :
    ∃ μ : Cardinal.{u}, 2 ^ (ℵ₀ : Cardinal.{u}) < μ ∧ μ < #L ∧ μ.ord.cof = ℵ₀ ∧ 2 ^ μ = Order.succ μ := by
  -- the strong limit cardinal `θ ≥ lam` of cofinality `ω`
  let t : ℕ → Cardinal.{u} := fun n => (fun c => 2 ^ c)^[n] #L
  have ht : ∀ n, 2 ^ t n = t (n + 1) := fun n => (Function.iterate_succ_apply' (fun c => 2 ^ c) n #L).symm
  let θ : Cardinal.{u} := bethOmega #L
  have htθ : ∀ n, t n ≤ θ := iterate_le_bethOmega _
  have hθω : ℵ₀ ≤ θ := hω.le.trans (htθ 0)
  -- the well-order `X` of type `θ⁺`
  let X : Type u := (Order.succ θ).ord.ToType
  have hX : #X = Order.succ θ := mk_ord_toType _
  have hθX : θ ≤ #X := (Order.le_succ θ).trans_eq hX.symm
  have hcof : Order.cof X = #X := by
    rw [hX, Ordinal.cof_toType, (isRegular_succ hθω).cof_ord]
  have hI : ∀ a : X, #(Iio a) < #X := fun a => mk_Iio_lt a (by simp [X])
  obtain ⟨D, hC, hs, hF, hN⟩ := hsc X hX.le
  have h : NFM #L D := ⟨hC, hs, hF, hN⟩
  -- Solovay's theorem: `2 ^ θ ≤ θ⁺`
  have h2θ : 2 ^ θ ≤ #X := by
    calc 2 ^ θ ≤ #X ^ (ℵ₀ : Cardinal.{u}) := two_power_iSup_le fun n => (ht n).trans_le ((htθ _).trans hθX)
      _ = #(ℕ → X) := by simp
      _ ≤ #X := h.mk_nat_fun_le hω hLs ((htθ 0).trans hθX) hcof hI
  -- sets `S n` of size `t n`, whose union has size `θ`
  have hS : ∀ n, ∃ S : Set X, #S = t n := fun n => le_mk_iff_exists_set.1 ((htθ n).trans hθX)
  choose S hS using hS
  have hT : #(⋃ n, S n) = θ := by
    rw [mk_iUnion_eq_iSup (n := 0) ((hS 0).symm ▸ hω.le)]
    simp only [hS]
    rfl
  -- almost all `x` contain a fixed subset of `S 0` of size `2 ^ 2 ^ ℵ₀`
  have hc : (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) < #L := hLs _ (hLs _ hω)
  obtain ⟨R, hRS, hR⟩ := le_mk_iff_exists_subset.1 (hc.le.trans_eq (hS 0).symm)
  have h0 : ∀ᶠ x in (D : Filter (Set X)), ∀ a : R, a.1 ∈ x :=
    (eventually_cardinal_forall (hR.trans_lt hc)).2 fun a => h.fine a.1
  have h1 : ∀ᶠ x in (D : Filter (Set X)), ∀ n, 2 ^ #(x ∩ S n : Set X) ≤ #(x ∩ S (n + 1) : Set X) := by
    have := CardinalInterFilter.toCountableInterFilter (D : Filter (Set X)) hω
    exact eventually_countable_forall.2 fun n => h.two_power_le (by rw [hS, hS, ht])
  have h2 := h.two_power_le (S := ⋃ n, S n) (T := univ) (by rwa [hT, mk_univ])
  have h3 := h.mk_le_succ (S := ⋃ n, S n) fun a => by
    rw [hT]
    exact Order.lt_succ_iff.1 ((hI a).trans_eq hX)
  obtain ⟨x, hx, h0, h1, h2, h3⟩ := (h.small.and (h0.and (h1.and (h2.and h3)))).exists
  refine exists_mu_of_trace hx ?_ h1 (by rwa [inter_univ] at h2) h3
  calc 2 ^ (ℵ₀ : Cardinal.{u}) < (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) := cantor _
    _ = #R := hR.symm
    _ ≤ #(x ∩ S 0 : Set X) := mk_le_mk_of_subset fun a ha => ⟨h0 ⟨a, ha⟩, hRS ha⟩

end Erdos1167
