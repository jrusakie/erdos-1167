import Erdos1167.Stepping
import Erdos1167.ErdosRado

/-!
# Tools for pairs, part 2 (Part II of the supplement, 1.2, 1.3, 1.4 (a), (b))

* `arrow_regular` (Lemma 1.2): `χ → (χ, (μ⁺)_μ)²` for regular `χ` with `ν ^ μ < χ` for all `ν < χ`. The text uses Fodor's theorem; here the
  proof is a closure argument (`PT2.exists_closed`), without stationary sets.
* `not_arrow_of_cof`, `not_arrow_cof` (Lemma 1.3): transfer of negative relations between `κ` and `cf κ`.
* `not_arrow_succ` (Lemma 1.4 (a)): `τ⁺ ↛ (τ⁺, (cf τ)⁺)²` for singular `τ`, from the lexicographic order of `cf τ → τ`.
* `not_arrow_prod` (Lemma 1.4 (b)) and `not_arrow_two_pow`: points of a product, coloured by a place where they differ (`PT2.not_arrow_of_pi`).

The auxiliary lemmas are in the namespace `Erdos1167.PT2`.
-/

open Cardinal Set
universe u
namespace Erdos1167

namespace PT2

/-! ### Preliminaries -/

/-- To refute a relation for pairs, give one colouring without homogeneous sets. -/
theorem not_arrow_of {μ : Cardinal.{u}} {Γ : Type u} {ν : Γ → Cardinal.{u}} {A : Type u} [DecidableEq A] (hA : #A = μ)
    (f : Finset A → Γ)
    (h : ∀ i, ∀ H : Set A, #H = ν i → (∀ x ∈ H, ∀ y ∈ H, x ≠ y → f {x, y} = i) → False) : ¬ Arrow μ 2 ν := by
  intro hArr
  obtain ⟨i, H, hH, h1⟩ := hArr A hA f
  exact h i H hH fun x hx y hy hxy => h1 _ (Finset.card_pair hxy) (by simp [insert_subset_iff, hx, hy])

/-- Sets with two elements. -/
theorem pair_ext {A Γ : Type u} [DecidableEq A] {f : Finset A → Γ} {i : Γ} {H : Set A}
    (h : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → f {x, y} = i) (s : Finset A) (hs : s.card = 2) (hsH : ↑s ⊆ H) : f s = i := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hs
  exact h x (hsH (by simp)) y (hsH (by simp)) hxy

/-- Points of a product, coloured by a place where they differ: the sets that are homogeneous in the colour `j` embed into the factor `j`. -/
theorem not_arrow_of_pi {Γ : Type u} [Nonempty Γ] {A : Type u} {T : Γ → Type u} (h : A → ∀ j, T j)
    (hh : Function.Injective h) {ν : Γ → Cardinal.{u}} (hν : ∀ j, #(T j) < ν j) : ¬ Arrow #A 2 ν := by
  classical
  refine not_arrow_of rfl
    (fun s => if hs : ∃ j, InjOn (fun x => h x j) s then hs.choose else Classical.arbitrary Γ) fun j H hH h1 => ?_
  have hinj : InjOn (fun x => h x j) H := fun x hx y hy hxy => by
    by_contra hne
    have hex : ∃ j, InjOn (fun x => h x j) (({x, y} : Finset A) : Set A) := by
      obtain ⟨k, hk⟩ := Function.ne_iff.1 (hh.ne hne)
      refine ⟨k, fun a ha b hb hab => ?_⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [rfl, absurd hab hk, absurd hab.symm hk, rfl]
    have h2 := h1 x hx y hy hne
    rw [dite_eq_left hex] at h2
    have h3 := hex.choose_spec
    rw [h2] at h3
    exact hne (h3 (by simp) (by simp) hxy)
  have h2 := (mk_image_eq_of_injOn _ _ hinj).symm.trans_le (mk_set_le _)
  rw [hH] at h2
  exact absurd h2 (not_le.2 (hν j))

/-- The cofinality of an infinite cardinal is infinite. -/
theorem aleph0_le_cof {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) : ℵ₀ ≤ τ.ord.cof :=
  Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (isSuccLimit_ord hτ))

/-- A singular cardinal is uncountable. -/
theorem aleph0_lt_of_singular {τ : Cardinal.{u}} (hτ : Singular τ) : ℵ₀ < τ := (aleph0_le_cof hτ.1).trans_lt hτ.2

/-- A singular cardinal is a limit cardinal. -/
theorem succ_lt_of_singular {τ ν : Cardinal.{u}} (hτ : Singular τ) (h : ν < τ) : Order.succ ν < τ := by
  refine lt_of_le_of_ne (Order.succ_le_of_lt h) fun he => ?_
  rcases lt_or_ge ν ℵ₀ with h1 | h1
  · exact absurd (Order.succ_le_of_lt h1) (not_le.2 (he ▸ aleph0_lt_of_singular hτ))
  · have := (isRegular_succ h1).cof_ord
    rw [he] at this
    exact hτ.2.ne this

/-- A cofinal family in `κ`, indexed by a given set of size `cf κ`. -/
theorem exists_cofinal {κ : Cardinal.{u}} {J : Type u} (hJ : #J = κ.ord.cof) :
    ∃ c : J → κ.ord.ToType, ∀ x, ∃ j, x ≤ c j := by
  obtain ⟨C, hC, hCc⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType, ← hJ] at hCc
  obtain ⟨c⟩ := Cardinal.eq.1 hCc.symm
  refine ⟨fun j => (c j).1, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hC x
  exact ⟨c.symm ⟨y, hy⟩, by simpa using hxy⟩

/-- Closed initial segments of `κ` are small. -/
theorem mk_Iic_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (x : κ.ord.ToType) : #(Iic x) < κ := by
  rw [← Iio_insert]
  exact mk_insert_le.trans_lt (add_lt_of_lt hκ (by simpa using mk_Iio_lt x (by simp)) (one_lt_aleph0.trans_le hκ))

/-- A singular cardinal is the sum of `cf τ` smaller infinite cardinals. -/
theorem exists_sum {τ : Cardinal.{u}} (hτ : Singular τ) {J : Type u} (hJ : #J = τ.ord.cof) :
    ∃ s : J → Cardinal.{u}, (∀ j, ℵ₀ ≤ s j ∧ s j < τ) ∧ τ ≤ sum s := by
  obtain ⟨c, hc⟩ := exists_cofinal hJ
  refine ⟨fun j => max ℵ₀ #(Iic (c j)), fun j => ⟨le_max_left _ _, max_lt (aleph0_lt_of_singular hτ) (mk_Iic_lt hτ.1 _)⟩, ?_⟩
  have h1 : (univ : Set τ.ord.ToType) ⊆ ⋃ j, Iic (c j) := fun x _ => mem_iUnion.2 (hc x)
  have h2 := (mk_le_mk_of_subset h1).trans mk_iUnion_le_sum_mk
  rw [mk_univ, mk_ord_toType] at h2
  exact h2.trans (sum_le_sum _ _ fun j => le_max_right _ _)

/-- A partition of `κ` into `cf κ` blocks such that fewer than `cf κ` blocks have size `< κ` together. -/
theorem exists_blocks {κ : Cardinal.{u}} {X : Type u} (hX : #X = κ.ord.cof) :
    ∃ B : κ.ord.ToType → X, ∀ T : Set X, #T < #X → #{x | B x ∈ T} < κ := by
  obtain ⟨c, hc⟩ := exists_cofinal hX
  choose B hB using hc
  refine ⟨B, fun T hT => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, ∀ i ∈ T, c i < d := by
    by_contra! hcon
    have h1 : IsCofinal (c '' T) := fun x => by
      obtain ⟨i, hi, hx⟩ := hcon x
      exact ⟨_, ⟨i, hi, rfl⟩, hx⟩
    have h2 := (Order.cof_le h1).trans mk_image_le
    rw [Ordinal.cof_toType, ← hX] at h2
    exact absurd h2 (not_le.2 hT)
  refine (mk_le_mk_of_subset fun x hx => ?_).trans_lt (by simpa using mk_Iio_lt d (by simp))
  exact (hB x).trans_lt (hd _ hx)

/-! ### Sequences in lexicographic orders -/

/-- A function of ordered pairs as a colouring of sets. -/
theorem exists_col {A Γ : Type u} [LinearOrder A] [Nonempty Γ] (g : A → A → Γ) :
    ∃ f : Finset A → Γ, ∀ x y, x < y → f {x, y} = g x y := by
  refine ⟨fun s => if h : s.Nonempty then g (s.min' h) (s.max' h) else Classical.arbitrary Γ, fun x y hxy => ?_⟩
  have h : ({x, y} : Finset A).Nonempty := ⟨x, by simp⟩
  simp only [dite_eq_left h]
  rw [Finset.min'_pair, Finset.max'_pair, min_eq_left hxy.le, max_eq_right hxy.le]

/-- A set of size `σ` in a well-order contains an increasing sequence of type `σ`. -/
theorem exists_strictMono {X : Type u} [LinearOrder X] [WellFoundedLT X] {H : Set X} {σ : Cardinal.{u}} (hH : #H = σ) :
    ∃ g : σ.ord.ToType → X, StrictMono g ∧ ∀ s, g s ∈ H := by
  have h1 : Ordinal.type (α := σ.ord.ToType) (· < ·) ≤ Ordinal.type (α := H) (· < ·) := by
    rw [Ordinal.type_toType, ← hH]; exact ord_le_type _
  obtain ⟨g⟩ := Ordinal.type_le_iff'.1 h1
  exact ⟨fun s => (g s).1, fun a b hab => g.map_rel_iff.2 hab, fun s => (g s).2⟩

/-- Small families are bounded in a regular cardinal. -/
theorem exists_bound {σ : Cardinal.{u}} (hσ : σ.IsRegular) {K : Type u} (hK : #K < σ) (c : K → σ.ord.ToType) :
    ∃ y, ∀ k, c k ≤ y := by
  by_contra! hcon
  have h1 : IsCofinal (range c) := fun x => by
    obtain ⟨k, hk⟩ := hcon x
    exact ⟨_, ⟨k, rfl⟩, hk.le⟩
  have h2 := (Order.cof_le h1).trans mk_range_le
  rw [Ordinal.cof_toType, hσ.cof_ord] at h2
  exact absurd h2 (not_le.2 hK)

/-- Let `v` be a sequence of functions on `I` whose length `σ` is regular, `#I < σ`. If the coordinate `j` is constant from some place on
as soon as all earlier coordinates are, then the sequence is constant from some place on. -/
theorem exists_const {σ : Cardinal.{u}} (hσ : σ.IsRegular) {I T : Type u} [LinearOrder I] [WellFoundedLT I] (hI : #I < σ)
    (v : σ.ord.ToType → I → T)
    (h : ∀ j y, (∀ x, y ≤ x → ∀ i < j, v x i = v y i) → ∃ z, ∀ x, z ≤ x → v x j = v z j) :
    ∃ z, ∀ x, z ≤ x → v x = v z := by
  have key : ∀ j, ∃ z, ∀ x, z ≤ x → v x j = v z j := fun j => by
    induction j using WellFoundedLT.induction with | ind j ih => ?_
    choose c hc using ih
    obtain ⟨y, hy⟩ := exists_bound hσ ((mk_set_le _).trans_lt hI) fun i : Iio j => c i.1 i.2
    exact h j y fun x hx i hi => by rw [hc i hi x ((hy ⟨i, hi⟩).trans hx), hc i hi y (hy ⟨i, hi⟩)]
  choose c hc using key
  obtain ⟨z, hz⟩ := exists_bound hσ hI c
  exact ⟨z, fun x hx => funext fun j => by rw [hc j x ((hz j).trans hx), hc j z (hz j)]⟩

/-- There is a point after `z`. -/
theorem exists_gt' {σ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (z : σ.ord.ToType) : ∃ x, z < x := by
  by_contra! hcon
  have h1 := mk_Iic_lt hσ z
  rw [eq_univ_of_forall (s := Iic z) hcon, mk_univ, mk_ord_toType] at h1
  exact lt_irrefl _ h1

/-- There is no increasing sequence of regular length `σ > #I, #T` in the lexicographic order of `I → T`. -/
theorem not_strictMono_lex {σ : Cardinal.{u}} (hσ : σ.IsRegular) {I T : Type u} [LinearOrder I] [WellFoundedLT I] [LinearOrder T]
    (hI : #I < σ) (hT : #T < σ) (v : σ.ord.ToType → I → T) (hv : ∀ x y, x < y → toLex (v x) < toLex (v y)) : False := by
  obtain ⟨z, hz⟩ := exists_const hσ hI v fun j y hy => by
    have hmono : ∀ x x', y ≤ x → x ≤ x' → v x j ≤ v x' j := fun x x' hx hxx' => by
      refine Pi.apply_le_of_toLex (x := v x) (y := v x') ?_ fun i hi => ?_
      · rcases hxx'.eq_or_lt with rfl | hlt
        exacts [le_rfl, (hv _ _ hlt).le]
      · rw [hy x hx i hi, hy x' (hx.trans hxx') i hi]
    obtain ⟨a, ha⟩ := infinite_pigeonhole_card (fun x => v (max x y) j) σ (by simp) hσ.aleph0_le (by rwa [hσ.cof_ord])
    have hun : ∀ x, ∃ x', x ≤ x' ∧ v (max x' y) j = a := fun x => by
      by_contra! hcon
      have h1 : (fun x => v (max x y) j) ⁻¹' {a} ⊆ Iio x := fun x' hx' => by
        by_contra hlt
        exact hcon x' (not_lt.1 hlt) hx'
      exact absurd (ha.trans (mk_le_mk_of_subset h1)) (not_le.2 (by simpa using mk_Iio_lt x (by simp)))
    obtain ⟨z, -, hz⟩ := hun y
    refine ⟨max z y, fun x hx => ?_⟩
    obtain ⟨x', hx', hxa⟩ := hun x
    refine le_antisymm ?_ (hmono _ _ (le_max_right _ _) hx)
    rw [hz, ← hxa]
    exact hmono _ _ ((le_max_right _ _).trans hx) (hx'.trans (le_max_left _ _))
  obtain ⟨x, hx⟩ := exists_gt' hσ.aleph0_le z
  have := hv z x hx
  rw [hz x hx.le] at this
  exact lt_irrefl _ this

/-- There is no decreasing sequence of regular length `σ > #I` in the lexicographic order of `I → T`, `T` a well-order. -/
theorem not_strictAnti_lex {σ : Cardinal.{u}} (hσ : σ.IsRegular) {I T : Type u} [LinearOrder I] [WellFoundedLT I] [LinearOrder T]
    [WellFoundedLT T] (hI : #I < σ) (v : σ.ord.ToType → I → T) (hv : ∀ x y, x < y → toLex (v y) < toLex (v x)) : False := by
  obtain ⟨z, hz⟩ := exists_const hσ hI v fun j y hy => by
    obtain ⟨a, ⟨z, hyz, rfl⟩, hmin⟩ := (wellFounded_lt (α := T)).has_min ((fun x => v x j) '' Ici y) ⟨_, y, self_mem_Ici, rfl⟩
    have hyz : y ≤ z := mem_Ici.1 hyz
    refine ⟨z, fun x hx => le_antisymm ?_ (not_lt.1 (hmin _ ⟨x, hyz.trans hx, rfl⟩))⟩
    refine Pi.apply_le_of_toLex (x := v x) (y := v z) ?_ fun i hi => ?_
    · rcases hx.eq_or_lt with rfl | hlt
      exacts [le_rfl, (hv _ _ hlt).le]
    · rw [hy x (hyz.trans hx) i hi, hy z hyz i hi]
  obtain ⟨x, hx⟩ := exists_gt' hσ.aleph0_le z
  have := hv z x hx
  rw [hz x hx.le] at this
  exact lt_irrefl _ this

/-! ### Homogeneous sets of regular size -/

/-- Recursion along a well-order: `f w` is a given function of the values `f i`, `i < w`. -/
theorem exists_rec {W : Type u} {β : Type*} [LinearOrder W] [WellFoundedLT W]
    (G : ∀ w : W, (Iio w → β) → β) : ∃ f : W → β, ∀ w, f w = G w (fun i => f i.1) :=
  ⟨WellFoundedLT.fix fun w ih => G w (fun i => ih i.1 i.2), fun w => WellFoundedLT.fix_eq _ w⟩

/-- Maximal homogeneous subsets of `S`. -/
theorem exists_maximal_hom {W C : Type u} [DecidableEq W] (f : Finset W → C) (i : C) (S : Set W) :
    ∃ H ⊆ S, (∀ x ∈ H, ∀ y ∈ H, x ≠ y → f {x, y} = i) ∧ ∀ x ∈ S, x ∉ H → ∃ y ∈ H, f {y, x} ≠ i := by
  let Q : Set (Set W) := {H | H ⊆ S ∧ ∀ x ∈ H, ∀ y ∈ H, x ≠ y → f {x, y} = i}
  obtain ⟨H, hH⟩ : ∃ H, Maximal (· ∈ Q) H := by
    refine zorn_subset Q fun c hc hch => ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩
    rcases hch.total hs ht with h | h
    · exact (hc ht).2 x (h hx) y hy
    · exact (hc hs).2 x hx y (h hy)
  refine ⟨H, hH.prop.1, hH.prop.2, fun x hx hxH => ?_⟩
  by_contra! hcon
  have hins : insert x H ∈ Q := by
    refine ⟨insert_subset hx hH.prop.1, ?_⟩
    rintro y (rfl | hy) z (rfl | hz) hne
    · exact absurd rfl hne
    · rw [Finset.pair_comm]; exact hcon z hz
    · exact hcon y hy
    · exact hH.prop.2 y hy z hz hne
  exact hxH (hH.le_of_ge hins (subset_insert _ _) (mem_insert _ _))

/-- Let `ν ^ μ < χ` for all `ν < χ`, and let `G A` be a set of size `< χ` for every `A ⊆ M × W`. Then there is a set `N ⊆ W` of size `< χ`
that contains `G A` for all `A ⊆ M × N` of size `≤ μ`. -/
theorem exists_closed {χ μ : Cardinal.{u}} (hχ : χ.IsRegular) (hμ : ℵ₀ ≤ μ) (h : ∀ ν < χ, ν ^ μ < χ) {M W : Type u} (hM : #M ≤ μ)
    (G : Set (M × W) → Set W) (hG : ∀ A, #(G A) < χ) :
    ∃ N : Set W, #N < χ ∧ ∀ A : Set (M × W), #A ≤ μ → (∀ p ∈ A, p.2 ∈ N) → G A ⊆ N := by
  have hμχ : Order.succ μ < χ :=
    (Order.succ_le_of_lt (cantor μ)).trans_lt (h 2 ((natCast_lt_aleph0 (n := 2)).trans_le hχ.aleph0_le))
  have hμχ' : μ < χ := (Order.le_succ μ).trans_lt hμχ
  obtain ⟨P, hP⟩ := exists_rec (W := (Order.succ μ).ord.ToType) (β := Set W) fun i g =>
    ⋃ j : Iio i, (g j ∪ ⋃ A : {A : Set (M × W) // A ⊆ Prod.snd ⁻¹' g j ∧ #A ≤ μ}, G A.1)
  have hPc : ∀ i, #(P i) < χ := fun i => by
    induction i using WellFoundedLT.induction with | ind i ih => ?_
    have hi : #(Iio i) < Order.succ μ := by simpa using mk_Iio_lt i (by simp)
    rw [hP i, card_iUnion_lt_iff_forall_of_isRegular hχ (hi.trans hμχ)]
    rintro ⟨j, hj⟩
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt hχ.aleph0_le (ih j hj) ?_)
    rw [card_iUnion_lt_iff_forall_of_isRegular hχ]
    · exact fun A => hG A.1
    · refine (mk_bounded_subset_le _ _).trans_lt (h _ (max_lt ?_ (hμ.trans_lt hμχ')))
      refine lt_of_le_of_lt ?_ (mul_lt_of_lt hχ.aleph0_le (hM.trans_lt hμχ') (ih j hj))
      rw [Cardinal.mul_def]
      exact mk_le_of_injective (f := fun p : Prod.snd ⁻¹' P j => ((p.1.1, ⟨p.1.2, p.2⟩) : M × P j)) fun p q hpq => by
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at hpq
        exact Subtype.ext (Prod.ext hpq.1 hpq.2)
  have hmono : ∀ {i j}, i < j → P i ⊆ P j := fun {i j} hij => by
    rw [hP j]
    exact subset_iUnion_of_subset ⟨i, hij⟩ subset_union_left
  refine ⟨⋃ i, P i, (card_iUnion_lt_iff_forall_of_isRegular hχ (by simpa using hμχ)).2 hPc, fun A hA hAN => ?_⟩
  choose i hi using fun p : A => mem_iUnion.1 (hAN p.1 p.2)
  obtain ⟨j, hj⟩ := exists_bound (isRegular_succ hμ) (Order.lt_succ_iff.2 hA) i
  obtain ⟨j₁, hj₁⟩ := exists_gt' (hμ.trans (Order.le_succ μ)) j
  obtain ⟨j₂, hj₂⟩ := exists_gt' (hμ.trans (Order.le_succ μ)) j₁
  refine Subset.trans ?_ (subset_iUnion _ j₂)
  rw [hP j₂]
  refine subset_iUnion_of_subset ⟨j₁, hj₂⟩ (subset_union_of_subset_right ?_ _)
  exact subset_iUnion_of_subset ⟨A, fun p hp => hmono ((hj ⟨p, hp⟩).trans_lt hj₁) (hi ⟨p, hp⟩), hA⟩ Subset.rfl

/-! ### From `κ` to `cf κ` -/

/-- The pigeonhole principle for sets of size `ν⁺`. -/
theorem exists_fiber {B α : Type u} {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) {H : Set B} (hH : Order.succ ν ≤ #H) (F : B → α)
    (hα : #α ≤ ν) : ∃ H' ⊆ H, Order.succ ν ≤ #H' ∧ ∀ x ∈ H', ∀ y ∈ H', F x = F y := by
  obtain ⟨a, H', hH', h1, h2⟩ := infinite_pigeonhole_set (fun x : H => F x) (Order.succ ν) hH (hν.trans (Order.le_succ ν))
    (by rw [(isRegular_succ hν).cof_ord]; exact Order.lt_succ_iff.2 hα)
  exact ⟨H', hH', h1, fun x hx y hy => (h2 hx).trans (h2 hy).symm⟩

/-- The number of functions from a set of size `≤ d` to a set of size `≤ d`. -/
theorem mk_fun_le {K Γ : Type u} {d : Cardinal.{u}} (hd : ℵ₀ ≤ d) (hΓ : #Γ ≤ d) (hK : #K ≤ d) : #(K → Γ) ≤ 2 ^ d := by
  rw [← power_def]
  calc #Γ ^ #K ≤ d ^ #K := power_le_power_right hΓ
    _ ≤ d ^ d := power_le_power_left (aleph0_pos.trans_le hd).ne' hK
    _ = 2 ^ d := power_self_eq hd

/-- Fewer than `cf κ` cardinals below `κ` have a sum below `κ`. -/
theorem sum_lt_of_lt_cof {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {K : Type u} (hK : #K < κ.ord.cof) (s : K → Cardinal.{u})
    (hs : ∀ k, s k < κ) : sum s < κ :=
  (sum_le_mk_mul_iSup s).trans_lt (mul_lt_of_lt hκ (hK.trans_le (Ordinal.cof_ord_le κ)) (iSup_lt_of_lt_cof_ord hK hs))

/-- The cardinals `ν_i` and `d_i`, `i < cf κ`, in the proof of Lemma 1.3 (b). -/
theorem exists_cardinals {κ σ : Cardinal.{u}} (hκ : Singular κ) (hs : ∀ c < κ, 2 ^ c < κ) (hσ : σ < κ) :
    ∃ ν d : κ.ord.cof.ord.ToType → Cardinal.{u}, (∀ i, ν i < κ) ∧ (∀ i, σ ≤ d i) ∧ (∀ i, 2 ^ d i ≤ ν i) ∧
      (∀ i, sum (fun j : Iio i => Order.succ (ν j)) ≤ d i) ∧ ∀ c < κ, ∃ i, c ≤ ν i := by
  obtain ⟨s, hs1, hs2⟩ := exists_sum hκ (J := κ.ord.cof.ord.ToType) (mk_ord_toType _)
  obtain ⟨ν, hν⟩ := exists_rec (W := κ.ord.cof.ord.ToType) (β := Cardinal.{u}) fun i g =>
    max (s i) (2 ^ max σ (sum fun j => Order.succ (g j)))
  refine ⟨ν, fun i => max σ (sum fun j : Iio i => Order.succ (ν j)), fun i => ?_, fun i => le_max_left _ _, fun i => ?_,
    fun i => le_max_right _ _, fun c hc => ?_⟩
  · induction i using WellFoundedLT.induction with | ind i ih => ?_
    rw [hν i]
    refine max_lt (hs1 i).2 (hs _ (max_lt hσ (sum_lt_of_lt_cof hκ.1 ?_ _ fun j => succ_lt_of_singular hκ (ih j.1 j.2))))
    simpa using mk_Iio_lt i (by simp)
  · exact (le_max_right _ _).trans_eq (hν i).symm
  · by_contra! hcon
    have h1 : sum s ≤ sum fun _ : κ.ord.cof.ord.ToType => c :=
      sum_le_sum _ _ fun i => ((le_max_left _ _).trans_eq (hν i).symm).trans (hcon i).le
    rw [sum_const', mk_ord_toType] at h1
    exact absurd (hs2.trans h1) (not_le.2 (mul_lt_of_lt hκ.1 hκ.2 hc))

end PT2

open PT2

/-- Lemma 1.2 of Part II of the supplement. The proof avoids stationary sets: take a small set `N` that is closed under the choice of maximal homogeneous
sets, a point `δ ∉ N`, and compare the maximal homogeneous sets in `N` that `δ` sees. -/
theorem arrow_regular {χ μ : Cardinal.{u}} (hχ : χ.IsRegular) (hμ : ℵ₀ ≤ μ) (h : ∀ ν < χ, ν ^ μ < χ) {M : Type u}
    (hM : #M ≤ μ) : Arrow χ 2 (tg (J := M) χ (Order.succ μ)) := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Type u, #W = χ := ⟨_, mk_out χ⟩
  refine arrow_of_le hW fun f => ?_
  by_contra! hcon
  choose X hXS hXh hXm using exists_maximal_hom f
  -- homogeneous sets are small
  have hsmall : ∀ i S, #(X i S) < tg (J := M) χ (Order.succ μ) i := fun i S => by
    by_contra! hc
    obtain ⟨s, hs, hsH, hne⟩ := hcon i _ hc
    exact hne (pair_ext (hXh i S) s hs hsH)
  let S (A : Set (M × W)) : Set W := {y | ∀ p ∈ A, p.2 ≠ y ∧ f {p.2, y} = some p.1}
  obtain ⟨N, hN, hNc⟩ := exists_closed hχ hμ h hM (fun A => X none (S A)) fun A => hsmall none (S A)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ ∉ N := by
    by_contra! hc
    rw [eq_univ_of_forall hc, mk_univ, hW] at hN
    exact lt_irrefl _ hN
  -- the maximal homogeneous sets that `δ` sees in `N`
  let D (a : M) : Set W := {x | x ∈ N ∧ f {x, δ} = some a}
  let A : Set (M × W) := {p | p.2 ∈ X (some p.1) (D p.1)}
  have hAD : ∀ p ∈ A, p.2 ∈ N ∧ f {p.2, δ} = some p.1 := fun p hp => hXS _ _ hp
  have hA : #A ≤ μ := by
    have h1 : A ⊆ ⋃ a : M, (fun x => (a, x)) '' X (some a) (D a) := fun p hp => mem_iUnion.2 ⟨p.1, p.2, hp, rfl⟩
    refine (mk_le_mk_of_subset h1).trans (mk_iUnion_le_sum_mk.trans ((sum_le_sum _ (fun _ => μ) fun a => ?_).trans ?_))
    · exact mk_image_le.trans (Order.lt_succ_iff.1 (hsmall (some a) (D a)))
    · rw [sum_const']
      exact (mul_le_mul_left hM μ).trans (mul_eq_self hμ).le
  have hXN : X none (S A) ⊆ N := hNc A hA fun p hp => (hAD p hp).1
  have hδS : δ ∈ S A := fun p hp => ⟨fun he => hδ (he ▸ (hAD p hp).1), (hAD p hp).2⟩
  obtain ⟨x, hx, hne⟩ := hXm none (S A) δ hδS fun hc => hδ (hXN hc)
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hne
  have hxS : ∀ p ∈ A, p.2 ≠ x ∧ f {p.2, x} = some p.1 := hXS _ _ hx
  obtain ⟨y, hy, hyx⟩ := hXm (some a) (D a) x ⟨hXN hx, ha⟩ fun hc => (hxS (a, x) hc).1 rfl
  exact hyx (hxS (a, y) hy).2

set_option linter.unusedVariables false in -- `hκ` is not needed, and `ht` follows from `h`
/-- Lemma 1.3 (a) of Part II of the supplement. -/
theorem not_arrow_of_cof {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {Γ : Type u} [DecidableEq Γ] (a₁ : Γ) (t : Γ → Cardinal.{u})
    (ht : ∀ a, 2 ≤ t a) (h1 : t a₁ = κ.ord.cof) (h : ¬ Arrow κ.ord.cof 2 t) :
    ¬ Arrow κ 2 (Function.update t a₁ κ) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : Type u, #X = κ.ord.cof := ⟨_, mk_out _⟩
  obtain ⟨B, hB⟩ := exists_blocks hX
  refine fun hA => h (arrow_of_le hX fun e => ?_)
  obtain ⟨i, H, hH, h2⟩ := hA κ.ord.ToType (mk_ord_toType κ) fun s => if (s.image B).card = 2 then e (s.image B) else a₁
  have hpair : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → (if B x ≠ B y then e {B x, B y} else a₁) = i := fun x hx y hy hxy => by
    have h3 := h2 {x, y} (Finset.card_pair hxy) (by simp [insert_subset_iff, hx, hy])
    rw [Finset.image_insert, Finset.image_singleton] at h3
    by_cases hB : B x = B y
    · simpa [hB] using h3
    · rw [ite_eq_left (Finset.card_pair hB)] at h3
      rwa [ite_eq_left hB]
  refine ⟨i, B '' H, ?_, pair_ext ?_⟩
  · rcases eq_or_ne i a₁ with rfl | hi
    · rw [h1, ← hX]
      by_contra! hlt
      have h3 := (mk_le_mk_of_subset (subset_preimage_image B H)).trans_lt (hB _ hlt)
      rw [hH, Function.update_self] at h3
      exact lt_irrefl _ h3
    · have hinj : InjOn B H := fun x hx y hy hxy => by
        by_contra hne
        have h3 := hpair x hx y hy hne
        rw [ite_eq_right (not_not.2 hxy)] at h3
        exact hi h3.symm
      rw [mk_image_eq_of_injOn _ _ hinj, hH, Function.update_of_ne hi]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have h3 := hpair x hx y hy (by rintro rfl; exact hne rfl)
    rwa [ite_eq_left hne] at h3

/-- Lemma 1.3 (b) of Part II of the supplement. -/
theorem not_arrow_cof {κ : Cardinal.{u}} (hκ : Singular κ) (hs : ∀ c < κ, 2 ^ c < κ) {Γ : Type u} [DecidableEq Γ]
    (hΓ : #Γ < κ) (a₁ : Γ) (t : Γ → Cardinal.{u}) (h1 : t a₁ = κ) (hσ : ∃ σ < κ, ∀ a ≠ a₁, t a ≤ σ)
    (h : ¬ Arrow κ 2 t) : ¬ Arrow κ.ord.cof 2 (Function.update t a₁ κ.ord.cof) := by
  classical
  obtain ⟨σ₀, hσ₀, hσt⟩ := hσ
  obtain ⟨σ, hσκ, hσ1, hσ2, hσ3, hσ4⟩ : ∃ σ < κ, ℵ₀ ≤ σ ∧ κ.ord.cof ≤ σ ∧ #Γ ≤ σ ∧ ∀ a ≠ a₁, t a ≤ σ :=
    ⟨max (max κ.ord.cof #Γ) σ₀, max_lt (max_lt hκ.2 hΓ) hσ₀,
      (aleph0_le_cof hκ.1).trans ((le_max_left _ _).trans (le_max_left _ _)), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), fun a ha => (hσt a ha).trans (le_max_right _ _)⟩
  obtain ⟨ν, d, hνκ, hσd, hdν, hνd, hνc⟩ := exists_cardinals hκ hs hσκ
  have hdi : ∀ i, ℵ₀ ≤ d i := fun i => hσ1.trans (hσd i)
  have hdν' : ∀ i, d i ≤ ν i := fun i => (cantor _).le.trans (hdν i)
  have hνi : ∀ i, ℵ₀ ≤ ν i := fun i => (hdi i).trans (hdν' i)
  have hνmono : ∀ {i j}, i ≤ j → ν i ≤ ν j := fun {i j} hij => by
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · exact (Order.le_succ _).trans ((le_sum (fun k : Iio j => Order.succ (ν k)) ⟨i, hij⟩).trans ((hνd j).trans (hdν' j)))
  refine fun hA => h ?_
  -- the underlying set: disjoint blocks of size `(2 ^ ν_i)⁺`
  let B (i : κ.ord.cof.ord.ToType) : Type u := (Order.succ (2 ^ ν i) : Cardinal.{u}).out
  have hB : ∀ i, #(B i) = Order.succ (2 ^ ν i) := fun i => mk_out _
  have hBκ : #(Σ i, B i) = κ := by
    rw [mk_sigma]
    refine le_antisymm ((sum_le_sum _ (fun _ => κ) fun i => ?_).trans ?_) ?_
    · rw [hB]; exact (succ_lt_of_singular hκ (hs _ (hνκ i))).le
    · rw [sum_const', mk_ord_toType]; exact (mul_le_mul_left hκ.2.le κ).trans (mul_eq_self hκ.1).le
    · by_contra! hlt
      obtain ⟨i, hi⟩ := hνc _ hlt
      have h2 := (le_sum (fun i => #(B i)) i).trans hi
      rw [hB] at h2
      exact absurd ((Order.le_succ _).trans h2) (not_le.2 (cantor _))
  refine arrow_of_le hBκ fun f => ?_
  by_contra! hcon
  have hno : ∀ a (H : Set (Σ i, B i)), (∀ x ∈ H, ∀ y ∈ H, x ≠ y → f {x, y} = a) → #H < t a := fun a H hH => by
    by_contra! hc
    obtain ⟨s, hs, hsH, hne⟩ := hcon a H hc
    exact hne (pair_ext hH s hs hsH)
  -- by the Erdős–Rado theorem each block has a large homogeneous subset
  have hH : ∀ i, ∃ H : Set (B i), #H = Order.succ (ν i) ∧ ∀ x ∈ H, ∀ y ∈ H, x ≠ y → f {⟨i, x⟩, ⟨i, y⟩} = a₁ := fun i => by
    obtain ⟨H, hHc, a, ha⟩ := ErdosRado.main 1 (hνi i) ((hσ3.trans (hσd i)).trans (hdν' i)) (W := B i) (hB i).ge
      fun s => f (s.image (Sigma.mk i))
    have ha' : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → f {⟨i, x⟩, ⟨i, y⟩} = a := fun x hx y hy hxy => by
      have h2 := ha {x, y} (by simp [insert_subset_iff, hx, hy]) (Finset.card_pair hxy)
      rwa [Finset.image_insert, Finset.image_singleton] at h2
    refine ⟨H, hHc, ?_⟩
    rcases eq_or_ne a a₁ with rfl | hne
    · exact ha'
    · exfalso
      have h2 := hno a (Sigma.mk i '' H) (by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        exact ha' x hx y hy fun he => hxy (he ▸ rfl))
      rw [mk_image_eq sigma_mk_injective, hHc] at h2
      exact absurd ((hσ4 a hne).trans ((hσd i).trans ((hdν' i).trans (Order.le_succ _)))) (not_le.2 h2)
  choose H hHc hHh using hH
  -- the colour of `{x, y}` does not depend on `y` in the block `j`, for all `x` in earlier blocks
  have hH' : ∀ j, ∃ H' ⊆ H j, Order.succ (ν j) ≤ #H' ∧ ∀ y ∈ H', ∀ y' ∈ H', ∀ i < j, ∀ x ∈ H i,
      f {⟨i, x⟩, ⟨j, y⟩} = f {⟨i, x⟩, ⟨j, y'⟩} := fun j => by
    obtain ⟨H', h2, h3, h4⟩ := exists_fiber (hνi j) (hHc j).ge (fun y => fun p : Σ i : Iio j, H i => f {⟨p.1, p.2⟩, ⟨j, y⟩}) (by
      refine (mk_fun_le (hdi j) (hσ3.trans (hσd j)) ?_).trans (hdν j)
      rw [mk_sigma]
      simp only [hHc]
      exact hνd j)
    exact ⟨H', h2, h3, fun y hy y' hy' i hi x hx => congrFun (h4 y hy y' hy') ⟨⟨i, hi⟩, ⟨x, hx⟩⟩⟩
  choose H' hH'H hH'c hH'h using hH'
  have hne : ∀ {i} {S : Set (B i)}, Order.succ (ν i) ≤ #S → S.Nonempty := fun {i S} hS =>
    nonempty_coe_sort.1 (mk_ne_zero_iff.1 ((aleph0_pos.trans_le ((hνi i).trans (Order.le_succ _))).trans_le hS).ne')
  choose z hz using fun i => hne (hH'c i)
  -- it does not depend on `x` in its block either
  have hH'' : ∀ i, ∃ R ⊆ H' i, Order.succ (ν i) ≤ #R ∧ ∀ x ∈ R, ∀ x' ∈ R, ∀ j,
      f {⟨i, x⟩, ⟨j, z j⟩} = f {⟨i, x'⟩, ⟨j, z j⟩} := fun i => by
    obtain ⟨R, h2, h3, h4⟩ := exists_fiber (hνi i) (hH'c i) (fun x => fun j => f {⟨i, x⟩, ⟨j, z j⟩})
      ((mk_fun_le (hdi i) (hσ3.trans (hσd i)) (by rw [mk_ord_toType]; exact hσ2.trans (hσd i))).trans (hdν i))
    exact ⟨R, h2, h3, fun x hx x' hx' j => congrFun (h4 x hx x' hx') j⟩
  choose R hRH hRc hRh using hH''
  choose w hw using fun i => hne (hRc i)
  have hRe : ∀ {i j}, i < j → ∀ x ∈ R i, ∀ y ∈ R j, f {⟨i, x⟩, ⟨j, y⟩} = f {⟨i, w i⟩, ⟨j, w j⟩} := fun {i j} hij x hx y hy => by
    rw [hH'h j y (hRH j hy) (z j) (hz j) i hij x (hH'H i (hRH i hx)), hRh i x hx (w i) (hw i) j,
      hH'h j (z j) (hz j) (w j) (hRH j (hw j)) i hij (w i) (hH'H i (hRH i (hw i)))]
  -- the colouring of the pairs of `cf κ`
  obtain ⟨a, T, hT, hTh⟩ := hA κ.ord.cof.ord.ToType (mk_ord_toType _) fun s => f (s.image fun i => (⟨i, w i⟩ : Σ i, B i))
  have hTe : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f {⟨i, w i⟩, ⟨j, w j⟩} = a := fun i hi j hj hij => by
    have h2 := hTh {i, j} (Finset.card_pair hij) (by simp [insert_subset_iff, hi, hj])
    rwa [Finset.image_insert, Finset.image_singleton] at h2
  rcases eq_or_ne a a₁ with rfl | hne
  · rw [Function.update_self] at hT
    have h2 := hno a {p | p.1 ∈ T ∧ p.2 ∈ R p.1} (by
      rintro ⟨i, x⟩ ⟨hi, hx⟩ ⟨j, y⟩ ⟨hj, hy⟩ hxy
      rcases lt_trichotomy i j with hij | rfl | hij
      · rw [hRe hij x hx y hy]; exact hTe i hi j hj hij.ne
      · exact hHh i x (hH'H i (hRH i hx)) y (hH'H i (hRH i hy)) fun he => hxy (he ▸ rfl)
      · rw [Finset.pair_comm, hRe hij y hy x hx]; exact hTe j hj i hi hij.ne)
    rw [h1] at h2
    obtain ⟨i₀, hi₀⟩ := hνc _ h2
    obtain ⟨i, hi, hii⟩ : ∃ i ∈ T, i₀ ≤ i := by
      by_contra! hc
      have h3 : #T ≤ #(Iio i₀) := mk_le_mk_of_subset fun i hi => hc i hi
      have h4 : #(Iio i₀) < κ.ord.cof := by simpa using mk_Iio_lt i₀ (by simp)
      exact absurd hT (h3.trans_lt h4).ne
    have h3 : #(Sigma.mk i '' R i) ≤ #{p : Σ i, B i | p.1 ∈ T ∧ p.2 ∈ R p.1} :=
      mk_le_mk_of_subset (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hi, hx⟩)
    rw [mk_image_eq sigma_mk_injective] at h3
    exact absurd ((hRc i).trans (h3.trans (hi₀.trans (hνmono hii)))) (not_le.2 (Order.lt_succ _))
  · rw [Function.update_of_ne hne] at hT
    have h2 := hno a ((fun i => (⟨i, w i⟩ : Σ i, B i)) '' T) (by
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hxy
      exact hTe i hi j hj fun he => hxy (he ▸ rfl))
    rw [mk_image_eq fun i j hij => congrArg Sigma.fst hij, hT] at h2
    exact lt_irrefl _ h2

/-- Lemma 1.4 (a) of Part II of the supplement. -/
theorem not_arrow_succ {τ : Cardinal.{u}} (hτ : Singular τ) {J : Type u} (hJ : #J = 1) :
    ¬ Arrow (Order.succ τ) 2 (tg (J := J) (Order.succ τ) (Order.succ τ.ord.cof)) := by
  classical
  obtain ⟨j₀⟩ : Nonempty J := mk_ne_zero_iff.1 (by rw [hJ]; exact one_ne_zero)
  obtain ⟨h⟩ : #(Order.succ τ).ord.ToType ≤ #(τ.ord.cof.ord.ToType → τ.ord.ToType) := by
    simpa using Order.succ_le_of_lt (lt_power_cof_ord hτ.1)
  obtain ⟨f, hf⟩ := exists_col (A := (Order.succ τ).ord.ToType) (Γ := Option J)
    fun x y => if toLex (h x) < toLex (h y) then none else some j₀
  refine not_arrow_of (by simp) f fun i H hH h1 => ?_
  have h2 : ∀ x ∈ H, ∀ y ∈ H, x < y → (if toLex (h x) < toLex (h y) then none else some j₀) = i := fun x hx y hy hxy =>
    (hf x y hxy).symm.trans (h1 x hx y hy hxy.ne)
  obtain ⟨g, hg, hgH⟩ := exists_strictMono hH
  cases i with
  | none =>
    refine not_strictMono_lex (σ := Order.succ τ) (isRegular_succ hτ.1) ?_ ?_ (fun x => h (g x)) fun x y hxy => ?_
    · rw [mk_ord_toType]; exact hτ.2.trans (Order.lt_succ τ)
    · rw [mk_ord_toType]; exact Order.lt_succ τ
    · by_contra hcon
      have h3 := h2 _ (hgH x) _ (hgH y) (hg hxy)
      rw [ite_eq_right hcon] at h3
      exact absurd h3 (by simp)
  | some j =>
    refine not_strictAnti_lex (σ := Order.succ τ.ord.cof) (isRegular_succ (aleph0_le_cof hτ.1)) ?_ (fun x => h (g x))
      fun x y hxy => ?_
    · rw [mk_ord_toType]; exact Order.lt_succ _
    · have hnot : ¬ toLex (h (g x)) < toLex (h (g y)) := fun hcon => by
        have h3 := h2 _ (hgH x) _ (hgH y) (hg hxy)
        rw [ite_eq_left hcon] at h3
        exact absurd h3 (by simp)
      exact lt_of_le_of_ne (not_lt.1 hnot) fun he => (hg hxy).ne' (h.injective (toLex.injective he))

/-- Pairs of `2 ^ ρ` with `ρ` colours, without homogeneous triangles. -/
theorem not_arrow_two_pow {Γ : Type u} (hΓ : ℵ₀ ≤ #Γ) : ¬ Arrow (2 ^ #Γ) 2 fun _ : Γ => 3 := by
  have : Nonempty Γ := mk_ne_zero_iff.1 (aleph0_pos.trans_le hΓ).ne'
  have h := not_arrow_of_pi (A := Γ → ULift.{u} Bool) (fun x => x) Function.injective_id (ν := fun _ => 3)
    fun j => by simp; norm_num
  simpa using h

/-- Lemma 1.4 (b) of Part II of the supplement. -/
theorem not_arrow_prod {τ : Cardinal.{u}} (hτ : Singular τ) {J : Type u} (hJ : #J = τ.ord.cof) :
    ∃ t : J → Cardinal.{u}, (∀ j, ℵ₀ ≤ t j ∧ t j < τ) ∧ ¬ Arrow (Order.succ τ) 2 fun j => Order.succ (t j) := by
  obtain ⟨s, hs, hsum⟩ := exists_sum hτ hJ
  refine ⟨fun j => Order.succ (s j), fun j => ⟨(hs j).1.trans (Order.le_succ _), succ_lt_of_singular hτ (hs j).2⟩, ?_⟩
  have : Nonempty J := mk_ne_zero_iff.1 (hJ ▸ aleph0_pos.trans_le (aleph0_le_cof hτ.1)).ne'
  have h1 : Order.succ τ ≤ #(∀ j, (Order.succ (s j)).out) := by
    rw [mk_pi]
    simp only [mk_out]
    exact Order.succ_le_of_lt (hsum.trans_lt (sum_lt_prod _ _ fun j => Order.lt_succ _))
  obtain ⟨A, hA⟩ := le_mk_iff_exists_set.1 h1
  rw [← hA]
  exact not_arrow_of_pi (fun x : A => x.1) Subtype.val_injective fun j => by simp

end Erdos1167
