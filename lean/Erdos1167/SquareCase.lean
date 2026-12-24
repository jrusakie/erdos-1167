import Erdos1167.Stepping
import Erdos1167.Pairs

/-!
# The remaining case of the positive side: `κ⁺ ↛ (κ, (4)_{cf τ})³` from Jensen's square

Let `κ`, `τ` be singular cardinals with `cf κ = τ⁺ = 2 ^ τ`, and assume `□_κ`. Then `κ⁺ ↛ (κ, (4)_{cf τ})³` (`not_arrow_of_square`).
This is section 3 of Part II of the supplement; the proof is due to DotCSV (manuscript *Walks and a partition problem at singular cardinals*, 2026).

* `exists_scale`: the function `a : cardinals < κ → cf κ` of 3.2.
* `exists_clubs`: the sets `C t` of `□_κ`, completed by `C (s + 1) = {s}`.
* `exists_walk`, `mk_q_le`, `q_lim`: the function `q` of the walks, with the properties (5) and (6). `q x z` is defined by recursion on `z`;
  both properties are proved by induction on `z`, so finite sequences do not occur.
* `exists_seq`, `exists_uniform`, `no_large_zero_set`: there is no homogeneous set of size `κ` in the colour `0` (3.4). Step (i) of the text
  is replaced by the choice of a subset of order type `κ`, and the sequence `x i` need not be cofinal.
* `exists_sym_coloring`, `exists_triple_coloring`, `exists_mix`, `not_arrow_of_square`: the colouring of 3.3 and the sets with four elements.
-/

open Cardinal Set
universe u
namespace Erdos1167
namespace SQ

/-! ### Preliminaries -/

/-- Recursion along a well-order: `f w` is a given function of the values `f i`, `i < w`. -/
theorem exists_rec {W : Type u} {β : Type*} [LinearOrder W] [WellFoundedLT W]
    (G : ∀ w : W, (Iio w → β) → β) : ∃ f : W → β, ∀ w, f w = G w (fun i => f i.1) := by
  have hwf : WellFounded ((· < ·) : W → W → Prop) := wellFounded_lt
  refine ⟨hwf.fix (fun w ih => G w (fun i => ih i.1 i.2)), fun w => ?_⟩
  rw [hwf.fix_eq]

/-- Fewer than `cof K` elements of `K` have a strict upper bound. -/
theorem exists_bound {K I : Type u} [LinearOrder K] (hI : #I < Order.cof K) (g : I → K) : ∃ b, ∀ i, g i < b := by
  have h : ¬ IsCofinal (range g) := fun h => absurd ((Order.cof_le h).trans mk_range_le) (not_le.2 hI)
  obtain ⟨b, hb⟩ := not_isCofinal_iff.1 h
  exact ⟨b, fun i => hb _ (mem_range_self i)⟩

/-- `Iic x` is smaller than `κ` if `Iio x` is. -/
theorem mk_Iic_lt {X : Type u} [LinearOrder X] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {x : X} (h : #(Iio x) < κ) :
    #(Iic x) < κ := by
  rw [← Iio_insert]
  exact mk_insert_le.trans_lt (add_lt_of_lt hκ h (one_lt_aleph0.trans_le hκ))

/-- A union of at most `κ` sets of size at most `κ`. -/
theorem mk_iUnion_le_of_forall {ι α : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hι : #ι ≤ κ) {A : ι → Set α}
    (hA : ∀ i, #(A i) ≤ κ) : #(⋃ i, A i) ≤ κ := by
  refine mk_iUnion_le_sum_mk.trans ((sum_le_sum _ (fun _ => κ) hA).trans ?_)
  rw [sum_const']
  exact (mul_le_mul_left hι κ).trans (mul_eq_self hκ).le

/-- A well-order of size `> c` has a place with exactly `c` predecessors, and all earlier places have fewer than `c` predecessors. -/
theorem exists_place {W : Type u} [LinearOrder W] [WellFoundedLT W] {c : Cardinal.{u}} (hc : c < #W) :
    ∃ w : W, #(Iio w) = c ∧ ∀ i < w, #(Iio i) < c := by
  have h1 : c.ord < Ordinal.type (α := W) (· < ·) := by
    refine lt_of_not_ge fun h2 => ?_
    have h3 := Ordinal.card_le_card h2
    rw [Ordinal.card_type, card_ord] at h3
    exact absurd h3 (not_le.2 hc)
  obtain ⟨w, hw⟩ := Ordinal.typein_surj (α := W) (· < ·) h1
  refine ⟨w, ?_, fun i hi => ?_⟩
  · have h3 := congrArg Ordinal.card hw
    rw [card_ord] at h3
    exact h3
  · have h3 := (Ordinal.typein_lt_typein (α := W) (· < ·)).2 hi
    rw [hw, lt_ord] at h3
    exact h3

/-- A well-ordered set in which all proper initial segments have size `≤ m` has size `≤ m⁺`. -/
theorem mk_le_succ_of_initial {X : Type u} [LinearOrder X] [WellFoundedLT X] {m : Cardinal.{u}} (S : Set X)
    (h : ∀ y ∈ S, #(S ∩ Iio y : Set X) ≤ m) : #S ≤ Order.succ m := by
  by_contra! hcon
  obtain ⟨y, hy, -⟩ := exists_place hcon
  have h1 : #(Iio y) ≤ #(S ∩ Iio y.1 : Set X) :=
    mk_le_of_injective (f := fun z : Iio y => (⟨z.1.1, z.1.2, z.2⟩ : (S ∩ Iio y.1 : Set X)))
      fun a b hab => Subtype.ext (Subtype.ext (Subtype.mk.inj hab))
  rw [hy] at h1
  exact absurd (h1.trans (h y.1 y.2)) (not_le.2 (Order.lt_succ m))

/-- A singular cardinal is a limit cardinal. -/
theorem succ_lt_of_singular {κ ν : Cardinal.{u}} (hκ : Singular κ) (hν : ℵ₀ ≤ ν) (h : ν < κ) : Order.succ ν < κ := by
  refine lt_of_le_of_ne (Order.succ_le_of_lt h) fun he => ?_
  have := (isRegular_succ hν).cof_ord
  rw [he] at this
  exact hκ.2.ne this

/-! ### The function `a` and the sets `C t` -/

/-- The function `a` of 3.2, for a type `W` of size `cf κ`: if `a σ ≤ i`, then `σ` is at most `m`, where `m < κ` depends only on `i`. -/
theorem exists_scale {κ : Cardinal.{u}} (hκ : Singular κ) {W : Type u} [LinearOrder W]
    (hW : #W = κ.ord.cof) (hWi : ∀ w : W, #(Iio w) < #W) :
    ∃ a : Cardinal.{u} → W, ∀ i, ∃ m, ℵ₀ ≤ m ∧ m < κ ∧ ∀ σ < κ, a σ ≤ i → σ ≤ m := by
  have hκ0 : ℵ₀ ≤ κ.ord.cof := by
    rw [Ordinal.aleph0_le_cof_iff, Ordinal.one_lt_cof_iff]
    exact isSuccLimit_ord hκ.1
  have hW0 : ℵ₀ ≤ #W := hW ▸ hκ0
  have : Nonempty W := mk_ne_zero_iff.1 (aleph0_pos.trans_le hW0).ne'
  obtain ⟨C, hC, hCc⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType, ← hW] at hCc
  obtain ⟨c⟩ := Cardinal.eq.1 hCc.symm
  have hm : ∀ w, #(Iio (c w).1) < κ := fun w => by simpa using mk_Iio_lt (c w).1 (by simp)
  have ha : ∀ σ : Cardinal.{u}, ∃ w, σ < κ → σ ≤ #(Iio (c w).1) := fun σ => by
    by_cases hσ : σ < κ
    · obtain ⟨y, hy, -⟩ := exists_place (W := κ.ord.ToType) (c := σ) (by simpa using hσ)
      obtain ⟨z, hz, hyz⟩ := hC y
      refine ⟨c.symm ⟨z, hz⟩, fun _ => ?_⟩
      rw [← hy]
      exact mk_le_mk_of_subset (Iio_subset_Iio (by simpa using hyz))
    · exact ⟨this.some, fun h => absurd h hσ⟩
  choose a ha using ha
  refine ⟨a, fun i => ⟨max ℵ₀ (⨆ w : Iic i, #(Iio (c w.1).1)), le_max_left _ _, max_lt ?_ ?_, fun σ hσ hi => ?_⟩⟩
  · exact hκ0.trans_lt hκ.2
  · exact iSup_lt_of_lt_cof_ord (hW ▸ mk_Iic_lt hW0 (hWi i)) fun w => hm w.1
  · refine (ha σ hσ).trans (le_trans ?_ (le_max_right _ _))
    exact le_ciSup (f := fun w : Iic i => #(Iio (c w.1).1)) (bddAbove_of_small) ⟨a σ, hi⟩

/-- The sets of `□_κ`, with `{s}` for the successor of `s`. -/
theorem exists_clubs {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (h : Square κ) :
    ∃ D : (Order.succ κ).ord.ToType → Set (Order.succ κ).ord.ToType,
      (∀ t, D t ⊆ Iio t) ∧ (∀ t, ∀ x < t, ∃ y ∈ D t, x ≤ y) ∧
      (∀ t, ∀ x < t, #(D t ∩ Iio x : Set (Order.succ κ).ord.ToType) < κ) ∧
      ∀ δ z, δ < z → IsLimPt δ (D z) → D δ = D z ∩ Iio δ := by
  classical
  obtain ⟨C, hC⟩ := h
  have hsub : ∀ t : (Order.succ κ).ord.ToType, {s | s ⋖ t}.Subsingleton := fun t a ha b hb => ha.unique_left hb
  let D : (Order.succ κ).ord.ToType → Set (Order.succ κ).ord.ToType := fun t =>
    if IsLimPt t univ then C t else {s | s ⋖ t}
  have hD1 : ∀ {t}, IsLimPt t univ → D t = C t := fun h => ite_eq_left h
  have hD2 : ∀ {t}, ¬ IsLimPt t univ → D t = {s | s ⋖ t} := fun h => ite_eq_right h
  refine ⟨D, fun t => ?_, fun t x hx => ?_, fun t x hx => ?_, fun δ z hδ hl => ?_⟩
  · by_cases ht : IsLimPt t univ
    · rw [hD1 ht]; exact (hC t ht).1
    · rw [hD2 ht]; exact fun s hs => hs.lt
  · by_cases ht : IsLimPt t univ
    · obtain ⟨y, hy, hxy, -⟩ := (hC t ht).2.1.2 x hx
      exact ⟨y, by rwa [hD1 ht], hxy.le⟩
    · have h1 : ∃ s < t, ∀ y, s < y → t ≤ y := by
        by_contra! hcon
        exact ht ⟨⟨x, hx⟩, fun s hs => by simpa using hcon s hs⟩
      obtain ⟨s, hs, h2⟩ := h1
      refine ⟨s, ?_, ?_⟩
      · rw [hD2 ht]; exact ⟨hs, fun y hy => not_lt.2 (h2 y hy)⟩
      · exact not_lt.1 fun h3 => absurd (h2 x h3) (not_le.2 hx)
  · by_cases ht : IsLimPt t univ
    · rw [hD1 ht]
      obtain ⟨y, hy, hxy, -⟩ := (hC t ht).2.1.2 x hx
      have h1 : (Ordinal.typein (α := C t) (· < ·) ⟨y, hy⟩).card < κ :=
        lt_ord.1 ((Ordinal.typein_lt_type (α := C t) (· < ·) ⟨y, hy⟩).trans_le (hC t ht).2.2.1)
      refine lt_of_le_of_lt ?_ h1
      exact mk_le_of_injective (β := {w : C t | w < ⟨y, hy⟩})
        (f := fun w : (C t ∩ Iio x : Set (Order.succ κ).ord.ToType) => ⟨⟨w.1, w.2.1⟩, lt_trans w.2.2 hxy⟩)
        fun a b hab => Subtype.ext (by simpa using hab)
    · rw [hD2 ht]
      exact (mk_le_one_iff_set_subsingleton.2 ((hsub t).anti inter_subset_left)).trans_lt (one_lt_aleph0.trans_le hκ)
  · have hz : IsLimPt z univ := by
      by_contra hz
      rw [hD2 hz] at hl
      obtain ⟨x, hx⟩ := hl.1
      obtain ⟨y, hy, -, hy1⟩ := hl.2 x hx
      obtain ⟨y', hy', h1, -⟩ := hl.2 y hy1
      exact h1.ne (hsub z hy hy')
    have hδu : IsLimPt δ univ := ⟨hl.1, fun x hx => (hl.2 x hx).imp fun y hy => ⟨mem_univ _, hy.2⟩⟩
    rw [hD1 hz] at hl ⊢
    rw [hD1 hδu]
    exact ((hC z hz).2.2.2 δ hδ hl).2

/-! ### The function `q` -/

/-- The function `q` of 3.2. `nx t x` is the first element of `D t` that is `≥ x`, i.e. the next step in the walk from `t` to `x`. -/
theorem exists_walk {X W : Type u} [LinearOrder X] [WellFoundedLT X] [LinearOrder W] (w₀ : W)
    (a : Cardinal.{u} → W) (D : X → Set X) (hD1 : ∀ t, D t ⊆ Iio t) (hD2 : ∀ t, ∀ x < t, ∃ y ∈ D t, x ≤ y) :
    ∃ (nx : X → X → X) (q : X → X → W),
      (∀ t x, x < t → nx t x ∈ D t ∧ x ≤ nx t x ∧ ∀ y ∈ D t, x ≤ y → nx t x ≤ y) ∧
      ∀ x z, x < z → q x z = max (a #(D z ∩ Iio x : Set X)) (q x (nx z x)) := by
  classical
  have hnx : ∀ t x, ∃ y, x < t → y ∈ D t ∧ x ≤ y ∧ ∀ y' ∈ D t, x ≤ y' → y ≤ y' := fun t x => by
    by_cases hx : x < t
    · obtain ⟨y, hy, hxy⟩ := hD2 t x hx
      obtain ⟨y₀, h0, h1⟩ := (wellFounded_lt (α := X)).has_min {y | y ∈ D t ∧ x ≤ y} ⟨y, hy, hxy⟩
      exact ⟨y₀, fun _ => ⟨h0.1, h0.2, fun y' hy' hxy' => not_lt.1 (h1 y' ⟨hy', hxy'⟩)⟩⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose nx hnx using hnx
  choose Q hQ using fun x : X => exists_rec (W := X) (β := W) fun z g =>
    if h : x < z then max (a #(D z ∩ Iio x : Set X)) (g ⟨nx z x, hD1 z (hnx z x h).1⟩) else w₀
  exact ⟨nx, Q, hnx, fun x z hxz => by rw [hQ x z, dite_eq_left hxz]⟩

section Walk

variable {X W : Type u} [LinearOrder X] [WellFoundedLT X] [LinearOrder W] {κ : Cardinal.{u}} {a : Cardinal.{u} → W}
  {D : X → Set X} {nx : X → X → X} {q : X → X → W}

/-- Relation (5): `|{x < z : q(x, z) ≤ i}| ≤ m⁺`, where `m` belongs to `i`. -/
theorem mk_q_le (hD1 : ∀ t, D t ⊆ Iio t) (hD3 : ∀ t, ∀ x < t, #(D t ∩ Iio x : Set X) < κ)
    (hnx : ∀ t x, x < t → nx t x ∈ D t ∧ x ≤ nx t x ∧ ∀ y ∈ D t, x ≤ y → nx t x ≤ y)
    (hq : ∀ x z, x < z → q x z = max (a #(D z ∩ Iio x : Set X)) (q x (nx z x)))
    {i : W} {m : Cardinal.{u}} (hm : ℵ₀ ≤ m) (ha : ∀ σ < κ, a σ ≤ i → σ ≤ m) (z : X) :
    #{x | x < z ∧ q x z ≤ i} ≤ Order.succ m := by
  have hm1 : ℵ₀ ≤ Order.succ m := hm.trans (Order.le_succ m)
  induction z using WellFoundedLT.induction with | ind z ih => ?_
  let S : Set X := {y | y ∈ D z ∧ #(D z ∩ Iio y : Set X) ≤ m}
  have hS : #S ≤ Order.succ m := mk_le_succ_of_initial S fun y hy =>
    (mk_le_mk_of_subset (inter_subset_inter_left _ fun w hw => hw.1)).trans hy.2
  have hsub : {x | x < z ∧ q x z ≤ i} ⊆ ⋃ y : S, insert y.1 {x | x < y.1 ∧ q x y.1 ≤ i} := by
    rintro x ⟨hxz, hxi⟩
    rw [hq x z hxz, max_le_iff] at hxi
    obtain ⟨h1, h2, h3⟩ := hnx z x hxz
    have h4 : D z ∩ Iio (nx z x) = D z ∩ Iio x := by
      ext w
      refine and_congr_right fun hw => ⟨fun h => ?_, fun h => lt_of_lt_of_le h h2⟩
      exact not_le.1 fun h5 => absurd (h3 w hw h5) (not_le.2 h)
    have h5 : nx z x ∈ S := ⟨h1, by rw [h4]; exact ha _ (hD3 z x hxz) hxi.1⟩
    refine mem_iUnion.2 ⟨⟨_, h5⟩, ?_⟩
    rcases h2.eq_or_lt with h6 | h6
    · exact Or.inl h6
    · exact Or.inr ⟨h6, hxi.2⟩
  refine (mk_le_mk_of_subset hsub).trans (mk_iUnion_le_of_forall hm1 hS fun y => ?_)
  exact mk_insert_le.trans (add_le_of_le hm1 (ih y.1 (hD1 z y.2.1)) (one_le_aleph0.trans hm1))

/-- Relation (6): `q(x, z) = max(s, q(x, δ))` for all `x` between some `η < δ` and `δ`. -/
theorem q_lim (hD1 : ∀ t, D t ⊆ Iio t) (hD4 : ∀ δ z, δ < z → IsLimPt δ (D z) → D δ = D z ∩ Iio δ)
    (hnx : ∀ t x, x < t → nx t x ∈ D t ∧ x ≤ nx t x ∧ ∀ y ∈ D t, x ≤ y → nx t x ≤ y)
    (hq : ∀ x z, x < z → q x z = max (a #(D z ∩ Iio x : Set X)) (q x (nx z x)))
    {w₀ : W} (hw₀ : ∀ w, w₀ ≤ w) {δ : X} (hδ : IsLimPt δ univ) (z : X) (hz : δ < z) :
    ∃ η < δ, ∃ s, ∀ x, η < x → x < δ → q x z = max s (q x δ) := by
  induction z using WellFoundedLT.induction with | ind z ih => ?_
  by_cases hl : IsLimPt δ (D z)
  · -- `D δ` is an initial segment of `D z`: the walks from `z` and from `δ` make the same first step
    obtain ⟨η, hη⟩ := hδ.1
    refine ⟨η, hη, w₀, fun x _ hx => ?_⟩
    have h1 := hD4 δ z hz hl
    have hxz := hx.trans hz
    have h2 : D z ∩ Iio x = D δ ∩ Iio x := by
      rw [h1, inter_assoc, inter_eq_right.2 (Iio_subset_Iio hx.le)]
    obtain ⟨h3, h4, h5⟩ := hnx z x hxz
    obtain ⟨h6, h7, h8⟩ := hnx δ x hx
    have h9 : nx z x = nx δ x := by
      have h10 : nx δ x ∈ D z := by rw [h1] at h6; exact h6.1
      have h11 : nx z x ≤ nx δ x := h5 _ h10 h7
      refine le_antisymm h11 (h8 _ ?_ h4)
      rw [h1]; exact ⟨h3, lt_of_le_of_lt h11 (hD1 δ h6)⟩
    rw [hq x z hxz, hq x δ hx, h2, h9, max_eq_right (hw₀ _)]
  · -- `D z` is bounded in `δ`: the first step of the walk from `z` to `x` does not depend on `x`
    obtain ⟨η, hη, h1⟩ : ∃ η < δ, ∀ y ∈ D z, η < y → δ ≤ y := by
      by_contra! hcon
      exact hl ⟨hδ.1, hcon⟩
    obtain ⟨h3, h4, h5⟩ := hnx z δ hz
    have h2 : ∀ x, η < x → x < δ → D z ∩ Iio x = D z ∩ Iio δ ∧ nx z x = nx z δ := fun x hx hxδ => by
      constructor
      · ext w
        refine and_congr_right fun hw => ⟨fun h => lt_trans h hxδ, fun h => ?_⟩
        exact not_le.1 fun h6 => absurd (h1 w hw (hx.trans_le h6)) (not_le.2 h)
      · obtain ⟨h6, h7, h8⟩ := hnx z x (hxδ.trans hz)
        exact le_antisymm (h8 _ h3 (hxδ.le.trans h4)) (h5 _ h6 (h1 _ h6 (hx.trans_le h7)))
    rcases h4.eq_or_lt with h6 | h6
    · refine ⟨η, hη, a #(D z ∩ Iio δ : Set X), fun x hx hxδ => ?_⟩
      obtain ⟨h7, h8⟩ := h2 x hx hxδ
      rw [hq x z (hxδ.trans hz), h7, h8, ← h6]
    · obtain ⟨η', hη', s, hs⟩ := ih _ (hD1 z h3) h6
      refine ⟨max η η', max_lt hη hη', max (a #(D z ∩ Iio δ : Set X)) s, fun x hx hxδ => ?_⟩
      obtain ⟨h7, h8⟩ := h2 x ((le_max_left _ _).trans_lt hx) hxδ
      rw [hq x z (hxδ.trans hz), h7, h8, hs x ((le_max_right _ _).trans_lt hx) hxδ, max_assoc]

end Walk

/-- The function `q : [κ⁺]² → cf κ` with the properties (5) and (6). -/
theorem exists_q {κ : Cardinal.{u}} (hκ : Singular κ) (hsq : Square κ) {W : Type u} [LinearOrder W] [WellFoundedLT W]
    (hW : #W = κ.ord.cof) (hWi : ∀ w : W, #(Iio w) < #W) (hW0 : Nonempty W) :
    ∃ q : (Order.succ κ).ord.ToType → (Order.succ κ).ord.ToType → W,
      (∀ i, ∃ c < κ, ∀ z, #{x | x < z ∧ q x z ≤ i} ≤ c) ∧
      ∀ δ, IsLimPt δ univ → ∀ z, δ < z → ∃ η < δ, ∃ s, ∀ x, η < x → x < δ → q x z = max s (q x δ) := by
  obtain ⟨a, ha⟩ := exists_scale hκ hW hWi
  obtain ⟨D, hD1, hD2, hD3, hD4⟩ := exists_clubs hκ.1 hsq
  obtain ⟨w₀, -, hw₀⟩ := (wellFounded_lt (α := W)).has_min univ (@univ_nonempty _ hW0)
  obtain ⟨nx, q, hnx, hq⟩ := exists_walk w₀ a D hD1 hD2
  refine ⟨q, fun i => ?_, fun δ hδ z hz => q_lim hD1 hD4 hnx hq (fun w => not_lt.1 (hw₀ w (mem_univ w))) hδ z hz⟩
  obtain ⟨m, hm, hmκ, hma⟩ := ha i
  exact ⟨Order.succ m, succ_lt_of_singular hκ hm hmκ, mk_q_le hD1 hD3 hnx hq hm hma⟩

/-! ### There is no homogeneous set of size `κ` in the colour `0` -/

/-- A set of colour `0` for the colouring `e` of the pairs is bounded. -/
theorem bounded_of_zero {W J : Type u} [LinearOrder W] {τ : Cardinal.{u}} (hWc : τ < Order.cof W) {e : W → W → Option J}
    (he : ∀ A : Set W, #A = τ → ∃ t, ∀ b, t < b → ∃ a ∈ A, a < b ∧ e a b ≠ none) {D : Set W}
    (hD : ∀ a ∈ D, ∀ b ∈ D, a < b → e a b = none) : ∃ t, ∀ a ∈ D, a ≤ t := by
  by_contra! hcon
  have hc : IsCofinal D := fun t => (hcon t).imp fun a ha => ⟨ha.1, ha.2.le⟩
  obtain ⟨A, hAD, hA⟩ := le_mk_iff_exists_subset.1 (hWc.le.trans (Order.cof_le hc))
  obtain ⟨t, ht⟩ := he A hA
  obtain ⟨b, hb, htb⟩ := hcon t
  obtain ⟨a, ha, hab, hne⟩ := ht b htb
  exact hne (hD a (hAD ha) b hb hab)

/-- A cofinal map from a type of size `cof K`. -/
theorem exists_cofinal_map {K W : Type u} [LinearOrder K] (hKc : Order.cof K = #W) (h1 : 1 < #W) :
    ∃ c : W → K, ∀ k, ∃ l, k < c l := by
  obtain ⟨C, hC, hCc⟩ := Order.exists_cof_eq K
  rw [hKc] at hCc
  obtain ⟨c⟩ := Cardinal.eq.1 hCc.symm
  refine ⟨fun l => (c l).1, fun k => ?_⟩
  obtain ⟨k', hk'⟩ := exists_bound (I := PUnit.{u + 1}) (by rw [hKc]; simpa using h1) fun _ => k
  obtain ⟨y, hy, hky⟩ := hC k'
  exact ⟨c.symm ⟨y, hy⟩, by simpa using (hk' ⟨⟩).trans_le hky⟩

/-- The sequence of 3.4 (iii), with relation (7). -/
theorem exists_seq {κ : Cardinal.{u}} {K W : Type u} [LinearOrder K] [LinearOrder W] [WellFoundedLT W]
    (hκ : ℵ₀ ≤ κ) (hK : #K = κ) (hKi : ∀ k : K, #(Iic k) < κ) (hWκ : #W < κ) (hKc : Order.cof K = #W)
    (hWc : Order.cof W = #W) (hWi : ∀ w : W, #(Iio w) < #W)
    {Q : K → K → W} (h5 : ∀ i, ∃ c < κ, ∀ z, #{x | x < z ∧ Q x z ≤ i} ≤ c) (r : K → W) (c : W → K) :
    ∃ x : W → K, StrictMono x ∧ ∀ i' i l, i' < i → x i < c l → r (x i') < Q (x i) (c l) := by
  have key : ∀ (i : W) (g : Iio i → K), ∃ y, ∀ i', g i' < y ∧ ∀ l, y < c l → r (g i') < Q y (c l) := fun i g => by
    obtain ⟨k, hk⟩ := exists_bound (by rw [hWc]; exact hWi i) fun i' => r (g i')
    obtain ⟨b, hb⟩ := exists_bound (by rw [hKc]; exact hWi i) g
    obtain ⟨m, hm, hm1⟩ := h5 k
    have hsmall : #(Iic b ∪ ⋃ l, {y | y < c l ∧ Q y (c l) ≤ k} : Set K) < κ := by
      refine (mk_union_le _ _).trans_lt (add_lt_of_lt hκ (hKi _) ?_)
      refine (mk_iUnion_le_sum_mk.trans (sum_le_sum _ (fun _ => m) fun l => hm1 (c l))).trans_lt ?_
      rw [sum_const']
      exact mul_lt_of_lt hκ hWκ hm
    obtain ⟨y, hy⟩ : ∃ y, y ∉ (Iic b ∪ ⋃ l, {y | y < c l ∧ Q y (c l) ≤ k} : Set K) := by
      by_contra! hcon
      rw [eq_univ_of_forall hcon, mk_univ, hK] at hsmall
      exact lt_irrefl _ hsmall
    rw [mem_union, not_or, mem_Iic, not_le] at hy
    exact ⟨y, fun i' => ⟨(hb i').trans hy.1, fun l hl =>
      (hk i').trans (not_le.1 fun h => hy.2 (mem_iUnion.2 ⟨l, hl, h⟩))⟩⟩
  choose G hG using key
  obtain ⟨x, hx⟩ := exists_rec (W := W) (β := K) G
  have h2 : ∀ i' i, i' < i → x i' < x i ∧ ∀ l, x i < c l → r (x i') < Q (x i) (c l) := fun i' i hi => by
    have := hG i (fun j => x j.1) ⟨i', hi⟩
    rwa [← hx i] at this
  exact ⟨x, fun i' i hi => (h2 i' i hi).1, fun i' i l hi => (h2 i' i hi).2 l⟩

/-- A place `w` of `W` with exactly `τ` predecessors, and no last one among them. -/
theorem exists_point {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) {W : Type u} [LinearOrder W] [WellFoundedLT W] (hW : τ < #W) :
    ∃ w : W, #(Iio w) = τ ∧ (∀ i < w, #(Iio i) < τ) ∧ ∀ i < w, ∃ j < w, i < j := by
  obtain ⟨w, hwc, hlt⟩ := exists_place hW
  refine ⟨w, hwc, hlt, fun i hi => ?_⟩
  by_contra! hcon
  have h1 : Iio w ⊆ Iic i := fun j hj => hcon j hj
  have h2 := (mk_le_mk_of_subset h1).trans_lt (mk_Iic_lt hτ (hlt i hi))
  rw [hwc] at h2
  exact lt_irrefl _ h2

/-- The supremum `δ` of an increasing sequence without a last element. -/
theorem exists_sup {X W : Type u} [LinearOrder X] [WellFoundedLT X] [LinearOrder W] {w : W} (hw0 : ∃ i, i < w)
    (hw : ∀ i < w, ∃ j < w, i < j) {f : W → X} (hf : StrictMono f) :
    ∃ δ ≤ f w, IsLimPt δ univ ∧ (∀ i < w, f i < δ) ∧ ∀ y < δ, ∃ i < w, y < f i := by
  obtain ⟨δ, h1, h2⟩ := (wellFounded_lt (α := X)).has_min {y | ∀ i < w, f i < y} ⟨f w, fun i hi => hf hi⟩
  have h3 : ∀ y < δ, ∃ i < w, y < f i := fun y hy => by
    have h4 : ¬ ∀ i < w, f i < y := fun h => h2 y h hy
    push Not at h4
    obtain ⟨i, hi, hyi⟩ := h4
    obtain ⟨j, hj, hij⟩ := hw i hi
    exact ⟨j, hj, hyi.trans_lt (hf hij)⟩
  refine ⟨δ, not_lt.1 (h2 (f w) fun i hi => hf hi), ⟨?_, fun y hy => ?_⟩, h1, h3⟩
  · obtain ⟨i, hi⟩ := hw0
    exact ⟨f i, h1 i hi⟩
  · obtain ⟨i, hi, hyi⟩ := h3 y hy
    exact ⟨f i, mem_univ _, hyi, h1 i hi⟩

/-- Relation (8): there are `i₀ < w` and `s` such that for cofinally many points `z = c l` the equation
`q(x i, z) = max(s, q(x i, δ))` holds for all `i` with `i₀ ≤ i < w`. -/
theorem exists_uniform {X K W : Type u} [LinearOrder X] [LinearOrder K] [LinearOrder W] {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ)
    (hKc : τ < Order.cof K) (hWi : ∀ i : W, #(Iic i) ≤ τ) {w : W} (hw : #(Iio w) ≤ τ)
    {q : X → X → W} {h : K → X} (hh : StrictMono h) {δ : X}
    (h6 : ∀ z, δ < z → ∃ η < δ, ∃ s, ∀ x, η < x → x < δ → q x z = max s (q x δ))
    {x : W → K} (hx : StrictMono x) (hδw : δ ≤ h (x w)) (hδ1 : ∀ i < w, h (x i) < δ) (hδ2 : ∀ y < δ, ∃ i < w, y < h (x i))
    {r : K → W} (hr : ∀ u v, u < v → q (h u) (h v) ≤ r u) {c : W → K} (hc : ∀ k, ∃ l, k < c l) :
    ∃ i₀ < w, ∃ s, ∀ k, ∃ l, k < c l ∧ ∀ i, i₀ ≤ i → i < w → q (h (x i)) (h (c l)) = max s (q (h (x i)) δ) := by
  by_contra! hcon
  choose k hk using hcon
  -- there are at most `τ` pairs `(i₀, s)` with `s ≤ r (x i₀)`, so the bounds `k` for them are bounded
  have hI : #(Σ i : Iio w, Iic (r (x i.1))) ≤ τ := by
    rw [mk_sigma]
    refine (sum_le_sum _ (fun _ => τ) fun i => hWi _).trans ?_
    rw [sum_const']
    exact (mul_le_mul_left hw τ).trans (mul_eq_self hτ).le
  obtain ⟨b, hb⟩ := exists_bound (hI.trans_lt hKc) fun p => k p.1.1 p.1.2 p.2.1
  obtain ⟨l, hl⟩ := hc (max b (x w))
  have hδl : δ < h (c l) := hδw.trans_lt (hh ((le_max_right _ _).trans_lt hl))
  obtain ⟨η, hη, s, hs⟩ := h6 _ hδl
  obtain ⟨i₀, hi₀, hηi⟩ := hδ2 η hη
  have hsr : s ≤ r (x i₀) := by
    refine le_trans ?_ (hr (x i₀) (c l) ((hx hi₀).trans ((le_max_right _ _).trans_lt hl)))
    rw [hs _ hηi (hδ1 i₀ hi₀)]
    exact le_max_left _ _
  obtain ⟨i, hi, hiw, hne⟩ := hk i₀ hi₀ s l ((hb ⟨⟨i₀, hi₀⟩, ⟨s, hsr⟩⟩).trans ((le_max_left _ _).trans_lt hl))
  exact hne (hs _ (hηi.trans_le (hh.monotone (hx.monotone hi))) (hδ1 i hiw))

/-- 3.4: a set `H` that has the colour `0` in both tests of 3.3 has size `< κ`. -/
theorem no_large_zero_set {κ τ : Cardinal.{u}} (hκ : Singular κ) (hτ : ℵ₀ ≤ τ) (hcf : κ.ord.cof = Order.succ τ)
    {X W J : Type u} [LinearOrder X] [WellFoundedLT X] [LinearOrder W] [WellFoundedLT W]
    (hW : #W = Order.succ τ) (hWi : ∀ w : W, #(Iio w) < #W) (hWc : Order.cof W = #W)
    {q : X → X → W} (h5 : ∀ i, ∃ c < κ, ∀ z, #{x | x < z ∧ q x z ≤ i} ≤ c)
    (h6 : ∀ δ, IsLimPt δ univ → ∀ z, δ < z → ∃ η < δ, ∃ s, ∀ x, η < x → x < δ → q x z = max s (q x δ))
    {e : W → W → Option J} (hes : ∀ a b, e a b = e b a)
    (he : ∀ A : Set W, #A = τ → ∃ t, ∀ b, t < b → ∃ a ∈ A, a < b ∧ e a b ≠ none) {H : Set X} (hH : κ ≤ #H)
    (h0 : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → e (q x y) (q x z) = none ∧ e (q x z) (q y z) = none) : False := by
  have hτW : τ < #W := by rw [hW]; exact Order.lt_succ τ
  have hW1 : 1 < #W := (one_lt_aleph0.trans_le hτ).trans hτW
  have hWκ : #W < κ := by rw [hW, ← hcf]; exact hκ.2
  -- a subset of `H` of order type `κ`
  obtain ⟨h, hh, hhH⟩ : ∃ h : κ.ord.ToType → X, StrictMono h ∧ ∀ k, h k ∈ H := by
    have h1 : Ordinal.type (α := κ.ord.ToType) (· < ·) ≤ Ordinal.type (α := H) (· < ·) := by
      rw [Ordinal.type_toType, ord_le, Ordinal.card_type]; exact hH
    obtain ⟨g⟩ := Ordinal.type_le_iff'.1 h1
    exact ⟨fun k => (g k).1, fun a b hab => g.map_rel_iff.2 hab, fun k => (g k).2⟩
  have hKc : Order.cof κ.ord.ToType = #W := by rw [Ordinal.cof_toType, hcf, hW]
  have hKi : ∀ k : κ.ord.ToType, #(Iic k) < κ := fun k => mk_Iic_lt hκ.1 (by simpa using mk_Iio_lt k (by simp))
  have h5' : ∀ i, ∃ c < κ, ∀ z, #{x : κ.ord.ToType | x < z ∧ q (h x) (h z) ≤ i} ≤ c := fun i => by
    obtain ⟨c, hc, h1⟩ := h5 i
    refine ⟨c, hc, fun z => le_trans ?_ (h1 (h z))⟩
    exact mk_le_of_injective (f := fun x : {x : κ.ord.ToType | x < z ∧ q (h x) (h z) ≤ i} =>
      (⟨h x.1, hh x.2.1, x.2.2⟩ : {x | x < h z ∧ q x (h z) ≤ i}))
      fun a b hab => Subtype.ext (hh.injective (Subtype.mk.inj hab))
  -- (ii)
  have hr : ∀ u : κ.ord.ToType, ∃ r, ∀ v, u < v → q (h u) (h v) ≤ r := fun u => by
    obtain ⟨t, ht⟩ := bounded_of_zero (hτW.trans_eq hWc.symm) he (D := (fun v => q (h u) (h v)) '' Ioi u) <| by
      rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ hlt
      rcases lt_trichotomy v v' with h1 | h1 | h1
      · exact (h0 _ (hhH u) _ (hhH v) _ (hhH v') (hh hv) (hh h1)).1
      · subst h1; exact absurd hlt (lt_irrefl _)
      · rw [hes]; exact (h0 _ (hhH u) _ (hhH v') _ (hhH v) (hh hv') (hh h1)).1
    exact ⟨t, fun v hv => ht _ ⟨v, hv, rfl⟩⟩
  choose r hr using hr
  -- (iii)
  obtain ⟨c, hc⟩ := exists_cofinal_map hKc hW1
  obtain ⟨x, hx, h7⟩ := exists_seq hκ.1 (mk_ord_toType κ) hKi hWκ hKc hWc hWi h5' r c
  -- (iv)
  obtain ⟨w, hwc, hwi, hwl⟩ := exists_point hτ hτW
  have hw0 : ∃ i, i < w := by
    have h1 : Nonempty (Iio w) := mk_ne_zero_iff.1 (by rw [hwc]; exact (aleph0_pos.trans_le hτ).ne')
    exact ⟨h1.some.1, h1.some.2⟩
  obtain ⟨δ, hδw, hδ, hδ1, hδ2⟩ := exists_sup hw0 hwl (hh.comp hx)
  obtain ⟨i₀, hi₀, s, h8⟩ := exists_uniform hτ (hτW.trans_eq hKc.symm)
    (fun i => Order.lt_succ_iff.1 (hW ▸ mk_Iic_lt (hτ.trans hτW.le) (hWi i))) hwc.le hh (h6 δ hδ) hx hδw hδ1 hδ2 hr hc
  let a : W → W := fun i => max s (q (h (x i)) δ)
  have ha : StrictMonoOn a (Ico i₀ w) := fun i' hi' i hi hlt => by
    obtain ⟨l, hl, h9⟩ := h8 (x i)
    have h1 : a i' ≤ r (x i') := (h9 i' hi'.1 hi'.2).symm.trans_le (hr _ _ ((hx hlt).trans hl))
    exact h1.trans_lt ((h7 i' i l hlt hl).trans_eq (h9 i hi.1 hi.2))
  have hA : #(a '' Ico i₀ w) = τ := by
    rw [mk_image_eq_of_injOn _ _ ha.injOn]
    refine le_antisymm ((mk_le_mk_of_subset fun i hi => hi.2).trans hwc.le) (not_lt.1 fun hlt => ?_)
    have h1 : Iio w ⊆ Iio i₀ ∪ Ico i₀ w := fun i hi => (lt_or_ge i i₀).imp id fun h => ⟨h, hi⟩
    have h2 := ((mk_le_mk_of_subset h1).trans (mk_union_le _ _)).trans_lt (add_lt_of_lt hτ (hwi i₀ hi₀) hlt)
    rw [hwc] at h2
    exact lt_irrefl _ h2
  obtain ⟨t, ht⟩ := he _ hA
  -- (v)
  have hrx : StrictMono fun i => r (x i) := fun i' i hlt => by
    obtain ⟨l, hl⟩ := hc (x i)
    exact (h7 i' i l hlt hl).trans_le (hr _ _ hl)
  obtain ⟨i, hi⟩ := exists_bound (I := PUnit.{u + 1}) (by rw [hWc]; simpa using hW1) fun _ => max t w
  replace hi := hi ⟨⟩
  obtain ⟨l, hl, h9⟩ := h8 (x i)
  have h10 : t < q (h (x i)) (h (c l)) :=
    ((le_max_left t w).trans (hrx.le_apply (x := max t w))).trans_lt (h7 (max t w) i l hi hl)
  obtain ⟨_, ⟨k, hk, rfl⟩, -, hne⟩ := ht _ h10
  have hki : k < i := hk.2.trans ((le_max_right _ _).trans_lt hi)
  refine hne ?_
  rw [show a k = q (h (x k)) (h (c l)) from (h9 k hk.1 hk.2).symm]
  exact (h0 _ (hhH _) _ (hhH _) _ (hhH _) (hh (hx hki)) (hh hl)).2

/-! ### The colouring -/

/-- The colouring `e` of 1.4 (c) as a symmetric function with the value `none` on the diagonal. -/
theorem exists_sym_coloring {τ : Cardinal.{u}} (hτ : Singular τ) (h2 : 2 ^ τ = Order.succ τ)
    {W : Type u} [LinearOrder W] [WellFoundedLT W] (hW : #W = Order.succ τ) (hWi : ∀ w : W, #(Iio w) < #W)
    {J : Type u} (hJ : #J = τ.ord.cof) :
    ∃ e : W → W → Option J, (∀ a b, e a b = e b a) ∧
      (∀ a b c j, ¬ (e a b = some j ∧ e a c = some j ∧ e b c = some j)) ∧
      ∀ A : Set W, #A = τ → ∃ t, ∀ b, t < b → ∃ a ∈ A, a < b ∧ e a b ≠ none := by
  obtain ⟨e, he1, he2⟩ := exists_pair_coloring hτ.1 hτ.2 h2 hW hWi hJ
  let e' : W → W → Option J := fun a b => if a < b then e a b else if b < a then e b a else none
  have h1 : ∀ {a b}, a < b → e' a b = e a b := fun h => ite_eq_left h
  have h3 : ∀ {a b}, b < a → e' a b = e b a := fun h => (ite_eq_right h.asymm).trans (ite_eq_left h)
  have h4 : ∀ {a b j}, e' a b = some j → a ≠ b := fun {a b j} h hab => by
    subst hab
    simp [e'] at h
  have hs : ∀ a b, e' a b = e' b a := fun a b => by
    rcases lt_trichotomy a b with h | h | h
    · rw [h1 h, h3 h]
    · rw [h]
    · rw [h3 h, h1 h]
  have key : ∀ {a b c j}, a < b → b < c → e' a b = some j → e' a c = some j → e' b c = some j → False :=
    fun {a b c j} hab hbc h5 h6 h7 => he1 a b c hab hbc j
      ⟨(h1 hab).symm.trans h5, (h1 (hab.trans hbc)).symm.trans h6, (h1 hbc).symm.trans h7⟩
  refine ⟨e', hs, fun a b c j ⟨hab, hac, hbc⟩ => ?_, fun A hA => ?_⟩
  · have hba := (hs b a).trans hab
    have hca := (hs c a).trans hac
    have hcb := (hs c b).trans hbc
    rcases lt_or_gt_of_ne (h4 hab) with h5 | h5 <;> rcases lt_or_gt_of_ne (h4 hbc) with h6 | h6 <;>
      rcases lt_or_gt_of_ne (h4 hac) with h7 | h7
    · exact key h5 h6 hab hac hbc
    · exact absurd (h5.trans h6) h7.asymm
    · exact key h7 h6 hac hab hcb
    · exact key h7 h5 hca hcb hab
    · exact key h5 h7 hba hbc hac
    · exact key h6 h7 hbc hba hca
    · exact absurd (h6.trans h5) h7.asymm
    · exact key h6 h5 hcb hca hba
  · obtain ⟨t, ht⟩ := he2 A hA
    refine ⟨t, fun b hb => ?_⟩
    obtain ⟨a, ha, hab, hne⟩ := ht b hb
    exact ⟨a, ha, hab, by rwa [h1 hab]⟩

/-- A function of increasing triples comes from a colouring of the sets with three elements. -/
theorem exists_triple_coloring {X β : Type u} [LinearOrder X] [Nonempty β] (d : X → X → X → β) :
    ∃ f : Finset X → β, ∀ x y z, x < y → y < z → f {x, y, z} = d x y z := by
  refine ⟨fun s => if h : s.card = 3 then
    d (s.orderEmbOfFin h 0) (s.orderEmbOfFin h 1) (s.orderEmbOfFin h 2) else Classical.arbitrary β, fun x y z hxy hyz => ?_⟩
  have h : ({x, y, z} : Finset X).card = 3 :=
    Finset.card_eq_three.2 ⟨x, y, z, hxy.ne, (hxy.trans hyz).ne, hyz.ne, rfl⟩
  have h1 : ![x, y, z] = ({x, y, z} : Finset X).orderEmbOfFin h :=
    Finset.orderEmbOfFin_unique h (fun i => by fin_cases i <;> simp) (by simp [hxy, hyz])
  simp only [dite_eq_left h]
  rw [← h1]
  rfl

/-- The two tests of 3.3 give `#J + #J = #J` colours: `j` stands for one colour `j'` of the first test, or for one of the second test. -/
theorem exists_mix {J : Type u} (hJ : ℵ₀ ≤ #J) : ∃ mix : Option J → Option J → Option J,
    (∀ u v, mix u v = none → u = none ∧ v = none) ∧
    ∀ j, (∃ j', ∀ u v, mix u v = some j → u = some j') ∨ ∃ j', ∀ u v, mix u v = some j → v = some j' := by
  obtain ⟨g⟩ : Nonempty (J ⊕ J ≃ J) := Cardinal.eq.1 (by rw [← add_def, add_eq_self hJ])
  refine ⟨fun u v => u.elim (v.map fun j => g (Sum.inr j)) fun j => some (g (Sum.inl j)), fun u v h => ?_, fun j => ?_⟩
  · cases u <;> cases v <;> simp_all
  · obtain ⟨j | j, rfl⟩ := g.surjective j
    · refine Or.inl ⟨j, fun u v h => ?_⟩
      cases u <;> cases v <;> simp_all
    · refine Or.inr ⟨j, fun u v h => ?_⟩
      cases u <;> cases v <;> simp_all

end SQ

open SQ in
/-- The remaining case of the positive side: `κ⁺ ↛ (κ, (4)_{cf τ})³` if `κ` and `τ` are singular, `cf κ = τ⁺ = 2 ^ τ`, and `□_κ` holds. -/
theorem not_arrow_of_square {κ τ : Cardinal.{u}} (hκ : Singular κ) (hτ : Singular τ) (hcf : κ.ord.cof = Order.succ τ)
    (h2 : 2 ^ τ = Order.succ τ) (hsq : Square κ) {J : Type u} (hJ : #J = τ.ord.cof) :
    ¬ Arrow (Order.succ κ) 3 (tg (J := J) κ 4) := by
  intro hA
  -- `W` is the well-order `τ⁺ = cf κ`
  obtain ⟨W, _, _, hW, hWi, hWc⟩ : ∃ (W : Type u) (_ : LinearOrder W) (_ : WellFoundedLT W),
      #W = Order.succ τ ∧ (∀ w : W, #(Iio w) < #W) ∧ Order.cof W = #W :=
    ⟨(Order.succ τ).ord.ToType, inferInstance, inferInstance, by simp, fun x => mk_Iio_lt x (by simp),
      by rw [Ordinal.cof_toType, (isRegular_succ hτ.1).cof_ord, mk_ord_toType]⟩
  have hW0 : Nonempty W := mk_ne_zero_iff.1 (by rw [hW]; exact (aleph0_pos.trans_le (hτ.1.trans (Order.le_succ τ))).ne')
  obtain ⟨q, h5, h6⟩ := exists_q hκ hsq (hW.trans hcf.symm) hWi hW0
  obtain ⟨e, hes, he3, he⟩ := exists_sym_coloring hτ h2 hW hWi hJ
  have hJ0 : ℵ₀ ≤ #J := by
    rw [hJ, Ordinal.aleph0_le_cof_iff, Ordinal.one_lt_cof_iff]
    exact isSuccLimit_ord hτ.1
  obtain ⟨mix, hm0, hm⟩ := exists_mix hJ0
  obtain ⟨f, hf⟩ := exists_triple_coloring fun x y z => mix (e (q x y) (q x z)) (e (q x z) (q y z))
  obtain ⟨i, H, hH, hH1⟩ := hA _ (mk_ord_toType _) f
  have hd : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → mix (e (q x y) (q x z)) (e (q x z) (q y z)) = i :=
    fun x hx y hy z hz hxy hyz => by
      rw [← hf x y z hxy hyz]
      exact hH1 _ (Finset.card_eq_three.2 ⟨x, y, z, hxy.ne, (hxy.trans hyz).ne, hyz.ne, rfl⟩)
        (by simp [insert_subset_iff, hx, hy, hz])
  cases i with
  | none =>
    exact no_large_zero_set hκ hτ.1 hcf hW hWi hWc h5 h6 hes he (H := H) hH.ge
      fun x hx y hy z hz hxy hyz => hm0 _ _ (hd x hx y hy z hz hxy hyz)
  | some j =>
    obtain ⟨t, ht, ht4⟩ := mk_set_eq_nat_iff_finset.1 (show #H = (4 : ℕ) from hH)
    let x := t.orderEmbOfFin ht4
    have key : ∀ a b c : Fin 4, a < b → b < c →
        mix (e (q (x a) (x b)) (q (x a) (x c))) (e (q (x a) (x c)) (q (x b) (x c))) = some j := fun a b c hab hbc => by
      have hx : ∀ p, x p ∈ H := fun p => ht ▸ t.orderEmbOfFin_mem ht4 p
      exact hd _ (hx a) _ (hx b) _ (hx c) (x.strictMono hab) (x.strictMono hbc)
    have h012 := key 0 1 2 (by decide) (by decide)
    have h013 := key 0 1 3 (by decide) (by decide)
    have h023 := key 0 2 3 (by decide) (by decide)
    have h123 := key 1 2 3 (by decide) (by decide)
    rcases hm j with ⟨j', hj⟩ | ⟨j', hj⟩
    · exact he3 (q (x 0) (x 1)) (q (x 0) (x 2)) (q (x 0) (x 3)) j' ⟨hj _ _ h012, hj _ _ h013, hj _ _ h023⟩
    · exact he3 (q (x 0) (x 3)) (q (x 1) (x 3)) (q (x 2) (x 3)) j' ⟨hj _ _ h013, hj _ _ h023, hj _ _ h123⟩

end Erdos1167
