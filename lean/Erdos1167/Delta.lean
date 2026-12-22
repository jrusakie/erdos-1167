import Erdos1167.Stepping

/-!
# The function `δ` on `Λ → Bool`: the lemmas of EHMR84, section 23

Source: P. Erdős, A. Hajnal, A. Máté, R. Rado, *Combinatorial set theory: partition relations for cardinals*, 1984 (EHMR84), §23,
pp. 122–130. `Λ` is a nonempty well-order (the cardinal `κ` of the book, e.g. `lam.ord.ToType`).

## Notation (Definition 23.1)

* `Pt Λ` is the set `^κ2`. Its order `<` is the fixed well-order `<*`; `lx x y` is the lexicographic order `x ≺ y`; `dl x y` is the first
  place where `x` and `y` differ (`x ∩ y` in the book).
* `Inc X`, `Dec X`, `Mono X`: on `X` the order `<` agrees with `≺`, with `≻`, with one of them. For a finite set `u` this means `u ∈ K₀`,
  `u ∈ K₁`, `u ∈ K`.
* `Up X`, `Down X`: `dl x y < dl y z`, resp. `dl x y > dl y z`, for all `x < y < z` in `X`. For `u ∈ K` this means `u ∈ P₀`, `u ∈ P₁`.
* `eta u`, `delta u`, `zeta u` are `η(u)`, `δ(u)` (as a set) and `ζ(δ(u))`; `false`, `true` stand for `0`, `1`.
* `K k`, `P k` are the sets `K(k₀, …, k_{s-1})`, `P(k₀, …, k_{s-1})`; `Const k` says that the sequence `k` is constant.
* `Hom r X Q` is `[X]^r ⊆ Q`.

## Main lemmas

* (19.2): `dl_of_lt`, `dl_of_gt`. (23.9): `dl_ne`, `Mono.dl_ne`.
* `const_eta`: `η(u)` is constant iff `u ∈ K`. `const_zeta`: for `u ∈ K`, `ζ(δ(u))` is constant iff `u ∈ P₀ ∪ P₁`.
  Hence `K(k)` is disjoint from `K` and `P(k)` is disjoint from `P₀ ∪ P₁` if `k` is not constant: `K.const`, `P.const`.
  For `r = 3` every `u` is in `K(0, 1)`, `K(1, 0)`, `P₀` or `P₁` ((14), p. 136): `K_or_mono_of_card`, `up_or_down_of_card`.
* Lemma 23.2: `lemma_23_2`. Lemma 23.3: `lemma_23_3a`, `lemma_23_3b`. Lemma 23.4: `lemma_23_4`, `Mono.up_or_down`.
* Lemma 23.5: `lemma_23_5`. Lemma 23.6: `lemma_23_6`. Lemma 23.7: `lemma_23_7`. Lemma 23.8: `lemma_23_8`.
* Lemma 23.9: `lemma_23_9`. Lemma 23.10: `lemma_23_10`. Lemma 23.11: `Hom.up`, `Hom.down`, `Up.dl_eq`, `Down.dl_eq`.
* Lemma 23.12: `lemma_23_12`, for the exponents `r + 1` (on `X`) and `r` (on `D`).
* (10) ⇒ (9), p. 133: `not_hom_star`. The passage from and to `Arrow`: `exists_coloring`, `not_arrow_of_coloring`.
-/

open Cardinal Set
universe u
namespace Erdos1167.Delta

/-! ### Points, the well-order `<`, the first difference `dl`, the lexicographic order `lx` -/

/-- The points: functions from `Λ` to `{0, 1}`. -/
def Pt (Λ : Type u) : Type u := Λ → Bool

/-- A fixed well-order of the points (the order `<*` of the book). It has nothing to do with the order of `Λ`. -/
noncomputable instance (Λ : Type u) : LinearOrder (Pt Λ) := IsWellOrder.linearOrder WellOrderingRel

instance (Λ : Type u) : WellFoundedLT (Pt Λ) := (inferInstance : IsWellOrder (Pt Λ) WellOrderingRel).wf

instance (Λ : Type u) : Nonempty (Pt Λ) := ⟨fun _ => false⟩

theorem mk_pt (Λ : Type u) : #(Pt Λ) = 2 ^ #Λ := by
  change #(Λ → Bool) = _
  simp

variable {Λ : Type u} [LinearOrder Λ]

/-- The lexicographic order `x ≺ y` of the points. -/
def lx (x y : Pt Λ) : Prop := ∃ i, (∀ j < i, x j = y j) ∧ x i = false ∧ y i = true

theorem lx.ne {x y : Pt Λ} (h : lx x y) : x ≠ y := by
  rintro rfl
  obtain ⟨i, -, h1, h2⟩ := h
  simp [h1] at h2

theorem lx.trans {x y z : Pt Λ} (h1 : lx x y) (h2 : lx y z) : lx x z := by
  obtain ⟨i, hi, hx, hy⟩ := h1
  obtain ⟨j, hj, hy', hz⟩ := h2
  rcases lt_trichotomy i j with h | h | h
  · exact ⟨i, fun k hk => (hi k hk).trans (hj k (hk.trans h)), hx, (hj i h).symm.trans hy⟩
  · subst h; simp [hy] at hy'
  · exact ⟨j, fun k hk => (hi k (hk.trans h)).trans (hj k hk), (hi j h).trans hy', hz⟩

theorem lx.asymm {x y : Pt Λ} (h : lx x y) : ¬ lx y x := fun h' => (h.trans h').ne rfl

variable [WellFoundedLT Λ]

theorem exists_first {x y : Pt Λ} (h : x ≠ y) : ∃ i, (∀ j < i, x j = y j) ∧ x i ≠ y i := by
  have h1 : ∃ i, x i ≠ y i := Function.ne_iff.1 h
  refine ⟨wellFounded_lt.min {i | x i ≠ y i} h1, fun j hj => ?_, wellFounded_lt.min_mem {i | x i ≠ y i} h1⟩
  by_contra hc
  exact wellFounded_lt.not_lt_min {i | x i ≠ y i} hc hj

theorem lx_or_lx {x y : Pt Λ} (h : x ≠ y) : lx x y ∨ lx y x := by
  obtain ⟨i, h1, h2⟩ := exists_first h
  cases hx : x i <;> cases hy : y i
  · simp [hx, hy] at h2
  · exact .inl ⟨i, h1, hx, hy⟩
  · exact .inr ⟨i, fun j hj => (h1 j hj).symm, hy, hx⟩
  · simp [hx, hy] at h2

theorem not_lx {x y : Pt Λ} (h : x ≠ y) : ¬ lx x y ↔ lx y x :=
  ⟨(lx_or_lx h).resolve_left, fun h => h.asymm⟩

variable [Nonempty Λ]

open Classical in
/-- `dl x y` is the first place where `x` and `y` differ (`x ∩ y` in the book; an arbitrary value for `x = y`). -/
noncomputable def dl (x y : Pt Λ) : Λ :=
  if h : ∃ i, x i ≠ y i then wellFounded_lt.min {i | x i ≠ y i} h else Classical.arbitrary Λ

theorem dl_spec {x y : Pt Λ} (h : x ≠ y) : x (dl x y) ≠ y (dl x y) := by
  have h1 : ∃ i, x i ≠ y i := Function.ne_iff.1 h
  rw [dl, dite_eq_left h1]
  exact wellFounded_lt.min_mem {i | x i ≠ y i} h1

theorem eq_of_lt_dl {x y : Pt Λ} {i : Λ} (h : i < dl x y) (hne : x ≠ y) : x i = y i := by
  have h1 : ∃ i, x i ≠ y i := Function.ne_iff.1 hne
  rw [dl, dite_eq_left h1] at h
  by_contra hc
  exact wellFounded_lt.not_lt_min {i | x i ≠ y i} hc h

theorem dl_eq {x y : Pt Λ} {i : Λ} (h1 : ∀ j < i, x j = y j) (h2 : x i ≠ y i) : dl x y = i := by
  have hne : x ≠ y := fun h => h2 (by rw [h])
  rcases lt_trichotomy (dl x y) i with h | h | h
  · exact absurd (h1 _ h) (dl_spec hne)
  · exact h
  · exact absurd (eq_of_lt_dl h hne) h2

theorem dl_comm (x y : Pt Λ) : dl x y = dl y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · exact dl_eq (fun j hj => (eq_of_lt_dl hj h.symm).symm) (dl_spec h.symm).symm

theorem lx.dl_left {x y : Pt Λ} (h : lx x y) : x (dl x y) = false := by
  obtain ⟨i, h1, h2, h3⟩ := h
  rw [dl_eq h1 (by simp [h2, h3]), h2]

theorem lx.dl_right {x y : Pt Λ} (h : lx x y) : y (dl x y) = true := by
  obtain ⟨i, h1, h2, h3⟩ := h
  rw [dl_eq h1 (by simp [h2, h3]), h3]

/-- (19.2), first part. -/
theorem dl_of_lt {x y z : Pt Λ} (hxy : x ≠ y) (hyz : y ≠ z) (h : dl x y < dl y z) : dl x z = dl x y :=
  dl_eq (fun _ hj => (eq_of_lt_dl hj hxy).trans (eq_of_lt_dl (hj.trans h) hyz))
    fun hc => dl_spec hxy (hc.trans (eq_of_lt_dl h hyz).symm)

/-- (19.2), second part. -/
theorem dl_of_gt {x y z : Pt Λ} (hxy : x ≠ y) (hyz : y ≠ z) (h : dl y z < dl x y) : dl x z = dl y z := by
  rw [dl_comm x z, dl_comm y z]
  rw [dl_comm y z, dl_comm x y] at h
  exact dl_of_lt hyz.symm hxy.symm h

/-- (23.9). -/
theorem dl_ne {x y z : Pt Λ} (h1 : lx x y) (h2 : lx y z) : dl x y ≠ dl y z := fun h => by
  have h3 := h1.dl_right
  rw [h, h2.dl_left] at h3
  exact absurd h3 (by simp)

/-! ### Increasing and decreasing sets; sets on which `δ` increases or decreases -/

/-- `X` is increasing: `<` and `≺` agree on `X` (`[X]^r ⊆ K₀`). -/
def Inc (X : Set (Pt Λ)) : Prop := ∀ x ∈ X, ∀ y ∈ X, x < y → lx x y

/-- `X` is decreasing: `<` and `≻` agree on `X` (`[X]^r ⊆ K₁`). -/
def Dec (X : Set (Pt Λ)) : Prop := ∀ x ∈ X, ∀ y ∈ X, x < y → lx y x

/-- `X` is increasing or decreasing. -/
def Mono (X : Set (Pt Λ)) : Prop := Inc X ∨ Dec X

/-- `δ` increases on `X` (for monotone `X` this means `[X]^r ⊆ P₀`). -/
def Up (X : Set (Pt Λ)) : Prop := ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x < y → y < z → dl x y < dl y z

/-- `δ` decreases on `X` (for monotone `X` this means `[X]^r ⊆ P₁`). -/
def Down (X : Set (Pt Λ)) : Prop := ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x < y → y < z → dl y z < dl x y

section sets
variable {X Y : Set (Pt Λ)} {x y z : Pt Λ}

omit [WellFoundedLT Λ] [Nonempty Λ] in
theorem Inc.subset (h : Inc X) (hY : Y ⊆ X) : Inc Y := fun x hx y hy => h x (hY hx) y (hY hy)

omit [WellFoundedLT Λ] [Nonempty Λ] in
theorem Dec.subset (h : Dec X) (hY : Y ⊆ X) : Dec Y := fun x hx y hy => h x (hY hx) y (hY hy)

omit [WellFoundedLT Λ] [Nonempty Λ] in
theorem Mono.subset (h : Mono X) (hY : Y ⊆ X) : Mono Y := h.imp (·.subset hY) (·.subset hY)

theorem Up.subset (h : Up X) (hY : Y ⊆ X) : Up Y :=
  fun x hx y hy z hz => h x (hY hx) y (hY hy) z (hY hz)

theorem Down.subset (h : Down X) (hY : Y ⊆ X) : Down Y :=
  fun x hx y hy z hz => h x (hY hx) y (hY hy) z (hY hz)

/-- (23.9) for monotone sets. -/
theorem Mono.dl_ne (h : Mono X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (h1 : x < y) (h2 : y < z) :
    dl x y ≠ dl y z := by
  rcases h with h | h
  · exact Delta.dl_ne (h x hx y hy h1) (h y hy z hz h2)
  · rw [dl_comm x y, dl_comm y z]
    exact (Delta.dl_ne (h y hy z hz h2) (h x hx y hy h1)).symm

theorem Mono.dl_eq_min (h : Mono X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (h1 : x < y) (h2 : y < z) :
    dl x z = min (dl x y) (dl y z) := by
  rcases lt_or_gt_of_ne (h.dl_ne hx hy hz h1 h2) with h3 | h3
  · rw [min_eq_left h3.le, dl_of_lt h1.ne h2.ne h3]
  · rw [min_eq_right h3.le, dl_of_gt h1.ne h2.ne h3]

/-- Lemma 23.11, `s = 0`. -/
theorem Up.dl_eq (h : Up X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (h1 : x < y) (h2 : y < z) :
    dl x z = dl x y := dl_of_lt h1.ne h2.ne (h x hx y hy z hz h1 h2)

/-- Lemma 23.11, `s = 1`. -/
theorem Down.dl_eq (h : Down X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (h1 : x < y) (h2 : y < z) :
    dl x z = dl y z := dl_of_gt h1.ne h2.ne (h x hx y hy z hz h1 h2)

end sets

/-! ### Order types -/

section order
variable {α : Type u} [LinearOrder α]

/-- `X` has no last element. -/
def NoLast (X : Set α) : Prop := ∀ x ∈ X, ∃ y ∈ X, x < y

/-- The order type of `X` is an initial ordinal. -/
def Initial (X : Set α) : Prop := ∀ x ∈ X, #{y | y ∈ X ∧ y ≤ x} < #X

/-- Every infinite set contains a set of the same size whose order type is an initial ordinal. -/
theorem exists_initial [WellFoundedLT α] {X : Set α} (hX : X.Infinite) : ∃ Y ⊆ X, #Y = #X ∧ Initial Y := by
  have hX0 : ℵ₀ ≤ #X := by rwa [← infinite_iff, infinite_coe_iff]
  -- a common step
  have key : ∀ x, #{y | y ∈ X ∧ y < x} < #X → #{y | y ∈ X ∧ y ≤ x} < #X := fun x hx => by
    have h1 : {y | y ∈ X ∧ y ≤ x} ⊆ {y | y ∈ X ∧ y < x} ∪ {x} := fun y hy => by
      rcases hy.2.lt_or_eq with h | h
      · exact .inl ⟨hy.1, h⟩
      · exact .inr h
    refine ((mk_le_mk_of_subset h1).trans (mk_union_le _ _)).trans_lt (add_lt_of_lt hX0 hx ?_)
    rw [mk_singleton]
    exact one_lt_aleph0.trans_le hX0
  by_cases h : ∃ x ∈ X, #{y | y ∈ X ∧ y < x} = #X
  · obtain ⟨hx, hc⟩ := wellFounded_lt.min_mem {x | x ∈ X ∧ #{y | y ∈ X ∧ y < x} = #X} h
    have hmin : ∀ y ∈ X, y < wellFounded_lt.min {x | x ∈ X ∧ #{y | y ∈ X ∧ y < x} = #X} h →
        #{z | z ∈ X ∧ z < y} < #X := fun y hy hyx =>
      lt_of_le_of_ne (mk_le_mk_of_subset fun z hz => hz.1) fun hc =>
        wellFounded_lt.not_lt_min {x | x ∈ X ∧ #{y | y ∈ X ∧ y < x} = #X} ⟨hy, hc⟩ hyx
    refine ⟨_, fun z hz => hz.1, hc, fun y hy => ?_⟩
    rw [hc]
    refine (mk_le_mk_of_subset ?_).trans_lt (key y (hmin y hy.1 hy.2))
    exact fun z hz => ⟨hz.1.1, hz.2⟩
  · push Not at h
    exact ⟨X, Subset.rfl, rfl, fun x hx => key x (lt_of_le_of_ne (mk_le_mk_of_subset fun z hz => hz.1) (h x hx))⟩

theorem Initial.mk_gt {X : Set α} (h : Initial X) (hX : X.Infinite) {x : α} (hx : x ∈ X) :
    #{y | y ∈ X ∧ x < y} = #X := by
  have hX0 : ℵ₀ ≤ #X := by rwa [← infinite_iff, infinite_coe_iff]
  refine le_antisymm (mk_le_mk_of_subset fun z hz => hz.1) (not_lt.1 fun hc => ?_)
  have h1 : X ⊆ {y | y ∈ X ∧ y ≤ x} ∪ {y | y ∈ X ∧ x < y} := fun y hy =>
    (le_or_gt y x).imp (fun h => ⟨hy, h⟩) fun h => ⟨hy, h⟩
  exact absurd ((mk_le_mk_of_subset h1).trans (mk_union_le _ _)) (not_le.2 (add_lt_of_lt hX0 (h x hx) hc))

theorem Initial.noLast {X : Set α} (h : Initial X) (hX : X.Infinite) : NoLast X := fun x hx => by
  have h1 := h.mk_gt hX hx
  have h2 : ℵ₀ ≤ #X := by rwa [← infinite_iff, infinite_coe_iff]
  rw [← h1, ← infinite_iff, infinite_coe_iff] at h2
  exact h2.nonempty

end order

/-! ### Large sets: the cores of Lemmas 23.5, 23.6, 23.8 and 23.9 (no exponent) -/

section large
variable {X : Set (Pt Λ)}

omit [Nonempty Λ] in
/-- The Claim in the proof of Lemma 23.5. -/
theorem zigzag (hX : X.Infinite) : (∃ Y ⊆ X, #Y = #X ∧ Mono Y) ∨
    ∃ Y ⊆ X, NoLast Y ∧ ∃ x₀ ∈ Y, ∃ x₁ ∈ Y, ∃ x₂ ∈ Y, ∃ x₃ ∈ Y,
      x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ lx x₀ x₁ ∧ lx x₂ x₁ ∧ lx x₂ x₃ := by
  obtain ⟨Y, hYX, hc, hi⟩ := exists_initial hX
  have hY : Y.Infinite := by
    rw [← infinite_coe_iff, infinite_iff, hc, ← infinite_iff, infinite_coe_iff]; exact hX
  by_cases h : ∃ z ∈ Y, Mono {y | y ∈ Y ∧ z < y}
  · obtain ⟨z, hz, h⟩ := h
    exact .inl ⟨_, fun y hy => hYX hy.1, (hi.mk_gt hY hz).trans hc, h⟩
  · right
    push Not at h
    -- beyond every point there are ascents and descents
    have hup : ∀ z ∈ Y, ∃ a ∈ Y, ∃ b ∈ Y, z < a ∧ a < b ∧ lx a b := fun z hz => by
      have h1 : ¬ Dec {y | y ∈ Y ∧ z < y} := fun hd => h z hz (.inr hd)
      unfold Dec at h1
      push Not at h1
      obtain ⟨a, ha, b, hb, hab, hl⟩ := h1
      exact ⟨a, ha.1, b, hb.1, ha.2, hab, (not_lx hab.ne').1 hl⟩
    have hdown : ∀ z ∈ Y, ∃ a ∈ Y, ∃ b ∈ Y, z < a ∧ a < b ∧ lx b a := fun z hz => by
      have h1 : ¬ Inc {y | y ∈ Y ∧ z < y} := fun hd => h z hz (.inl hd)
      unfold Inc at h1
      push Not at h1
      obtain ⟨a, ha, b, hb, hab, hl⟩ := h1
      exact ⟨a, ha.1, b, hb.1, ha.2, hab, (not_lx hab.ne).1 hl⟩
    refine ⟨Y, hYX, hi.noLast hY, ?_⟩
    obtain ⟨z, hz⟩ := hY.nonempty
    obtain ⟨x₀, h0, z₁, hz1, -, h01, hl0⟩ := hup z hz
    obtain ⟨y₁, hy1, z₂, hz2, h11, h12, hl1⟩ := hdown z₁ hz1
    obtain ⟨y₂, hy2, x₃, h3, h22, h23, hl2⟩ := hup z₂ hz2
    -- `x₁` is the larger one of `z₁`, `y₁`, and `x₂` is the smaller one of `z₂`, `y₂`
    obtain ⟨x₁, h1, h1a, h1b, h1c, h1d⟩ : ∃ x₁ ∈ Y, x₀ < x₁ ∧ x₁ < z₂ ∧ lx x₀ x₁ ∧ lx z₂ x₁ := by
      rcases lx_or_lx h11.ne with h | h
      · exact ⟨y₁, hy1, h01.trans h11, h12, hl0.trans h, hl1⟩
      · exact ⟨z₁, hz1, h01, h11.trans h12, hl0, hl1.trans h⟩
    obtain ⟨x₂, h2, h2a, h2b, h2c, h2d⟩ : ∃ x₂ ∈ Y, x₁ < x₂ ∧ x₂ < x₃ ∧ lx x₂ x₁ ∧ lx x₂ x₃ := by
      rcases lx_or_lx h22.ne with h | h
      · exact ⟨z₂, hz2, h1b, h22.trans h23, h1d, h.trans hl2⟩
      · exact ⟨y₂, hy2, h1b.trans h22, h23, h.trans h1d, hl2⟩
    exact ⟨x₀, h0, x₁, h1, x₂, h2, x₃, h3, h1a, h2a, h2b, h1c, h2c, h2d⟩

/-- In a monotone set without last element, `dl x u` is constant from some `u` on, and then it is smaller than `dl u v`. -/
theorem Mono.exists_stable (hX : Mono X) (hn : NoLast X) {x : Pt Λ} (hx : x ∈ X) :
    ∃ y ∈ X, x < y ∧ ∀ u ∈ X, ∀ v ∈ X, y ≤ u → u < v → dl x u < dl u v := by
  have hne : ∃ i, ∃ y ∈ X, x < y ∧ dl x y = i := by
    obtain ⟨y, hy, hxy⟩ := hn x hx
    exact ⟨_, y, hy, hxy, rfl⟩
  obtain ⟨y, hy, hxy, h1⟩ := wellFounded_lt.min_mem {i | ∃ y ∈ X, x < y ∧ dl x y = i} hne
  have hmin : ∀ u ∈ X, x < u → dl x y ≤ dl x u := fun u hu hxu => by
    rw [h1]
    exact not_lt.1 (wellFounded_lt.not_lt_min {i | ∃ y ∈ X, x < y ∧ dl x y = i} ⟨u, hu, hxu, rfl⟩)
  have hconst : ∀ u ∈ X, y ≤ u → dl x u = dl x y := fun u hu hyu => by
    rcases hyu.eq_or_lt with rfl | hyu
    · rfl
    · refine le_antisymm ?_ (hmin u hu (hxy.trans hyu))
      rw [hX.dl_eq_min hx hy hu hxy hyu]
      exact min_le_left _ _
  refine ⟨y, hy, hxy, fun u hu v hv hyu huv => ?_⟩
  have hxu := hxy.trans_le hyu
  have h2 := hX.dl_eq_min hx hu hv hxu huv
  rw [hconst v hv (hyu.trans huv.le), ← hconst u hu hyu] at h2
  exact lt_of_le_of_ne (min_eq_left_iff.1 h2.symm) (hX.dl_ne hx hu hv hxu huv)

/-- Thinning out: in a set of regular size there is a subset of the same size that is closed under a given function. -/
theorem exists_thin {α : Type u} [LinearOrder α] [WellFoundedLT α] {X : Set α} (hr : (#X).IsRegular)
    (hi : Initial X) (g : α → α) (hg : ∀ x ∈ X, g x ∈ X) :
    ∃ Y ⊆ X, #Y = #X ∧ ∀ x ∈ Y, ∀ u ∈ Y, x < u → g x ≤ u := by
  obtain ⟨Y, hY⟩ := zorn_subset {Y : Set α | Y ⊆ X ∧ ∀ x ∈ Y, ∀ u ∈ Y, x < u → g x ≤ u} (fun c hc hch => by
    refine ⟨⋃₀ c, ⟨sUnion_subset fun Y hY => (hc hY).1, ?_⟩, fun Y hY => subset_sUnion_of_mem hY⟩
    rintro x ⟨A, hA, hxA⟩ u ⟨B, hB, huB⟩ hxu
    rcases hch.total hA hB with h | h
    · exact (hc hB).2 x (h hxA) u huB hxu
    · exact (hc hA).2 x hxA u (h huB) hxu)
  refine ⟨Y, hY.prop.1, le_antisymm (mk_le_mk_of_subset hY.prop.1) (not_lt.1 fun hlt => ?_), hY.prop.2⟩
  -- `Y` is small, hence bounded, also together with the values of `g`; so it is not maximal
  have h1 : #(⋃ x ∈ Y, ({y | y ∈ X ∧ y ≤ x} ∪ {y | y ∈ X ∧ y ≤ g x} : Set α)) < #X := by
    refine (card_biUnion_lt_iff_forall_of_isRegular hr hlt).2 fun x hx => ?_
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt hr.aleph0_le (hi x (hY.prop.1 hx)) (hi _ (hg x (hY.prop.1 hx))))
  obtain ⟨b, hb, hb1⟩ : ∃ b ∈ X, b ∉ ⋃ x ∈ Y, ({y | y ∈ X ∧ y ≤ x} ∪ {y | y ∈ X ∧ y ≤ g x} : Set α) := by
    by_contra! hc
    exact absurd (mk_le_mk_of_subset hc) (not_le.2 h1)
  simp only [mem_iUnion, not_exists, mem_union, mem_ofPred_eq, not_or, not_and, not_le] at hb1
  have h2 : insert b Y ⊆ Y := by
    refine hY.le_of_ge ⟨insert_subset hb hY.prop.1, ?_⟩ (subset_insert b Y)
    rintro x (rfl | hx) u (rfl | hu) hxu
    · exact absurd hxu (lt_irrefl _)
    · exact absurd hxu ((hb1 u hu).1 hb).not_gt
    · exact ((hb1 x hx).2 hb).le
    · exact hY.prop.2 x hx u hu hxu
  exact lt_irrefl _ ((hb1 b (h2 (mem_insert b Y))).1 hb)

/-- Lemma 23.6: a monotone set of regular size contains a set of the same size on which `δ` increases. -/
theorem lemma_23_6 (hX : Mono X) (hr : (#X).IsRegular) : ∃ Y ⊆ X, #Y = #X ∧ Up Y := by
  have hinf : X.Infinite := by rw [← infinite_coe_iff, infinite_iff]; exact hr.aleph0_le
  obtain ⟨Z, hZX, hc, hi⟩ := exists_initial hinf
  have hZ : Z.Infinite := by rw [← infinite_coe_iff, infinite_iff, hc]; exact hr.aleph0_le
  choose! g hg using fun x (hx : x ∈ Z) => (hX.subset hZX).exists_stable (hi.noLast hZ) hx
  obtain ⟨Y, hYZ, hcY, hY⟩ := exists_thin (hc ▸ hr) hi g fun x hx => (hg x hx).1
  exact ⟨Y, hYZ.trans hZX, hcY.trans hc, fun x hx y hy z hz hxy hyz =>
    (hg x (hYZ hx)).2.2 y (hYZ hy) z (hYZ hz) (hY x hx y hy hxy) hyz⟩

/-- Lemma 23.8: a set on which `δ` decreases is finite. -/
theorem lemma_23_8 (h : Down X) : X.Finite := by
  by_contra hX
  obtain ⟨Y, hYX, hc, hi⟩ := exists_initial (X := X) hX
  have hY : Y.Infinite := by
    rw [← infinite_coe_iff, infinite_iff, hc, ← infinite_iff, infinite_coe_iff]; exact hX
  have hn := hi.noLast hY
  obtain ⟨a, ha⟩ := hY.nonempty
  obtain ⟨b, hb, hab⟩ := hn a ha
  obtain ⟨x, hx, y, hy, hxy, h1⟩ := wellFounded_lt.min_mem {i | ∃ x ∈ Y, ∃ y ∈ Y, x < y ∧ dl x y = i}
    ⟨_, a, ha, b, hb, hab, rfl⟩
  obtain ⟨z, hz, hyz⟩ := hn y hy
  have h2 := h x (hYX hx) y (hYX hy) z (hYX hz) hxy hyz
  rw [h1] at h2
  exact wellFounded_lt.not_lt_min {i | ∃ x ∈ Y, ∃ y ∈ Y, x < y ∧ dl x y = i} ⟨y, hy, z, hz, hyz, rfl⟩ h2

/-- The Claim in the proof of Lemma 23.9. -/
theorem Mono.zigzag_dl (hm : Mono X) (hX : X.Infinite) : (∃ Y ⊆ X, #Y = #X ∧ Up Y) ∨
    ∃ Y ⊆ X, NoLast Y ∧ ∃ x₀ ∈ Y, ∃ x₁ ∈ Y, ∃ x₂ ∈ Y, ∃ x₃ ∈ Y, ∃ x₄ ∈ Y, ∃ x₅ ∈ Y,
      x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄ ∧ x₄ < x₅ ∧
      dl x₀ x₁ < dl x₁ x₂ ∧ dl x₂ x₃ < dl x₁ x₂ ∧ dl x₂ x₃ < dl x₃ x₄ ∧ dl x₄ x₅ < dl x₃ x₄ := by
  obtain ⟨Y, hYX, hc, hi⟩ := exists_initial hX
  have hY : Y.Infinite := by
    rw [← infinite_coe_iff, infinite_iff, hc, ← infinite_iff, infinite_coe_iff]; exact hX
  have hn := hi.noLast hY
  have hmY := hm.subset hYX
  by_cases h : ∃ z ∈ Y, Up {y | y ∈ Y ∧ z < y}
  · obtain ⟨z, hz, h⟩ := h
    exact .inl ⟨_, fun y hy => hYX hy.1, (hi.mk_gt hY hz).trans hc, h⟩
  · right
    push Not at h
    -- beyond every point `δ` goes down somewhere
    have hdown : ∀ z ∈ Y, ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, z < a ∧ a < b ∧ b < c ∧ dl b c < dl a b := fun z hz => by
      have h1 := h z hz
      unfold Up at h1
      push Not at h1
      obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hl⟩ := h1
      exact ⟨a, ha.1, b, hb.1, c, hc.1, ha.2, hab, hbc, lt_of_le_of_ne hl (hmY.dl_ne ha.1 hb.1 hc.1 hab hbc).symm⟩
    refine ⟨Y, hYX, hn, ?_⟩
    obtain ⟨x₀, h0⟩ := hY.nonempty
    obtain ⟨y₀, hy0, h0y, hs0⟩ := hmY.exists_stable hn h0
    obtain ⟨x₁, h1, x₂, h2, c, hcY, hy1, h12, h2c, hd1⟩ := hdown y₀ hy0
    obtain ⟨y₂, hy2, h2y, hs2⟩ := hmY.exists_stable hn h2
    obtain ⟨x₃, h3, x₄, h4, x₅, h5, hz3, h34, h45, hd2⟩ := hdown (max c y₂) (by
      rcases max_choice c y₂ with h | h <;> rw [h] <;> assumption)
    have hc3 : c < x₃ := (le_max_left _ _).trans_lt hz3
    have hy3 : y₂ < x₃ := (le_max_right _ _).trans_lt hz3
    refine ⟨x₀, h0, x₁, h1, x₂, h2, x₃, h3, x₄, h4, x₅, h5, h0y.trans hy1, h12, h2c.trans hc3, h34, h45,
      hs0 x₁ h1 x₂ h2 hy1.le h12, ?_, hs2 x₃ h3 x₄ h4 hy3.le h34, hd2⟩
    rw [hmY.dl_eq_min h2 hcY h3 h2c hc3]
    exact (min_le_left _ _).trans_lt hd1

end large

/-! ### Lists of consecutive values -/

section consec
variable {α β : Type*} (f : α → α → β)

/-- The list `f x₀ x₁, f x₁ x₂, …` of a list `x₀, x₁, …`. -/
def consec (f : α → α → β) : List α → List β
  | [] => []
  | [_] => []
  | x :: y :: l => f x y :: consec f (y :: l)

@[simp] theorem consec_nil : consec f [] = [] := rfl
@[simp] theorem consec_singleton (x : α) : consec f [x] = [] := rfl
@[simp] theorem consec_cons (x y : α) (l : List α) : consec f (x :: y :: l) = f x y :: consec f (y :: l) := rfl

@[simp] theorem length_consec : ∀ l : List α, (consec f l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by simp [length_consec (y :: l)]

theorem consec_tail : ∀ l : List α, consec f l.tail = (consec f l).tail
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

theorem consec_dropLast : ∀ l : List α, consec f l.dropLast = (consec f l).dropLast
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | x :: y :: z :: l => by
    have h := consec_dropLast (y :: z :: l)
    simp only [List.dropLast_cons_cons, consec_cons] at h ⊢
    rw [h]

theorem consec_prefix : ∀ {l l' : List α}, l <+: l' → consec f l <+: consec f l'
  | [], _, _ => List.nil_prefix
  | [_], _, _ => List.nil_prefix
  | x :: y :: l, l', h => by
    obtain ⟨m, rfl⟩ := h
    have h1 := consec_prefix (l := y :: l) (l' := y :: l ++ m) ⟨m, rfl⟩
    simp only [List.cons_append, consec_cons, List.cons_prefix_cons, true_and] at h1 ⊢
    exact h1

theorem forall_mem_consec {p : β → Prop} : ∀ l : List α, (∀ b ∈ consec f l, p b) ↔ l.IsChain fun x y => p (f x y)
  | [] => by simp
  | [_] => by simp
  | x :: y :: l => by
    have h := forall_mem_consec (p := p) (y :: l)
    simp only [consec_cons, List.mem_cons, forall_eq_or_imp, List.isChain_cons_cons]
    rw [h]

end consec

/-- All entries of the list are equal. -/
def Const (e : List Bool) : Prop := ∃ b, ∀ c ∈ e, c = b

theorem not_const {e : List Bool} (h0 : false ∈ e) (h1 : true ∈ e) : ¬ Const e := fun ⟨b, hb⟩ => by
  have h2 := (hb _ h0).trans (hb _ h1).symm
  simp at h2

theorem const_of_length_le_one : ∀ {e : List Bool}, e.length ≤ 1 → Const e
  | [], _ => ⟨true, by simp⟩
  | [a], _ => ⟨a, by simp⟩
  | _ :: _ :: _, h => by simp at h

theorem const_of_prefix : ∀ {k e : List Bool}, k <+: e.dropLast → k <+: e.tail → Const k
  | [], _, _, _ => ⟨true, by simp⟩
  | [a], _, _, _ => ⟨a, by simp⟩
  | a :: b :: k, [], h1, _ => by simp at h1
  | a :: b :: k, [c], h1, _ => by simp at h1
  | a :: b :: k, [c, d], h1, _ => by simp at h1
  | a :: b :: k, c :: d :: d' :: e, h1, h2 => by
    simp only [List.dropLast_cons_cons, List.cons_prefix_cons, List.tail_cons] at h1 h2
    obtain ⟨v, hv⟩ := const_of_prefix (k := b :: k) (e := d :: d' :: e)
      (by simp only [List.dropLast_cons_cons, List.cons_prefix_cons]; exact h1.2)
      (by simp only [List.tail_cons, List.cons_prefix_cons]; exact h2.2)
    refine ⟨v, fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [h2.1, ← h1.2.1]; exact hv b (by simp)
    · exact hv c hc

/-- The combinatorial content of Lemmas 23.3 b) and 23.10. -/
theorem const_of_zigzag {e : List Bool} (h : 4 ≤ e.length)
    (h1 : Const e.dropLast ∨ [false, true, false] <+: e.dropLast)
    (h2 : Const e.tail ∨ [false, true, false] <+: e.tail) : Const e := by
  match e, h with
  | a :: b :: c :: d :: e, _ =>
    simp only [List.dropLast_cons_cons, List.cons_prefix_cons, List.tail_cons] at h1 h2
    rcases h1 with ⟨v, hv⟩ | ⟨rfl, rfl, rfl, -⟩
    · have ha := hv a (by simp)
      have hb := hv b (by simp)
      have hc := hv c (by simp)
      rcases h2 with ⟨w, hw⟩ | ⟨h3, h4, -⟩
      · have hw1 := hw b (by simp)
        refine ⟨v, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ha
        · rw [hw x hx, ← hw1, hb]
      · rw [hb] at h3; rw [hc, ← h3] at h4; simp at h4
    · rcases h2 with ⟨w, hw⟩ | ⟨h3, -⟩
      · have h3 := hw true (by simp)
        have h4 := hw false (by simp)
        rw [← h3] at h4; simp at h4
      · simp at h3

/-! ### Finite sets as increasing lists -/

section sort
variable {α : Type u} [LinearOrder α]

theorem pairwise_sort_lt (s : Finset α) : s.sort.Pairwise (· < ·) := (Finset.sortedLT_sort s).pairwise

theorem sort_toFinset {l : List α} (hl : l.Pairwise (· < ·)) : l.toFinset.sort = l :=
  (List.toFinset_sort (· ≤ ·) (hl.imp ne_of_lt)).2 (hl.imp le_of_lt)

theorem card_toFinset {l : List α} (hl : l.Pairwise (· < ·)) : l.toFinset.card = l.length := by
  rw [← Finset.length_sort (· ≤ ·), sort_toFinset hl]

theorem coe_toFinset_subset {l : List α} {X : Set α} (h : ∀ x ∈ l, x ∈ X) : (l.toFinset : Set α) ⊆ X := by
  rw [List.coe_toFinset]; exact h

theorem coe_eq_sort (s : Finset α) : (s : Set α) = {x | x ∈ s.sort} := by ext x; simp

theorem forall_lt_iff_pairwise {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise (· < ·) →
    ((∀ x ∈ l, ∀ y ∈ l, x < y → R x y) ↔ l.Pairwise R)
  | [], _ => by simp
  | a :: l, h => by
    rw [List.pairwise_cons] at h ⊢
    rw [← forall_lt_iff_pairwise h.2]
    constructor
    · exact fun h1 => ⟨fun b hb => h1 a (by simp) b (by simp [hb]) (h.1 b hb),
        fun x hx y hy => h1 x (by simp [hx]) y (by simp [hy])⟩
    · rintro ⟨h1, h2⟩ x hx y hy hxy
      rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
      · exact absurd hxy (lt_irrefl _)
      · exact h1 y hy'
      · exact absurd hxy (h.1 x hx').not_gt
      · exact h2 x hx' y hy' hxy

theorem isChain_congr {R S : α → α → Prop} (h : ∀ x y, x < y → (R x y ↔ S x y)) :
    ∀ {l : List α}, l.Pairwise (· < ·) → (l.IsChain R ↔ l.IsChain S)
  | [], _ => by simp
  | [_], _ => by simp
  | x :: y :: l, hl => by
    rw [List.isChain_cons_cons, List.isChain_cons_cons, isChain_congr h (List.pairwise_cons.1 hl).2,
      h x y ((List.pairwise_cons.1 hl).1 y (by simp))]

theorem NoLast.exists_gt {X : Set α} (hX : NoLast X) (hne : X.Nonempty) :
    ∀ l : List α, (∀ x ∈ l, x ∈ X) → ∃ y ∈ X, ∀ x ∈ l, x < y
  | [], _ => by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, by simp⟩
  | a :: l, h => by
    obtain ⟨y, hy, hy1⟩ := NoLast.exists_gt hX hne l fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨z, hz, hz1⟩ := hX (max a y) (by
      rcases max_choice a y with h' | h' <;> rw [h']
      · exact h a (by simp)
      · exact hy)
    refine ⟨z, hz, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_left _ _).trans_lt hz1
    · exact (hy1 x hx).trans ((le_max_right _ _).trans_lt hz1)

/-- In a set without last element, an increasing list is the beginning of a finite set with `r` elements. -/
theorem NoLast.exists_finset {X : Set α} (hX : NoLast X) (hne : X.Nonempty) {l : List α} (hl : l.Pairwise (· < ·))
    (hlX : ∀ x ∈ l, x ∈ X) {r : ℕ} (hr : l.length ≤ r) : ∃ s : Finset α, s.card = r ∧ ↑s ⊆ X ∧ l <+: s.sort := by
  have h : ∃ l' : List α, l'.Pairwise (· < ·) ∧ l'.length = r ∧ (∀ x ∈ l', x ∈ X) ∧ l <+: l' := by
    induction r, hr using Nat.le_induction with
    | base => exact ⟨l, hl, rfl, hlX, List.prefix_rfl⟩
    | succ n _ ih =>
      obtain ⟨l', h1, h2, h3, h4⟩ := ih
      obtain ⟨y, hy, hy1⟩ := hX.exists_gt hne l' h3
      refine ⟨l' ++ [y], List.pairwise_append.2 ⟨h1, by simp, fun a ha b hb => ?_⟩, by simp [h2], fun x hx => ?_,
        h4.trans (List.prefix_append _ _)⟩
      · rw [List.mem_singleton.1 hb]; exact hy1 a ha
      · rcases List.mem_append.1 hx with hx | hx
        · exact h3 x hx
        · rw [List.mem_singleton.1 hx]; exact hy
  obtain ⟨l', h1, h2, h3, h4⟩ := h
  exact ⟨l'.toFinset, (card_toFinset h1).trans h2, fun x hx => h3 x (by simpa using hx), by rwa [sort_toFinset h1]⟩

omit [LinearOrder α] in
/-- A finite subset of `X` can be enlarged to a subset with `r` elements. -/
theorem exists_superset {X : Set α} {t : Finset α} (ht : ↑t ⊆ X) {r : ℕ} (hr : t.card ≤ r)
    (hX : (r : Cardinal.{u}) ≤ #X) : ∃ s : Finset α, t ⊆ s ∧ ↑s ⊆ X ∧ s.card = r := by
  classical
  obtain ⟨q, hpX, hq⟩ := le_mk_iff_exists_subset.1 hX
  obtain ⟨p, rfl, hp⟩ := mk_set_eq_nat_iff_finset.1 hq
  obtain ⟨s, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_union_left (s₁ := t) (s₂ := p)) hr
    (hp ▸ Finset.card_le_card Finset.subset_union_right)
  refine ⟨s, h1, fun x hx => ?_, h3⟩
  rcases Finset.mem_union.1 (h2 hx) with h | h
  · exact ht h
  · exact hpX h

omit [LinearOrder α] in
/-- If all `n`-subsets of each `(n+1)`-subset of `X` behave alike, then all `n`-subsets of `X` behave alike. -/
theorem same_of_succ {n : ℕ} {X : Set α} {Q : Finset α → Prop}
    (h : ∀ w : Finset α, w.card = n + 1 → ↑w ⊆ X → ∀ u ⊆ w, ∀ v ⊆ w, u.card = n → v.card = n → Q u → Q v)
    {u v : Finset α} (hu : ↑u ⊆ X) (hv : ↑v ⊆ X) (hun : u.card = n) (hvn : v.card = n) (hQ : Q u) : Q v := by
  classical
  induction hk : (v \ u).card generalizing u with
  | zero =>
    have h1 : v ⊆ u := by rwa [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
    rwa [Finset.eq_of_subset_of_card_le h1 (by rw [hun, hvn])]
  | succ k ih =>
    obtain ⟨x, hx⟩ : (v \ u).Nonempty := Finset.card_pos.1 (by omega)
    have h2 : (u \ v).card = (v \ u).card := Finset.card_sdiff_comm (by rw [hun, hvn])
    obtain ⟨y, hy⟩ : (u \ v).Nonempty := Finset.card_pos.1 (by omega)
    rw [Finset.mem_sdiff] at hx hy
    have h3 : (insert x (u.erase y)).card = n := by
      rw [Finset.card_insert_of_notMem (fun h => hx.2 (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hy.1, hun]
      have := Finset.card_pos.2 ⟨y, hy.1⟩
      omega
    have h4 : (insert x (u.erase y) : Finset α) ⊆ insert x u := Finset.insert_subset_insert _ (Finset.erase_subset _ _)
    have h5 : (↑(insert x u) : Set α) ⊆ X := by
      rw [Finset.coe_insert]
      exact insert_subset (hv hx.1) hu
    refine ih (u := insert x (u.erase y)) (fun z hz => h5 (h4 hz)) h3
      (h (insert x u) (by rw [Finset.card_insert_of_notMem hx.2, hun]) h5 u (Finset.subset_insert _ _) _ h4 hun h3 hQ) ?_
    have h6 : v \ insert x (u.erase y) = (v \ u).erase x := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h2, h1, fun hzu => h3 ?_ hzu⟩
        rintro rfl
        exact hy.2 h1
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, h1, fun _ => h3⟩
    rw [h6, Finset.card_erase_of_mem (Finset.mem_sdiff.2 hx), hk]
    rfl

end sort

/-! ### The sequences `η`, `δ`, `ζ` of a finite set (Definition 23.1) -/

section eta

open Classical in
/-- The sequence `η` of an increasing list: the entry of `x_i, x_{i+1}` is `false` if `x_i ≺ x_{i+1}`, and `true` if `x_i ≻ x_{i+1}`. -/
noncomputable def etaL (l : List (Pt Λ)) : List Bool := consec (fun x y => decide (lx y x)) l

/-- The sequence `ζ(δ)` of an increasing list: the entry of `δ_i, δ_{i+1}` is `false` if `δ_i < δ_{i+1}`, and `true` if `δ_i > δ_{i+1}`. -/
noncomputable def zetaL (l : List (Pt Λ)) : List Bool := consec (fun a b => decide (b < a)) (consec dl l)

/-- `η(u)`, a sequence of length `|u| - 1`; see (23.1). -/
noncomputable def eta (s : Finset (Pt Λ)) : List Bool := etaL s.sort

/-- `ζ(δ(u))`, a sequence of length `|u| - 2`; see (23.7). -/
noncomputable def zeta (s : Finset (Pt Λ)) : List Bool := zetaL s.sort

/-- `δ(u)` as a set; see (23.5). -/
noncomputable def delta (s : Finset (Pt Λ)) : Finset Λ := (consec dl s.sort).toFinset

omit [WellFoundedLT Λ] [Nonempty Λ] in
@[simp] theorem length_eta (s : Finset (Pt Λ)) : (eta s).length = s.card - 1 := by simp [eta, etaL]

@[simp] theorem length_zeta (s : Finset (Pt Λ)) : (zeta s).length = s.card - 2 := by
  simp [zeta, zetaL, Nat.sub_sub]

omit [WellFoundedLT Λ] [Nonempty Λ] in
theorem etaL_prefix {l l' : List (Pt Λ)} (h : l <+: l') : etaL l <+: etaL l' := consec_prefix _ h

theorem zetaL_prefix {l l' : List (Pt Λ)} (h : l <+: l') : zetaL l <+: zetaL l' := consec_prefix _ (consec_prefix _ h)

omit [Nonempty Λ] in
theorem etaL_false_iff {l : List (Pt Λ)} (hl : l.Pairwise (· < ·)) :
    (∀ b ∈ etaL l, b = false) ↔ Inc {x | x ∈ l} := by
  have : IsTrans (Pt Λ) lx := ⟨fun _ _ _ => lx.trans⟩
  rw [show Inc {x | x ∈ l} ↔ l.Pairwise lx from forall_lt_iff_pairwise hl, ← List.isChain_iff_pairwise, etaL,
    forall_mem_consec]
  refine isChain_congr (fun x y hxy => ?_) hl
  rw [decide_eq_false_iff_not, not_lx hxy.ne']

omit [WellFoundedLT Λ] [Nonempty Λ] in
theorem etaL_true_iff {l : List (Pt Λ)} (hl : l.Pairwise (· < ·)) :
    (∀ b ∈ etaL l, b = true) ↔ Dec {x | x ∈ l} := by
  have : IsTrans (Pt Λ) fun x y => lx y x := ⟨fun _ _ _ h1 h2 => h2.trans h1⟩
  rw [show Dec {x | x ∈ l} ↔ l.Pairwise (fun x y => lx y x) from forall_lt_iff_pairwise hl,
    ← List.isChain_iff_pairwise, etaL, forall_mem_consec]
  exact isChain_congr (fun x y _ => by simp) hl

omit [Nonempty Λ] in
theorem const_etaL {l : List (Pt Λ)} (hl : l.Pairwise (· < ·)) : Const (etaL l) ↔ Mono {x | x ∈ l} := by
  rw [Mono, ← etaL_false_iff hl, ← etaL_true_iff hl]
  constructor
  · rintro ⟨b, hb⟩
    cases b
    · exact .inl hb
    · exact .inr hb
  · rintro (h | h)
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩

theorem Up.cons {x y : Pt Λ} {Y : Set (Pt Λ)} (hx : ∀ c ∈ Y, x < c) (hy : y ∈ Y) (hmin : ∀ c ∈ Y, y ≤ c)
    (hY : Up Y) (key : ∀ c ∈ Y, y < c → dl x y < dl y c) : Up (insert x Y) := by
  have hle : ∀ c ∈ insert x Y, x ≤ c := by
    rintro c (rfl | hc)
    · exact le_rfl
    · exact (hx c hc).le
  have hin : ∀ c ∈ insert x Y, x < c → c ∈ Y := fun c hc h => hc.resolve_left h.ne'
  intro a ha b hb c hc hab hbc
  have hb' := hin b hb ((hle a ha).trans_lt hab)
  have hc' := hin c hc (((hle a ha).trans_lt hab).trans hbc)
  rcases ha with rfl | ha
  · rcases (hmin b hb').eq_or_lt with rfl | hyb
    · exact key c hc' hbc
    · rw [dl_of_lt (hx y hy).ne hyb.ne (key b hb' hyb)]
      exact (key b hb' hyb).trans (hY y hy b hb' c hc' hyb hbc)
  · exact hY a ha b hb' c hc' hab hbc

theorem Down.cons {x y : Pt Λ} {Y : Set (Pt Λ)} (hx : ∀ c ∈ Y, x < c) (hy : y ∈ Y) (hmin : ∀ c ∈ Y, y ≤ c)
    (hY : Down Y) (key : ∀ c ∈ Y, y < c → dl y c < dl x y) : Down (insert x Y) := by
  have hle : ∀ c ∈ insert x Y, x ≤ c := by
    rintro c (rfl | hc)
    · exact le_rfl
    · exact (hx c hc).le
  have hin : ∀ c ∈ insert x Y, x < c → c ∈ Y := fun c hc h => hc.resolve_left h.ne'
  intro a ha b hb c hc hab hbc
  have hb' := hin b hb ((hle a ha).trans_lt hab)
  have hc' := hin c hc (((hle a ha).trans_lt hab).trans hbc)
  rcases ha with rfl | ha
  · rcases (hmin b hb').eq_or_lt with rfl | hyb
    · exact key c hc' hbc
    · rw [dl_of_gt (hx y hy).ne hyb.ne (key b hb' hyb)]
      exact hY y hy b hb' c hc' hyb hbc
  · exact hY a ha b hb' c hc' hab hbc

theorem mem_zetaL_cons {b : Bool} {x : Pt Λ} : ∀ {l : List (Pt Λ)}, b ∈ zetaL l → b ∈ zetaL (x :: l)
  | [], h => by simp [zetaL] at h
  | [_], h => by simp [zetaL] at h
  | _ :: _ :: _, h => List.mem_cons_of_mem _ h

theorem up_of_zetaL : ∀ {l : List (Pt Λ)}, l.Pairwise (· < ·) → Mono {x | x ∈ l} → (∀ b ∈ zetaL l, b = false) →
    Up {x | x ∈ l}
  | [], _, _, _ => fun x hx => by simp at hx
  | [a], _, _, _ => fun x hx y hy z hz hxy => by
    simp only [List.mem_singleton, mem_ofPred_eq] at hx hy
    exact absurd hxy (by rw [hx, hy]; exact lt_irrefl _)
  | x :: y :: l, hl, hm, h => by
    have hl1 := List.pairwise_cons.1 hl
    have hl2 := List.pairwise_cons.1 hl1.2
    have IH := up_of_zetaL hl1.2 (hm.subset fun z hz => List.mem_cons_of_mem _ hz) fun b hb => h b (mem_zetaL_cons hb)
    have hset : {w | w ∈ x :: y :: l} = insert x {w | w ∈ y :: l} := by ext w; simp
    rw [hset]
    refine Up.cons (y := y) (fun c hc => hl1.1 c hc) (by simp) (fun c hc => ?_) IH fun c hc hyc => ?_
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact le_rfl
      · exact (hl2.1 c hc).le
    · match l, hl, hm, h, hl1, hl2, IH, hc with
      | [], _, _, _, _, _, _, hc => simp at hc; exact absurd hyc (by rw [hc]; exact lt_irrefl _)
      | z :: l, _, hm, h, hl1, hl2, IH, hc =>
        have h1 : dl x y < dl y z := by
          have h2 := h _ (List.mem_cons_self ..)
          rw [decide_eq_false_iff_not, not_lt] at h2
          exact lt_of_le_of_ne h2 (hm.dl_ne (by simp) (by simp) (by simp) (hl1.1 y (by simp)) (hl2.1 z (by simp)))
        rcases List.mem_cons.1 hc with rfl | hc
        · exact absurd hyc (lt_irrefl _)
        rcases List.mem_cons.1 hc with rfl | hc
        · exact h1
        · rwa [IH.dl_eq (y := z) (by simp) (by simp) (by simp [hc]) (hl2.1 z (by simp))
            ((List.pairwise_cons.1 hl2.2).1 c hc)]

theorem down_of_zetaL : ∀ {l : List (Pt Λ)}, l.Pairwise (· < ·) → (∀ b ∈ zetaL l, b = true) → Down {x | x ∈ l}
  | [], _, _ => fun x hx => by simp at hx
  | [a], _, _ => fun x hx y hy z hz hxy => by
    simp only [List.mem_singleton, mem_ofPred_eq] at hx hy
    exact absurd hxy (by rw [hx, hy]; exact lt_irrefl _)
  | x :: y :: l, hl, h => by
    have hl1 := List.pairwise_cons.1 hl
    have hl2 := List.pairwise_cons.1 hl1.2
    have IH := down_of_zetaL hl1.2 fun b hb => h b (mem_zetaL_cons hb)
    have hset : {w | w ∈ x :: y :: l} = insert x {w | w ∈ y :: l} := by ext w; simp
    rw [hset]
    refine Down.cons (y := y) (fun c hc => hl1.1 c hc) (by simp) (fun c hc => ?_) IH fun c hc hyc => ?_
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact le_rfl
      · exact (hl2.1 c hc).le
    · match l, hl, h, hl1, hl2, IH, hc with
      | [], _, _, _, _, _, hc => simp at hc; exact absurd hyc (by rw [hc]; exact lt_irrefl _)
      | z :: l, _, h, hl1, hl2, IH, hc =>
        have h1 : dl y z < dl x y := by
          have h2 := h _ (List.mem_cons_self ..)
          rwa [decide_eq_true_iff] at h2
        rcases List.mem_cons.1 hc with rfl | hc
        · exact absurd hyc (lt_irrefl _)
        rcases List.mem_cons.1 hc with rfl | hc
        · exact h1
        · have h3 := hl2.1 z (by simp)
          have h4 := (List.pairwise_cons.1 hl2.2).1 c hc
          rw [IH.dl_eq (y := z) (by simp) (by simp) (by simp [hc]) h3 h4]
          exact (IH y (by simp) z (by simp) c (by simp [hc]) h3 h4).trans h1

theorem zetaL_of_up : ∀ {l : List (Pt Λ)}, l.Pairwise (· < ·) → Up {x | x ∈ l} → ∀ b ∈ zetaL l, b = false
  | [], _, _ => by simp [zetaL]
  | [_], _, _ => by simp [zetaL]
  | [_, _], _, _ => by simp [zetaL]
  | x :: y :: z :: l, hl, h => fun b hb => by
    have hl1 := List.pairwise_cons.1 hl
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [decide_eq_false_iff_not]
      exact (h x (by simp) y (by simp) z (by simp) (hl1.1 y (by simp)) ((List.pairwise_cons.1 hl1.2).1 z (by simp))).not_gt
    · exact zetaL_of_up hl1.2 (h.subset fun w hw => List.mem_cons_of_mem _ hw) b hb

theorem zetaL_of_down : ∀ {l : List (Pt Λ)}, l.Pairwise (· < ·) → Down {x | x ∈ l} → ∀ b ∈ zetaL l, b = true
  | [], _, _ => by simp [zetaL]
  | [_], _, _ => by simp [zetaL]
  | [_, _], _, _ => by simp [zetaL]
  | x :: y :: z :: l, hl, h => fun b hb => by
    have hl1 := List.pairwise_cons.1 hl
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [decide_eq_true_iff]
      exact h x (by simp) y (by simp) z (by simp) (hl1.1 y (by simp)) ((List.pairwise_cons.1 hl1.2).1 z (by simp))
    · exact zetaL_of_down hl1.2 (h.subset fun w hw => List.mem_cons_of_mem _ hw) b hb

theorem const_zetaL {l : List (Pt Λ)} (hl : l.Pairwise (· < ·)) (hm : Mono {x | x ∈ l}) :
    Const (zetaL l) ↔ Up {x | x ∈ l} ∨ Down {x | x ∈ l} := by
  constructor
  · rintro ⟨b, hb⟩
    cases b
    · exact .inl (up_of_zetaL hl hm hb)
    · exact .inr (down_of_zetaL hl hb)
  · rintro (h | h)
    · exact ⟨_, zetaL_of_up hl h⟩
    · exact ⟨_, zetaL_of_down hl h⟩

end eta

/-! ### The lemmas of section 23 for the exponent `r` -/

/-- `Hom r X Q` means `[X]^r ⊆ Q`. -/
def Hom {α : Type u} (r : ℕ) (X : Set α) (Q : Finset α → Prop) : Prop :=
  ∀ s : Finset α, s.card = r → ↑s ⊆ X → Q s

/-- `K k` is the set `K(k₀, …, k_{s-1})` of Definition 23.1 (iii). -/
def K (k : List Bool) (s : Finset (Pt Λ)) : Prop := k <+: eta s

/-- `P k` is the set `P(k₀, …, k_{s-1})` of Definition 23.1 (vi). -/
def P (k : List Bool) (s : Finset (Pt Λ)) : Prop := Mono (s : Set (Pt Λ)) ∧ k <+: zeta s

section hom
variable {r : ℕ} {X : Set (Pt Λ)} {k : List Bool}

theorem Hom.subset {α : Type u} {X Y : Set α} {Q : Finset α → Prop} (h : Hom r X Q) (hY : Y ⊆ X) : Hom r Y Q :=
  fun s hs hsY => h s hs (hsY.trans hY)

theorem Hom.imp {α : Type u} {X : Set α} {Q Q' : Finset α → Prop} (h : Hom r X Q)
    (hQ : ∀ s : Finset α, s.card = r → ↑s ⊆ X → Q s → Q' s) : Hom r X Q' :=
  fun s hs hsX => hQ s hs hsX (h s hs hsX)

/-- `[X]^r ⊆ Q` for an increasing list of elements of `X`. -/
theorem Hom.of_list {α : Type u} [LinearOrder α] {X : Set α} {Q : Finset α → Prop} (h : Hom r X Q) {l : List α}
    (hl : l.Pairwise (· < ·)) (hr : l.length = r) (hlX : ∀ x ∈ l, x ∈ X) : Q l.toFinset :=
  h _ ((card_toFinset hl).trans hr) (coe_toFinset_subset hlX)

omit [Nonempty Λ] in
/-- `η(u)` is constant iff `u ∈ K = K₀ ∪ K₁`. -/
theorem const_eta (s : Finset (Pt Λ)) : Const (eta s) ↔ Mono (s : Set (Pt Λ)) := by
  rw [coe_eq_sort]; exact const_etaL (pairwise_sort_lt s)

/-- For `u ∈ K`: `ζ(δ(u))` is constant iff `u ∈ P = P₀ ∪ P₁`. -/
theorem const_zeta {s : Finset (Pt Λ)} (h : Mono (s : Set (Pt Λ))) :
    Const (zeta s) ↔ Up (s : Set (Pt Λ)) ∨ Down (s : Set (Pt Λ)) := by
  rw [coe_eq_sort] at h ⊢; exact const_zetaL (pairwise_sort_lt s) h

/-- The first `r` elements of a set with `r + 1` elements. -/
theorem Hom.dropLast {α : Type u} [LinearOrder α] {X : Set α} {Q : Finset α → Prop} (h : Hom r X Q) {w : Finset α}
    (hw : w.card = r + 1) (hX : ↑w ⊆ X) : Q w.sort.dropLast.toFinset :=
  h _ (by rw [card_toFinset ((pairwise_sort_lt w).sublist (List.dropLast_sublist _))]; simp [hw]) fun x hx =>
    hX (by have := List.mem_of_mem_dropLast (List.mem_toFinset.1 hx); simpa using this)

/-- The last `r` elements of a set with `r + 1` elements. -/
theorem Hom.tail {α : Type u} [LinearOrder α] {X : Set α} {Q : Finset α → Prop} (h : Hom r X Q) {w : Finset α}
    (hw : w.card = r + 1) (hX : ↑w ⊆ X) : Q w.sort.tail.toFinset :=
  h _ (by rw [card_toFinset ((pairwise_sort_lt w).sublist (List.tail_sublist _))]; simp [hw]) fun x hx =>
    hX (by have := List.mem_of_mem_tail (List.mem_toFinset.1 hx); simpa using this)

omit [WellFoundedLT Λ] [Nonempty Λ] in
theorem eta_dropLast (w : Finset (Pt Λ)) : eta w.sort.dropLast.toFinset = (eta w).dropLast := by
  rw [eta, sort_toFinset ((pairwise_sort_lt w).sublist (List.dropLast_sublist _)), etaL, consec_dropLast]; rfl

omit [WellFoundedLT Λ] [Nonempty Λ] in
theorem eta_tail (w : Finset (Pt Λ)) : eta w.sort.tail.toFinset = (eta w).tail := by
  rw [eta, sort_toFinset ((pairwise_sort_lt w).sublist (List.tail_sublist _)), etaL, consec_tail]; rfl

theorem zeta_dropLast (w : Finset (Pt Λ)) : zeta w.sort.dropLast.toFinset = (zeta w).dropLast := by
  rw [zeta, sort_toFinset ((pairwise_sort_lt w).sublist (List.dropLast_sublist _)), zetaL, consec_dropLast,
    consec_dropLast]; rfl

theorem zeta_tail (w : Finset (Pt Λ)) : zeta w.sort.tail.toFinset = (zeta w).tail := by
  rw [zeta, sort_toFinset ((pairwise_sort_lt w).sublist (List.tail_sublist _)), zetaL, consec_tail, consec_tail]; rfl

omit [WellFoundedLT Λ] [Nonempty Λ] in
/-- Lemma 23.2. -/
theorem lemma_23_2 (hX : ((r + 1 : ℕ) : Cardinal.{u}) ≤ #X) (h : Hom r X (K k)) : Const k := by
  obtain ⟨w, -, hwX, hw⟩ := exists_superset (t := ∅) (by simp) (Nat.zero_le (r + 1)) hX
  have h1 := h.dropLast hw hwX
  have h2 := h.tail hw hwX
  rw [K, eta_dropLast] at h1
  rw [K, eta_tail] at h2
  exact const_of_prefix h1 h2

theorem exists_lt_of_card {α : Type u} [LinearOrder α] {s : Finset α} (h : s.card = 2) : ∃ a ∈ s, ∃ b ∈ s, a < b := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < s.card)
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, ha, b, hb, h⟩
  · exact ⟨b, hb, a, ha, h⟩

theorem exists_lt_lt_of_card {α : Type u} [LinearOrder α] {s : Finset α} (h : s.card = 3) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a < b ∧ b < c := by
  obtain ⟨a, b, c, h1⟩ := List.length_eq_three.1 ((Finset.length_sort (· ≤ ·)).trans h)
  have h2 := pairwise_sort_lt s
  rw [h1] at h2
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h2
  exact ⟨a, by rw [← Finset.mem_sort (· ≤ ·), h1]; simp, b, by rw [← Finset.mem_sort (· ≤ ·), h1]; simp, c,
    by rw [← Finset.mem_sort (· ≤ ·), h1]; simp, h2.1.1, h2.2.1⟩

omit [Nonempty Λ] in
/-- Lemma 23.3 a). -/
theorem lemma_23_3a (hr : 3 ≤ r) (hX : (r : Cardinal.{u}) ≤ #X) (h : Hom r X fun s => Mono (s : Set (Pt Λ))) :
    Mono X := by
  -- every triple is monotone
  have h1 : ∀ w : Finset (Pt Λ), w.card = 3 → ↑w ⊆ X → Mono (w : Set (Pt Λ)) := fun w hw hwX => by
    obtain ⟨s, hs, hsX, hsc⟩ := exists_superset hwX (hw ▸ hr) hX
    exact (h s hsc hsX).subset (Finset.coe_subset.2 hs)
  -- hence all pairs behave alike
  have h2 : ∀ w : Finset (Pt Λ), w.card = 2 + 1 → ↑w ⊆ X → ∀ u ⊆ w, ∀ v ⊆ w, u.card = 2 → v.card = 2 →
      Inc (u : Set (Pt Λ)) → Inc (v : Set (Pt Λ)) := fun w hw hwX u hu v hv huc _ hQ => by
    rcases h1 w hw hwX with h | h
    · exact h.subset (Finset.coe_subset.2 hv)
    · obtain ⟨a, ha, b, hb, hab⟩ := exists_lt_of_card huc
      exact absurd (hQ a ha b hb hab) (h a (hu ha) b (hu hb) hab).asymm
  by_cases hI : Inc X
  · exact .inl hI
  · unfold Inc at hI
    push Not at hI
    obtain ⟨a, ha, b, hb, hab, hl⟩ := hI
    refine .inr fun c hc d hd hcd => (not_lx hcd.ne).1 fun hl' => hl ?_
    have h3 : Inc (({c, d} : Finset (Pt Λ)) : Set (Pt Λ)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd hxy (lt_irrefl _)
      · exact hl'
      · exact absurd hxy hcd.not_gt
      · exact absurd hxy (lt_irrefl _)
    exact same_of_succ h2 (v := {a, b}) (by simp [insert_subset_iff, hc, hd]) (by simp [insert_subset_iff, ha, hb])
      (Finset.card_pair hcd.ne) (Finset.card_pair hab.ne) h3 a (by simp) b (by simp) hab

omit [Nonempty Λ] in
/-- Lemma 23.3 b). -/
theorem lemma_23_3b (hr : 4 ≤ r) (hX : ((r + 1 : ℕ) : Cardinal.{u}) ≤ #X)
    (h : Hom r X fun s => Mono (s : Set (Pt Λ)) ∨ K [false, true, false] s) : Mono X := by
  refine lemma_23_3a (r := r + 1) (by omega) hX fun w hw hwX => ?_
  have h1 := h.dropLast hw hwX
  have h2 := h.tail hw hwX
  rw [K, ← const_eta, eta_dropLast] at h1
  rw [K, ← const_eta, eta_tail] at h2
  change Mono (w : Set (Pt Λ))
  rw [← const_eta]
  exact const_of_zigzag (by rw [length_eta]; omega) h1 h2

theorem up_triple (hm : Mono X) {x y z : Pt Λ} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hxy : x < y) (hyz : y < z)
    (h : dl x y < dl y z) : Up {w | w ∈ [x, y, z]} := by
  refine up_of_zetaL (by simp [hxy, hyz, hxy.trans hyz]) (hm.subset fun w hw => ?_) fun b hb => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, mem_ofPred_eq] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · simp only [zetaL, consec_cons, consec_singleton, List.mem_singleton] at hb
    rw [hb, decide_eq_false_iff_not]
    exact h.not_gt

/-- Lemma 23.4 for a monotone set. -/
theorem Mono.up_or_down (hm : Mono X) (hr : 4 ≤ r) (hX : (r : Cardinal.{u}) ≤ #X)
    (h : Hom r X fun s => Up (s : Set (Pt Λ)) ∨ Down (s : Set (Pt Λ))) : Up X ∨ Down X := by
  have h1 : ∀ w : Finset (Pt Λ), w.card = 4 → ↑w ⊆ X → Up (w : Set (Pt Λ)) ∨ Down (w : Set (Pt Λ)) := fun w hw hwX => by
    obtain ⟨s, hs, hsX, hsc⟩ := exists_superset hwX (hw ▸ hr) hX
    exact (h s hsc hsX).imp (·.subset (Finset.coe_subset.2 hs)) (·.subset (Finset.coe_subset.2 hs))
  have h2 : ∀ w : Finset (Pt Λ), w.card = 3 + 1 → ↑w ⊆ X → ∀ u ⊆ w, ∀ v ⊆ w, u.card = 3 → v.card = 3 →
      Up (u : Set (Pt Λ)) → Up (v : Set (Pt Λ)) := fun w hw hwX u hu v hv huc _ hQ => by
    rcases h1 w hw hwX with h | h
    · exact h.subset (Finset.coe_subset.2 hv)
    · obtain ⟨a, ha, b, hb, c, hc, hab, hbc⟩ := exists_lt_lt_of_card huc
      exact absurd (hQ a ha b hb c hc hab hbc) (h a (hu ha) b (hu hb) c (hu hc) hab hbc).not_gt
  by_cases hU : Up X
  · exact .inl hU
  · unfold Up at hU
    push Not at hU
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hl⟩ := hU
    refine .inr fun x hx y hy z hz hxy hyz => lt_of_le_of_ne (not_lt.1 fun hl' => hl.not_gt ?_)
      (hm.dl_ne hx hy hz hxy hyz).symm
    have hp1 : [x, y, z].Pairwise (· < ·) := by simp [hxy, hyz, hxy.trans hyz]
    have hp2 : [a, b, c].Pairwise (· < ·) := by simp [hab, hbc, hab.trans hbc]
    have h3 : Up (([x, y, z].toFinset : Finset (Pt Λ)) : Set (Pt Λ)) := by
      rw [List.coe_toFinset]
      exact up_triple hm hx hy hz hxy hyz hl'
    exact same_of_succ h2 (v := [a, b, c].toFinset) (by simp [insert_subset_iff, hx, hy, hz])
      (by simp [insert_subset_iff, ha, hb, hc]) (card_toFinset hp1) (card_toFinset hp2) h3 a (by simp) b (by simp)
      c (by simp) hab hbc

/-- Lemma 23.4. -/
theorem lemma_23_4 (hr : 4 ≤ r) (hX : (r : Cardinal.{u}) ≤ #X)
    (h : Hom r X fun s => Mono (s : Set (Pt Λ)) ∧ (Up (s : Set (Pt Λ)) ∨ Down (s : Set (Pt Λ)))) :
    Mono X ∧ (Up X ∨ Down X) := by
  have hm := lemma_23_3a (by omega) hX (h.imp fun s _ _ hs => hs.1)
  exact ⟨hm, hm.up_or_down hr hX (h.imp fun s _ _ hs => hs.2)⟩

omit [Nonempty Λ] in
/-- Lemma 23.5. -/
theorem lemma_23_5 (hX : X.Infinite) (h : (3 ≤ r ∧ Hom r X fun s => ¬ K [false, true] s) ∨
    (3 ≤ r ∧ Hom r X fun s => ¬ K [true, false] s) ∨ (4 ≤ r ∧ Hom r X fun s => ¬ K [false, true, false] s)) :
    ∃ Y ⊆ X, #Y = #X ∧ Mono Y := by
  rcases zigzag hX with h1 | ⟨Y, hYX, hn, x₀, h0, x₁, h1, x₂, h2, x₃, h3, h01, h12, h23, hl0, hl1, hl2⟩
  · exact h1
  · exfalso
    have hne : Y.Nonempty := ⟨x₀, h0⟩
    rcases h with ⟨hr, h⟩ | ⟨hr, h⟩ | ⟨hr, h⟩
    · obtain ⟨s, hs, hsY, hp⟩ := hn.exists_finset hne (l := [x₀, x₁, x₂]) (by simp [h01, h12, h01.trans h12])
        (by simp [h0, h1, h2]) hr
      refine h s hs (hsY.trans hYX) ?_
      simpa [K, eta, etaL, hl0.asymm, hl1] using etaL_prefix hp
    · obtain ⟨s, hs, hsY, hp⟩ := hn.exists_finset hne (l := [x₁, x₂, x₃]) (by simp [h12, h23, h12.trans h23])
        (by simp [h1, h2, h3]) hr
      refine h s hs (hsY.trans hYX) ?_
      simpa [K, eta, etaL, hl1, hl2.asymm] using etaL_prefix hp
    · obtain ⟨s, hs, hsY, hp⟩ := hn.exists_finset hne (l := [x₀, x₁, x₂, x₃])
        (by simp [h01, h12, h23, h01.trans h12, h12.trans h23, h01.trans (h12.trans h23)])
        (by simp [h0, h1, h2, h3]) hr
      refine h s hs (hsY.trans hYX) ?_
      simpa [K, eta, etaL, hl0.asymm, hl1, hl2.asymm] using etaL_prefix hp

/-- Lemma 23.7. -/
theorem lemma_23_7 (hX : ((r + 1 : ℕ) : Cardinal.{u}) ≤ #X) (h : Hom r X (P k)) : Const k := by
  obtain ⟨w, -, hwX, hw⟩ := exists_superset (t := ∅) (by simp) (Nat.zero_le (r + 1)) hX
  have h1 := (h.dropLast hw hwX).2
  have h2 := (h.tail hw hwX).2
  rw [zeta_dropLast] at h1
  rw [zeta_tail] at h2
  exact const_of_prefix h1 h2

omit [WellFoundedLT Λ] [Nonempty Λ] in
theorem K.eq {k' : List Bool} {s : Finset (Pt Λ)} (h : K k s) (h' : K k' s) (hl : k.length = k'.length) : k = k' :=
  (List.prefix_of_prefix_length_le h h' hl.le).eq_of_length hl

omit [Nonempty Λ] in
/-- `K(k) ∩ K = ∅` for a sequence `k` that is not constant. -/
theorem K.const {s : Finset (Pt Λ)} (h : K k s) (hm : Mono (s : Set (Pt Λ))) : Const k := by
  obtain ⟨b, hb⟩ := (const_eta s).2 hm
  exact ⟨b, fun c hc => hb c (h.subset hc)⟩

theorem P.eq {k' : List Bool} {s : Finset (Pt Λ)} (h : P k s) (h' : P k' s) (hl : k.length = k'.length) : k = k' :=
  (List.prefix_of_prefix_length_le h.2 h'.2 hl.le).eq_of_length hl

/-- `P(k) ∩ P = ∅` for a sequence `k` that is not constant. -/
theorem P.const {s : Finset (Pt Λ)} (h : P k s) (hs : Up (s : Set (Pt Λ)) ∨ Down (s : Set (Pt Λ))) : Const k := by
  obtain ⟨b, hb⟩ := (const_zeta h.1).2 hs
  exact ⟨b, fun c hc => hb c (h.2.subset hc)⟩

omit [Nonempty Λ] in
/-- For `r = 3` every set `u` is in `K(0, 1)`, in `K(1, 0)` or in `K`. -/
theorem K_or_mono_of_card {s : Finset (Pt Λ)} (hs : s.card = 3) :
    K [false, true] s ∨ K [true, false] s ∨ Mono (s : Set (Pt Λ)) := by
  rw [K, K, ← const_eta]
  obtain ⟨a, b, h⟩ := List.length_eq_two.1 (show (eta s).length = 2 by rw [length_eta, hs])
  rw [h]
  cases a <;> cases b <;> simp [Const]

/-- For `r = 3` every set `u ∈ K` is in `P₀` or in `P₁`. -/
theorem up_or_down_of_card {s : Finset (Pt Λ)} (hs : s.card = 3) (hm : Mono (s : Set (Pt Λ))) :
    Up (s : Set (Pt Λ)) ∨ Down (s : Set (Pt Λ)) :=
  (const_zeta hm).1 (const_of_length_le_one (by rw [length_zeta, hs]))

/-- Lemma 23.9. -/
theorem lemma_23_9 (hX : X.Infinite) (hm : Mono X) (h : (4 ≤ r ∧ Hom r X fun s => ¬ P [false, true] s) ∨
    (4 ≤ r ∧ Hom r X fun s => ¬ P [true, false] s) ∨ (5 ≤ r ∧ Hom r X fun s => ¬ P [false, true, false] s) ∨
    (5 ≤ r ∧ Hom r X fun s => ¬ P [true, false, true] s)) : ∃ Y ⊆ X, #Y = #X ∧ Up Y := by
  rcases hm.zigzag_dl hX with h1 | ⟨Y, hYX, hn, x₀, h0, x₁, h1, x₂, h2, x₃, h3, x₄, h4, x₅, h5, h01, h12, h23, h34,
    h45, hd0, hd1, hd2, hd3⟩
  · exact h1
  · exfalso
    have hne : Y.Nonempty := ⟨x₀, h0⟩
    rcases h with ⟨hr, h⟩ | ⟨hr, h⟩ | ⟨hr, h⟩ | ⟨hr, h⟩
    · obtain ⟨s, hs, hsY, hp⟩ := hn.exists_finset hne (l := [x₀, x₁, x₂, x₃])
        (List.isChain_iff_pairwise.1 (by simp [h01, h12, h23])) (by simp [h0, h1, h2, h3]) hr
      refine h s hs (hsY.trans hYX) ⟨hm.subset (hsY.trans hYX), ?_⟩
      simpa [zeta, zetaL, hd0.not_gt, hd1] using zetaL_prefix hp
    · obtain ⟨s, hs, hsY, hp⟩ := hn.exists_finset hne (l := [x₁, x₂, x₃, x₄])
        (List.isChain_iff_pairwise.1 (by simp [h12, h23, h34])) (by simp [h1, h2, h3, h4]) hr
      refine h s hs (hsY.trans hYX) ⟨hm.subset (hsY.trans hYX), ?_⟩
      simpa [zeta, zetaL, hd1, hd2.not_gt] using zetaL_prefix hp
    · obtain ⟨s, hs, hsY, hp⟩ := hn.exists_finset hne (l := [x₀, x₁, x₂, x₃, x₄])
        (List.isChain_iff_pairwise.1 (by simp [h01, h12, h23, h34])) (by simp [h0, h1, h2, h3, h4]) hr
      refine h s hs (hsY.trans hYX) ⟨hm.subset (hsY.trans hYX), ?_⟩
      simpa [zeta, zetaL, hd0.not_gt, hd1, hd2.not_gt] using zetaL_prefix hp
    · obtain ⟨s, hs, hsY, hp⟩ := hn.exists_finset hne (l := [x₁, x₂, x₃, x₄, x₅])
        (List.isChain_iff_pairwise.1 (by simp [h12, h23, h34, h45])) (by simp [h1, h2, h3, h4, h5]) hr
      refine h s hs (hsY.trans hYX) ⟨hm.subset (hsY.trans hYX), ?_⟩
      simpa [zeta, zetaL, hd1, hd2.not_gt, hd3] using zetaL_prefix hp

/-- Lemma 23.10. -/
theorem lemma_23_10 (hr : 5 ≤ r) (hX : ((r + 1 : ℕ) : Cardinal.{u}) ≤ #X) (hm : Mono X)
    (h : Hom r X fun s => Up (s : Set (Pt Λ)) ∨ Down (s : Set (Pt Λ)) ∨ P [false, true, false] s) : Up X ∨ Down X := by
  have h' : Hom r X fun s => Const (zeta s) ∨ [false, true, false] <+: zeta s := h.imp fun s _ hsX hs => by
    rcases hs with hs | hs | hs
    · exact .inl ((const_zeta (hm.subset hsX)).2 (.inl hs))
    · exact .inl ((const_zeta (hm.subset hsX)).2 (.inr hs))
    · exact .inr hs.2
  refine hm.up_or_down (r := r + 1) (by omega) hX fun w hw hwX => ?_
  have h1 := h'.dropLast hw hwX
  have h2 := h'.tail hw hwX
  rw [zeta_dropLast] at h1
  rw [zeta_tail] at h2
  change Up (w : Set (Pt Λ)) ∨ Down (w : Set (Pt Λ))
  rw [← const_zeta (hm.subset hwX)]
  exact const_of_zigzag (by rw [length_zeta]; omega) h1 h2

/-- Lemma 23.11, `s = 0`: if `δ` increases on every `r`-subset of `X`, then it increases on `X`. See also `Up.dl_eq`. -/
theorem Hom.up (hr : 3 ≤ r) (hX : (r : Cardinal.{u}) ≤ #X) (h : Hom r X fun s => Up (s : Set (Pt Λ))) : Up X := by
  intro x hx y hy z hz hxy hyz
  have hp : [x, y, z].Pairwise (· < ·) := List.isChain_iff_pairwise.1 (by simp [hxy, hyz])
  obtain ⟨s, hs, hsX, hsc⟩ := exists_superset (t := [x, y, z].toFinset) (by simp [insert_subset_iff, hx, hy, hz])
    ((card_toFinset hp).trans_le hr) hX
  exact h s hsc hsX x (hs (by simp)) y (hs (by simp)) z (hs (by simp)) hxy hyz

/-- Lemma 23.11, `s = 1`: if `δ` decreases on every `r`-subset of `X`, then it decreases on `X`. See also `Down.dl_eq`. -/
theorem Hom.down (hr : 3 ≤ r) (hX : (r : Cardinal.{u}) ≤ #X) (h : Hom r X fun s => Down (s : Set (Pt Λ))) : Down X := by
  intro x hx y hy z hz hxy hyz
  have hp : [x, y, z].Pairwise (· < ·) := List.isChain_iff_pairwise.1 (by simp [hxy, hyz])
  obtain ⟨s, hs, hsX, hsc⟩ := exists_superset (t := [x, y, z].toFinset) (by simp [insert_subset_iff, hx, hy, hz])
    ((card_toFinset hp).trans_le hr) hX
  exact h s hsc hsX x (hs (by simp)) y (hs (by simp)) z (hs (by simp)) hxy hyz

end hom

/-! ### Lemma 23.12 -/

section star
variable {r : ℕ} {X : Set (Pt Λ)} {Q : Finset Λ → Prop}

theorem consec_eq_map_dropLast {α β : Type*} {f : α → α → β} {d : α → β} :
    ∀ {l : List α}, l.Pairwise (fun x y => f x y = d x) → consec f l = l.dropLast.map d
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: l, h => by
    have h1 := List.pairwise_cons.1 h
    rw [consec_cons, List.dropLast_cons_cons, List.map_cons, consec_eq_map_dropLast h1.2, h1.1 y (by simp)]

theorem consec_eq_map_tail {α β : Type*} {f : α → α → β} {d : α → β} :
    ∀ {l : List α}, l.Pairwise (fun x y => f x y = d y) → consec f l = l.tail.map d
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: l, h => by
    have h1 := List.pairwise_cons.1 h
    rw [consec_cons, List.tail_cons, List.map_cons, consec_eq_map_tail h1.2, List.tail_cons, h1.1 y (by simp)]

omit [LinearOrder Λ] [WellFoundedLT Λ] [Nonempty Λ] in
theorem exists_set_of_injOn {X₀ : Set (Pt Λ)} {d : Pt Λ → Λ} [DecidableEq Λ] (hd : InjOn d X₀) (hc : #X₀ + 1 = #X)
    (h : ∀ t : Finset (Pt Λ), t.card = r → ↑t ⊆ X₀ → Q (t.image d)) : ∃ D : Set Λ, #D + 1 = #X ∧ Hom r D Q := by
  refine ⟨d '' X₀, by rw [mk_image_eq_of_injOn _ _ hd, hc], fun t ht htD => ?_⟩
  obtain ⟨t₀, h0, rfl⟩ := Finset.subset_set_image_iff.1 htD
  exact h t₀ (by rw [← ht, Finset.card_image_of_injOn (hd.mono h0)]) h0

theorem NoLast.infinite {α : Type u} [LinearOrder α] {X : Set α} (hX : NoLast X) (hne : X.Nonempty) : X.Infinite :=
  fun hf => by
    obtain ⟨y, hy, hy1⟩ := hX.exists_gt hne hf.toFinset.toList (by simp)
    exact lt_irrefl _ (hy1 y (by simpa using hy))

/-- Lemma 23.12, `s = 0`. -/
theorem Up.exists_set (hX : Up X) (hne : X.Nonempty) (h : Hom (r + 1) X fun s => Q (delta s)) :
    ∃ D : Set Λ, #D + 1 = #X ∧ Hom r D Q := by
  -- `X₀` is `X` without its last element, and `dl x y` depends only on `x`
  let X₀ : Set (Pt Λ) := {x | x ∈ X ∧ ∃ y ∈ X, x < y}
  choose! g hg using fun x (hx : x ∈ X₀) => hx.2
  have hd : ∀ x ∈ X, ∀ y ∈ X, x < y → dl x y = dl x (g x) := fun x hx y hy hxy => by
    obtain ⟨h1, h2⟩ := hg x ⟨hx, y, hy, hxy⟩
    rcases lt_trichotomy y (g x) with h3 | h3 | h3
    · exact (hX.dl_eq hx hy h1 hxy h3).symm
    · rw [← h3]
    · exact hX.dl_eq hx h1 hy h2 h3
  have hmon : StrictMonoOn (fun x => dl x (g x)) X₀ := fun x hx y hy hxy => by
    change dl x (g x) < dl y (g y)
    rw [← hd x hx.1 y hy.1 hxy]
    exact hX x hx.1 y hy.1 _ (hg y hy).1 hxy (hg y hy).2
  refine exists_set_of_injOn hmon.injOn ?_ fun t ht htX => ?_
  · by_cases hl : ∃ m ∈ X, ∀ y ∈ X, y ≤ m
    · obtain ⟨m, hm, hm1⟩ := hl
      have h1 : m ∉ X₀ := fun ⟨_, y, hy, hmy⟩ => (hm1 y hy).not_gt hmy
      have h2 : insert m X₀ = X := by
        ext x
        constructor
        · rintro (rfl | hx)
          · exact hm
          · exact hx.1
        · intro hx
          rcases (hm1 x hx).eq_or_lt with h | h
          · exact .inl h
          · exact .inr ⟨hx, m, hm, h⟩
      rw [← mk_insert h1, h2]
    · push Not at hl
      have h1 : X₀ = X := Subset.antisymm (fun x hx => hx.1) fun x hx => ⟨hx, hl x hx⟩
      have h2 : ℵ₀ ≤ #X := by rw [← infinite_iff, infinite_coe_iff]; exact NoLast.infinite hl hne
      rw [h1, add_one_eq h2]
  · obtain ⟨m, hm, hm1⟩ : ∃ m ∈ X, ∀ x ∈ t, x < m := by
      rcases t.eq_empty_or_nonempty with rfl | hne'
      · obtain ⟨m, hm⟩ := hne
        exact ⟨m, hm, by simp⟩
      · obtain ⟨_, m, hm, ham⟩ := htX (t.max'_mem hne')
        exact ⟨m, hm, fun x hx => (t.le_max' x hx).trans_lt ham⟩
    have hl : (t.sort ++ [m]).Pairwise (· < ·) :=
      List.pairwise_append.2 ⟨pairwise_sort_lt t, by simp, by simpa using hm1⟩
    have h1 : ∀ x ∈ t.sort ++ [m], x ∈ X := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact (htX (by simpa using hx)).1
      · rw [List.mem_singleton.1 hx]; exact hm
    have h2 := h.of_list hl (by simp [ht]) h1
    have h3 : delta (t.sort ++ [m]).toFinset = t.image fun x => dl x (g x) := by
      rw [delta, sort_toFinset hl, consec_eq_map_dropLast (d := fun x => dl x (g x))
        (hl.imp_of_mem fun hx hy hxy => hd _ (h1 _ hx) _ (h1 _ hy) hxy), List.dropLast_concat]
      ext i; simp
    rwa [h3] at h2

/-- Lemma 23.12, `s = 1`. -/
theorem Down.exists_set (hX : Down X) (hne : X.Nonempty) (h : Hom (r + 1) X fun s => Q (delta s)) :
    ∃ D : Set Λ, #D + 1 = #X ∧ Hom r D Q := by
  -- `m` is the first element of `X`, and `dl x y` depends only on `y`
  obtain ⟨m, hm, hmin⟩ : ∃ m ∈ X, ∀ x ∈ X, m ≤ x :=
    ⟨_, wellFounded_lt.min_mem X hne, fun x hx => not_lt.1 (wellFounded_lt.not_lt_min X hx)⟩
  have hd : ∀ x ∈ X, ∀ y ∈ X, x < y → dl x y = dl m y := fun x hx y hy hxy => by
    rcases (hmin x hx).eq_or_lt with h1 | h1
    · rw [← h1]
    · exact (hX.dl_eq hm hx hy h1 hxy).symm
  have hlt : ∀ x ∈ X \ {m}, m < x := fun x hx => lt_of_le_of_ne (hmin x hx.1) fun h => hx.2 h.symm
  have hmon : StrictAntiOn (dl m) (X \ {m}) := fun x hx y hy hxy => by
    rw [← hd x hx.1 y hy.1 hxy]
    exact hX m hm x hx.1 y hy.1 (hlt x hx) hxy
  refine exists_set_of_injOn hmon.injOn ?_ fun t ht htX => ?_
  · rw [← mk_insert (by simp : m ∉ X \ {m}), insert_sdiff_singleton, insert_eq_of_mem hm]
  · have hl : (m :: t.sort).Pairwise (· < ·) :=
      List.pairwise_cons.2 ⟨fun x hx => hlt x (htX (by simpa using hx)), pairwise_sort_lt t⟩
    have h1 : ∀ x ∈ m :: t.sort, x ∈ X := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hm
      · exact (htX (by simpa using hx)).1
    have h2 := h.of_list hl (by simp [ht]) h1
    have h3 : delta (m :: t.sort).toFinset = t.image (dl m) := by
      rw [delta, sort_toFinset hl, consec_eq_map_tail (d := dl m)
        (hl.imp_of_mem fun hx hy hxy => hd _ (h1 _ hx) _ (h1 _ hy) hxy), List.tail_cons]
      ext i; simp
    rwa [h3] at h2

/-- Lemma 23.12: if `δ(u) ∈ Q` for all `(r+1)`-subsets `u` of `X`, and `δ` increases or decreases on `X`, then there is a set
`D ⊆ Λ` with `|D| + 1 = |X|` and `[D]^r ⊆ Q`. -/
theorem lemma_23_12 (hX : Up X ∨ Down X) (hne : X.Nonempty) (h : Hom (r + 1) X fun s => Q (delta s)) :
    ∃ D : Set Λ, #D + 1 = #X ∧ Hom r D Q :=
  hX.elim (·.exists_set hne h) (·.exists_set hne h)

end star

/-! ### Colourings and the relation `Arrow` -/

/-- A counterexample to `μ → (ν_i)^r` can be given on any set of size `μ`. -/
theorem exists_coloring {μ : Cardinal.{u}} {r : ℕ} {Γ : Type u} {ν : Γ → Cardinal.{u}} (h : ¬ Arrow μ r ν) {A : Type u}
    (hA : #A = μ) : ∃ f : Finset A → Γ, ∀ i, ∀ H : Set A, Hom r H (fun s => f s = i) → #H < ν i := by
  by_contra! hc
  refine h (arrow_of_le hA fun f => ?_)
  obtain ⟨i, H, h1, h2⟩ := hc f
  exact ⟨i, H, h2, h1⟩

theorem not_arrow_of_coloring {μ : Cardinal.{u}} {r : ℕ} {Γ : Type u} {ν : Γ → Cardinal.{u}} {A : Type u} (hA : #A = μ)
    (g : Finset A → Γ) (h : ∀ i, ∀ X : Set A, #X = ν i → ¬ Hom r X fun s => g s = i) : ¬ Arrow μ r ν := fun hc => by
  obtain ⟨i, X, h1, h2⟩ := hc A hA g
  exact h i X h1 h2

/-- The implication (10) ⇒ (9) on p. 133: if all homogeneous sets of `f` in the colour `i` are smaller than `κ`, then there is no set `X`
with `|X| = κ + 1` such that `δ` increases or decreases on `X` and `f (δ(u)) = i` for all `u ∈ [X]^{r+1}`. -/
theorem not_hom_star {Γ : Type u} {f : Finset Λ → Γ} {κ : Cardinal.{u}} {i : Γ} {r : ℕ}
    (hf : ∀ H : Set Λ, Hom r H (fun s => f s = i) → #H < κ) {X : Set (Pt Λ)} (hX : #X = κ + 1) (hud : Up X ∨ Down X) :
    ¬ Hom (r + 1) X fun s => f (delta s) = i := fun h => by
  have hne : X.Nonempty := by
    rw [← nonempty_coe_sort, ← mk_ne_zero_iff, hX]
    simp
  obtain ⟨D, hD, hD'⟩ := lemma_23_12 (Q := fun t => f t = i) hud hne h
  rw [hX, add_one_inj] at hD
  exact absurd hD (hf D hD').ne

end Erdos1167.Delta
