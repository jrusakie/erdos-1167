import Erdos1167.Basic

/-!
# Typical points from generic systems and strong compactness (compare sections 4 and 5 of Part I of the supplement)

"Small" means "of size `< #L`". The main steps are

* `exists_ultrafilter`: nonempty sets `S Z d`, decreasing in the small set `Z` and in `d`, lie in a
  `#L`-complete ultrafilter;
* `exists_conv`: for a limit point `y` of a generic system there is an ultrafilter converging to `y`;
* `captures_eventually`: captured functions are continuous along these ultrafilters;
* `transfer`: the limits do not change when we pass to a smaller generic system;
* `typicalPoints_of_cohenClass`: three applications of `CohenClass.step`. The function `F₁` of the
  second layer sends a pair `z < y` to `(Φ (ε y z) a, Φ (ε z y) a, ε y z a)`, and `c y a` is its limit
  at `y`; so `al y a`, `ar y a`, `e y a` are the three components of `c y a`.
-/

open Cardinal Set Filter

universe u

namespace Erdos1167

namespace Typical

variable {K L : Type u}

/-! ### Small sets -/

theorem small_finset (hω : ℵ₀ < #L) (t : Finset K) : #(t : Set K) < #L :=
  (lt_aleph0_of_finite _).trans hω

/-- A small set has few finite subsets. -/
theorem small_finsets (hω : ℵ₀ < #L) {Z : Set K} (hZ : #Z < #L) :
    #{t : Finset K // (t : Set K) ⊆ Z} < #L := by
  have h1 : #{t : Finset K // (t : Set K) ⊆ Z} ≤ #(Finset Z) := by
    classical
    refine mk_le_of_injective (f := fun t => t.1.subtype (· ∈ Z)) ?_
    rintro ⟨s, hs⟩ ⟨t, ht⟩ hst
    ext x
    have := Finset.ext_iff.1 hst
    simp only [Finset.mem_subtype, Subtype.forall] at this
    exact ⟨fun hx => (this x (hs hx)).1 hx, fun hx => (this x (ht hx)).2 hx⟩
  refine h1.trans_lt ?_
  rcases finite_or_infinite Z with h | h
  · exact (lt_aleph0_of_finite _).trans hω
  · rwa [mk_finset_of_infinite]

variable [LinearOrder L]

/-- A function from a small type to `L` is strictly bounded. -/
theorem exists_bound (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L)
    {ι : Type u} (hι : #ι < #L) (S : ι → L) : ∃ d, ∀ i, S i < d := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ i, #(Iic (S i)) < #L := fun i => by
    have h : Iic (S i) = insert (S i) (Iio (S i)) := Iio_insert.symm
    rw [h]
    exact mk_insert_le.trans_lt
      (add_lt_of_lt hL.aleph0_le (hLi _) (one_lt_aleph0.trans_le hL.aleph0_le))
  have h2 : #(⋃ i, Iic (S i) : Set L) < #L := (card_iUnion_lt_iff_forall_of_isRegular hL hι).2 h1
  have h3 : (⋃ i, Iic (S i)) = Set.univ := eq_univ_of_forall fun d => mem_iUnion.2 (hcon d)
  rw [h3, mk_univ] at h2
  exact lt_irrefl _ h2

/-- A strict upper bound of a point. -/
theorem exists_gt_point (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L) (a : L) :
    ∃ d, a < d := by
  obtain ⟨d, hd⟩ := exists_bound hL hLi (ι := PUnit.{u + 1})
    ((lt_aleph0_of_finite _).trans_le hL.aleph0_le) (fun _ => a)
  exact ⟨d, hd PUnit.unit⟩

/-- A bound for the images of `Iio d` under countably many functions. -/
theorem exists_bound_image (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L)
    (i : ℕ → L → L) (d : L) : ∃ d', d < d' ∧ ∀ n, ∀ x < d, i n x < d' := by
  have h1 : #(ULift.{u} ℕ × Iio d) < #L := by
    rw [mk_prod, lift_id, lift_id]
    exact mul_lt_of_lt hL.aleph0_le (by simpa using hω) (hLi d)
  obtain ⟨d₁, hd₁⟩ := exists_bound hL hLi h1 (fun p => i p.1.down p.2)
  obtain ⟨d₂, hd₂⟩ := exists_gt_point hL hLi d
  refine ⟨max d₁ d₂, hd₂.trans_le (le_max_right _ _), fun n x hx => ?_⟩
  exact (hd₁ (⟨n⟩, ⟨x, hx⟩)).trans_le (le_max_left _ _)

/-- A bound for the preimages of `Iio d` under countably many injective functions. -/
theorem exists_bound_preimage (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L)
    {i : ℕ → L → L} (hi : ∀ n, Function.Injective (i n)) (d : L) :
    ∃ d', d < d' ∧ ∀ n x, i n x < d → x < d' := by
  have : Nonempty L := ⟨d⟩
  obtain ⟨d', hd, h⟩ := exists_bound_image hL hω hLi (fun n => Function.invFun (i n)) d
  refine ⟨d', hd, fun n x hx => ?_⟩
  have := h n _ hx
  rwa [Function.leftInverse_invFun (hi n) x] at this

/-! ### Ultrafilters -/

/-- A function with few values is constant on a set of a complete ultrafilter. -/
theorem exists_lim {U : Ultrafilter K} {c : Cardinal.{u}} (hU : CardinalInterFilter (U : Filter K) c)
    {A : Type u} (hA : #A < c) (φ : K → A) : ∃ b, ∀ᶠ w in (U : Filter K), φ w = b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hw⟩ := ((eventually_cardinal_forall hA).2 hcon).exists
  exact hw _ rfl

/-- A family of nonempty sets `S Z d`, decreasing in `Z` and `d`, lies in a complete ultrafilter. -/
theorem exists_ultrafilter (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L)
    (hsc : StronglyCompactOn K L) (X : Set K) (y : K) (S : Set K → L → Set K)
    (hmono : ∀ Z Z' d d', Z ⊆ Z' → d ≤ d' → S Z' d' ⊆ S Z d)
    (hne : ∀ Z ⊆ X, y ∉ Z → #Z < #L → ∀ d, (S Z d).Nonempty) :
    ∃ U : Ultrafilter K, CardinalInterFilter (U : Filter K) #L ∧
      ∀ Z ⊆ X, y ∉ Z → #Z < #L → ∀ d, S Z d ∈ U := by
  obtain ⟨d₀⟩ : Nonempty L := mk_ne_zero_iff.1 hL.ne_zero
  let l : Set (Set K) := {s | ∃ Z ⊆ X, y ∉ Z ∧ #Z < #L ∧ ∃ d, S Z d ⊆ s}
  have hl : ∀ T : Set (Set K), #T < #L → T ⊆ l → ⋂₀ T ∈ l := by
    intro T hT hTl
    have h1 : ∀ s : T, ∃ Z ⊆ X, y ∉ Z ∧ #Z < #L ∧ ∃ d, S Z d ⊆ s.1 := fun s => hTl s.2
    choose Z hZX hyZ hZ d hd using h1
    obtain ⟨d', hd'⟩ := exists_bound hL hLi hT d
    refine ⟨⋃ s, Z s, iUnion_subset hZX, by simpa using hyZ,
      (card_iUnion_lt_iff_forall_of_isRegular hL hT).2 hZ, d', ?_⟩
    intro w hw s hs
    exact hd ⟨s, hs⟩ (hmono _ _ _ _ (subset_iUnion Z ⟨s, hs⟩) (hd' ⟨s, hs⟩).le hw)
  have hc : 2 < #L := hL.nat_lt 2
  let F : Filter K := Filter.ofCardinalInter l hc hl
    fun s t ⟨Z, hZX, hyZ, hZ, d, hd⟩ hst => ⟨Z, hZX, hyZ, hZ, d, hd.trans hst⟩
  have hF : F.NeBot := by
    refine ⟨fun h => ?_⟩
    have h1 : (∅ : Set K) ∈ F := h ▸ mem_bot
    obtain ⟨Z, hZX, hyZ, hZ, d, hd⟩ := h1
    obtain ⟨w, hw⟩ := hne Z hZX hyZ hZ d
    exact hd hw
  obtain ⟨U, hUF, hU⟩ := hsc F hF (cardinalInter_ofCardinalInter l hc hl _)
  exact ⟨U, hU, fun Z hZX hyZ hZ d => hUF ⟨Z, hZX, hyZ, hZ, d, Subset.rfl⟩⟩

variable [LinearOrder K]

/-! ### Convergence -/

theorem samePos_mono {Z Z' : Set K} (h : Z ⊆ Z') {w y : K} (hw : SamePos Z' w y) : SamePos Z w y :=
  ⟨fun hz => hw.1 (h hz), fun z hz => hw.2 z (h hz)⟩

theorem close_mono {G : Finset K → L → Prop} {d d' : L} {T T' : Set K} (hd : d ≤ d') (hT : T ⊆ T')
    {w y : K} (h : Close G d' T' w y) : Close G d T w y :=
  fun v hv hc x hx => h v (hv.trans hT) hc x (hx.trans_le hd)

/-- The points of `X` below `y` that look like `y` from the parameters `Z` and `d`. -/
def Near (X : Set K) (G : Finset K → L → Prop) (y : K) (Z : Set K) (d : L) : Set K :=
  {w ∈ X | w < y ∧ SamePos Z w y ∧ Close G d Z w y}

theorem near_mono {X : Set K} {G : Finset K → L → Prop} {y : K} {Z Z' : Set K} {d d' : L}
    (hZ : Z ⊆ Z') (hd : d ≤ d') : Near X G y Z' d' ⊆ Near X G y Z d :=
  fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, samePos_mono hZ h3, close_mono hd hZ h4⟩

/-- `U` is a complete ultrafilter that converges to `y` from below, in the sense of `(X, G)`. -/
structure Conv (X : Set K) (G : Finset K → L → Prop) (y : K) (U : Ultrafilter K) : Prop where
  complete : CardinalInterFilter (U : Filter K) #L
  mem : ∀ Z ⊆ X, y ∉ Z → #Z < #L → ∀ d, Near X G y Z d ∈ U

theorem exists_conv (hL : (#L).IsRegular) (hLi : ∀ a : L, #(Iio a) < #L)
    (hsc : StronglyCompactOn K L) {X : Set K} {G : Finset K → L → Prop} (hG : IsGen X G) {y : K}
    (hy : y ∈ limPts #L X) : ∃ U, Conv X G y U := by
  obtain ⟨U, hU, h⟩ := exists_ultrafilter hL hLi hsc X y (Near X G y)
    (fun _ _ _ _ => near_mono) (fun Z hZX hyZ hZ d => by
      obtain ⟨w, hwX, hwy, hpos, hw⟩ := hG y hy Z hZX hyZ hZ d (fun v x => G (insert y v) x)
      exact ⟨w, hwX, hwy, hpos, fun v hv => hw v (hv.trans (subset_insert _ _))⟩)
  exact ⟨U, hU, h⟩

/-! ### Captured functions -/

/-- Captured functions are continuous along converging ultrafilters. -/
theorem captures_eventually (hω : ℵ₀ < #L) {X : Set K} {G : Finset K → L → Prop} {A : L → Type u}
    {F : Finset K → ∀ a, A a} (hF : Captures X G F) {y : K} (hy : y ∈ X) {U : Ultrafilter K}
    (hU : Conv X G y U) {t : Finset K} (ht : (t : Set K) ⊆ X) (hyt : y ∉ t) (hc : t.card ≤ 2)
    (a : L) : ∀ᶠ w in (U : Filter K), F (insert w t) a = F (insert y t) a := by
  obtain ⟨d, hd⟩ := hF y hy t ht hyt hc a
  filter_upwards [hU.mem t ht (by simpa using hyt) (small_finset hω t) d] with w hw
  exact hd w hw.1 hw.2.2.1 hw.2.2.2

omit [LinearOrder L] in
/-- The relation between `G` and `G'` for sets of the form `insert w v`. -/
theorem extends_insert {X' : Set K} {G' G : Finset K → L → Prop} {i : ℕ → L → L}
    (hiG : ∀ v : Finset K, (v : Set K) ⊆ X' → v.card ≤ 3 → ∀ x, (G v x ↔ G' v (i v.card x)))
    {w : K} (hw : w ∈ X') {v : Finset K} (hv : (v : Set K) ⊆ X') (hwv : w ∉ v) (hc : v.card ≤ 2)
    (x : L) : G (insert w v) x ↔ G' (insert w v) (i (v.card + 1) x) := by
  have h1 : (insert w v).card = v.card + 1 := Finset.card_insert_of_notMem hwv
  have h := hiG (insert w v) (by rw [Finset.coe_insert]; exact insert_subset hw hv) (by omega) x
  rwa [h1] at h

/-- A captured function is captured by every extension of the system. -/
theorem captures_of_extends (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L)
    {X X' : Set K} {G G' : Finset K → L → Prop} {A : L → Type u} {F : Finset K → ∀ a, A a}
    (hF : Captures X G F) (hE : Extends X' G' G) (hX : X' ⊆ X) : Captures X' G' F := by
  obtain ⟨i, hi, hiG⟩ := hE
  intro y hy t ht hyt hc a
  obtain ⟨d, hd⟩ := hF y (hX hy) t (ht.trans hX) hyt hc a
  obtain ⟨d', -, hd'⟩ := exists_bound_image hL hω hLi i d
  refine ⟨d', fun w hw hpos hclose => hd w (hX hw) hpos fun v hv hvc x hx => ?_⟩
  rw [extends_insert hiG hw (hv.trans ht) (fun h => hpos.1 (hv h)) hvc,
    extends_insert hiG hy (hv.trans ht) (fun h => hyt (hv h)) hvc]
  exact hclose v hv hvc _ (hd' _ x hx)

/-- Two captured functions can be captured together. -/
theorem captures_prod {X : Set K} {G : Finset K → L → Prop} {A A' : L → Type u}
    {F : Finset K → ∀ a, A a} {F' : Finset K → ∀ a, A' a} (hF : Captures X G F)
    (hF' : Captures X G F') : Captures X G (A := fun a => A a × A' a) (fun t a => (F t a, F' t a)) := by
  intro y hy t ht hyt hc a
  obtain ⟨d, hd⟩ := hF y hy t ht hyt hc a
  obtain ⟨d', hd'⟩ := hF' y hy t ht hyt hc a
  refine ⟨max d d', fun w hw hpos hclose => Prod.ext ?_ ?_⟩
  · exact hd w hw hpos (close_mono (le_max_left _ _) Subset.rfl hclose)
  · exact hd' w hw hpos (close_mono (le_max_right _ _) Subset.rfl hclose)

/-- `CohenClass.step` for functions with values in arbitrary small sets. -/
theorem exists_step (C : CohenClass K L) {n : ℕ} {s : Set K × (Finset K → L → Prop)}
    (hs : s ∈ C.sys (n + 1)) {A : L → Type u} (hA : ∀ a, #(A a) < #L) (F : Finset K → ∀ a, A a) :
    ∃ s' ∈ C.sys n, s'.1 ⊆ limPts #L s.1 ∧ Extends s'.1 s'.2 s.2 ∧ Captures s'.1 s'.2 F := by
  let f : ∀ a, A a ↪ L := fun a => ((le_def _ _).1 (hA a).le).some
  obtain ⟨s', hs', hX, hE, hC⟩ := C.step n s hs (fun t a => f a (F t a))
  refine ⟨s', hs', hX, hE, fun y hy t ht hyt hc a => ?_⟩
  obtain ⟨d, hd⟩ := hC y hy t ht hyt hc a
  exact ⟨d, fun w hw hpos hclose => (f a).injective (hd w hw hpos hclose)⟩

/-! ### Transfer of limits to a smaller system -/

/-- The main step of the transfer: some point of `X'` near `y` has all the typical values of `F`. -/
theorem transfer_key (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L)
    {X X' : Set K} {G G' : Finset K → L → Prop} {A : L → Type u} {F : Finset K → ∀ a, A a}
    (hG' : IsGen X' G') (hX : X' ⊆ X) (hE : Extends X' G' G) (hF : Captures X G F) {y : K}
    (hy : y ∈ limPts #L X') {U : Ultrafilter K} (hU : Conv X G y U) {l : Finset K → ∀ a, A a}
    (hl : ∀ t a, ∀ᶠ w in (U : Filter K), F (insert w (insert y t)) a = l t a)
    {Z : Set K} (hZX : Z ⊆ X') (hyZ : y ∉ Z) (hZ : #Z < #L) (d : L) :
    ∃ w ∈ Near X' G' y Z d, ∀ t : Finset K, (t : Set K) ⊆ Z → t.card ≤ 1 → ∀ a < d,
      F (insert w (insert y t)) a = l t a := by
  obtain ⟨i, hi, hiG⟩ := hE
  have hyX' : y ∈ X' := hy.1
  have := hU.complete
  obtain ⟨d₁, -, hd₁⟩ := exists_bound_preimage hL hω hLi hi d
  -- the typical point `w₀` of `X`
  have hsmall : #({t : Finset K // (t : Set K) ⊆ Z} × Iio d) < #L := by
    rw [mk_prod, lift_id, lift_id]
    exact mul_lt_of_lt hL.aleph0_le (small_finsets hω hZ) (hLi d)
  have h1 : ∀ᶠ w in (U : Filter K), ∀ p : {t : Finset K // (t : Set K) ⊆ Z} × Iio d,
      F (insert w (insert y p.1.1)) p.2 = l p.1 p.2 :=
    (eventually_cardinal_forall hsmall).2 fun p => hl _ _
  have h2 : ∀ᶠ w in (U : Filter K), w ∈ Near X G y Z d₁ := hU.mem Z (hZX.trans hX) hyZ hZ d₁
  obtain ⟨w₀, ⟨hw₀X, hw₀y, hw₀pos, hw₀c⟩, hw₀l⟩ := (h2.and h1).exists
  -- the bounds given by `Captures` at the base point `w₀`
  have h3 : ∀ p : {t : Finset K // (t : Set K) ⊆ Z} × Iio d, ∃ e : L, p.1.1.card ≤ 1 → ∀ w ∈ X,
      SamePos ((insert y p.1.1 : Finset K) : Set K) w w₀ →
      Close G e ((insert y p.1.1 : Finset K) : Set K) w w₀ →
      F (insert w (insert y p.1.1)) p.2 = l p.1 p.2 := by
    intro p
    by_cases hc : p.1.1.card ≤ 1
    · obtain ⟨e, he⟩ := hF w₀ hw₀X (insert y p.1.1)
        (by rw [Finset.coe_insert]; exact insert_subset (hX hyX') (p.1.2.trans (hZX.trans hX)))
        (by
          intro hmem
          rcases Finset.mem_insert.1 hmem with h | h
          · exact hw₀y.ne h
          · exact hw₀pos.1 (p.1.2 h))
        ((Finset.card_insert_le _ _).trans (by omega)) p.2
      exact ⟨e, fun _ w hw hpos hcl => (he w hw hpos hcl).trans (hw₀l p)⟩
    · exact ⟨d, fun h => absurd h hc⟩
  choose e he using h3
  obtain ⟨d₂, hd₂⟩ := exists_bound hL hLi hsmall e
  obtain ⟨d₃, -, hd₃⟩ := exists_bound_image hL hω hLi i d₂
  -- the pattern `r`: like `w₀` on the bits that come from `G`, like `y` on the other bits
  let r : Finset K → L → Prop := fun v x' =>
    (∃ x < d₂, i (v.card + 1) x = x' ∧ G (insert w₀ v) x) ∨
      ((¬ ∃ x < d₂, i (v.card + 1) x = x') ∧ G' (insert y v) x')
  have hr1 : ∀ v : Finset K, ∀ x < d₂, (r v (i (v.card + 1) x) ↔ G (insert w₀ v) x) := by
    intro v x hx
    constructor
    · rintro (⟨x₁, -, h1, h2⟩ | ⟨h1, -⟩)
      · rwa [← hi _ h1]
      · exact absurd ⟨x, hx, rfl⟩ h1
    · exact fun h => Or.inl ⟨x, hx, rfl, h⟩
  have hr2 : ∀ v : Finset K, ∀ x', (¬ ∃ x < d₂, i (v.card + 1) x = x') →
      (r v x' ↔ G' (insert y v) x') := by
    intro v x' hx'
    constructor
    · rintro (⟨x₁, h0, h1, -⟩ | ⟨-, h1⟩)
      · exact absurd ⟨x₁, h0, h1⟩ hx'
      · exact h1
    · exact fun h => Or.inr ⟨hx', h⟩
  obtain ⟨w, hwX', hwy, hwpos, hw⟩ := hG' y hy Z hZX hyZ hZ (max d d₃) r
  refine ⟨w, ⟨hwX', hwy, hwpos, ?_⟩, ?_⟩
  · -- `w` is close to `y` in the sense of `G'`
    intro v hv hvc x' hx'
    rw [hw v (hv.trans (subset_insert _ _)) hvc x' (hx'.trans_le (le_max_left _ _))]
    by_cases hex : ∃ x < d₂, i (v.card + 1) x = x'
    · obtain ⟨x, hx, rfl⟩ := hex
      rw [hr1 v x hx, hw₀c v hv hvc x (hd₁ _ x hx')]
      exact extends_insert hiG hyX' (hv.trans hZX) (fun h => hyZ (hv h)) hvc x
    · exact hr2 v x' hex
  · -- `w` is close to `w₀` in the sense of `G`, relative to `insert y t`
    intro t ht htc a ha
    have hwt : w ∉ insert y t := by
      intro hmem
      rcases Finset.mem_insert.1 hmem with h | h
      · exact hwy.ne h
      · exact hwpos.1 (ht h)
    have hsub : ((insert y t : Finset K) : Set K) ⊆ insert y Z := by
      rw [Finset.coe_insert]; exact insert_subset_insert ht
    refine he (⟨t, ht⟩, ⟨a, ha⟩) htc w (hX hwX') ⟨fun h => hwt h, ?_⟩ ?_
    · intro z hz
      rcases hsub hz with rfl | hz
      · exact iff_of_false hwy.not_gt hw₀y.not_gt
      · exact (hwpos.2 z hz).trans (hw₀pos.2 z hz).symm
    · intro v hv hvc x hx
      have hx2 : x < d₂ := hx.trans (hd₂ _)
      rw [extends_insert hiG hwX' ((hv.trans hsub).trans (insert_subset hyX' hZX))
        (fun h => hwt (hv h)) hvc x,
        hw v (hv.trans hsub) hvc _ ((hd₃ _ x hx2).trans_le (le_max_right _ _))]
      exact hr1 v x hx2

/-- **Transfer.** An ultrafilter that converges to `y` in the sense of `(X, G)` can be replaced by
one that converges to `y` in the sense of `(X', G')`, with the same limits of the function `F`. -/
theorem transfer (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L)
    (hsc : StronglyCompactOn K L) {X X' : Set K} {G G' : Finset K → L → Prop} {A : L → Type u}
    (hA : ∀ a, #(A a) < #L) {F : Finset K → ∀ a, A a} (hG' : IsGen X' G') (hX : X' ⊆ X)
    (hE : Extends X' G' G) (hF : Captures X G F) {y : K} (hy : y ∈ limPts #L X')
    {U : Ultrafilter K} (hU : Conv X G y U) :
    ∃ U' : Ultrafilter K, Conv X' G' y U' ∧
      ∀ t : Finset K, (t : Set K) ⊆ X' → y ∉ t → t.card ≤ 1 → ∀ a (p : A a → Prop),
        (∀ᶠ w in (U : Filter K), p (F (insert w (insert y t)) a)) →
          ∀ᶠ w in (U' : Filter K), p (F (insert w (insert y t)) a) := by
  have hl : ∀ (t : Finset K) (a : L), ∃ c, ∀ᶠ w in (U : Filter K),
      F (insert w (insert y t)) a = c := fun t a => exists_lim hU.complete (hA a) _
  choose l hl using hl
  obtain ⟨U', hU', hmem⟩ := exists_ultrafilter hL hLi hsc X' y
    (fun Z d => {w ∈ Near X' G' y Z d | ∀ t : Finset K, (t : Set K) ⊆ Z → t.card ≤ 1 → ∀ a < d,
      F (insert w (insert y t)) a = l t a})
    (fun Z Z' d d' hZ hd w hw => ⟨near_mono hZ hd hw.1, fun t ht htc a ha =>
      hw.2 t (ht.trans hZ) htc a (ha.trans_le hd)⟩)
    (fun Z hZX hyZ hZ d => transfer_key hL hω hLi hG' hX hE hF hy hU hl hZX hyZ hZ d)
  refine ⟨U', ⟨hU', fun Z hZ hy hc d => mem_of_superset (hmem Z hZ hy hc d) (sep_subset _ _)⟩, ?_⟩
  intro t ht hyt htc a p hp
  have hpl : p (l t a) := by
    obtain ⟨w, hw1, hw2⟩ := (hp.and (hl t a)).exists
    rwa [hw2] at hw1
  obtain ⟨d, hd⟩ := exists_gt_point hL hLi a
  filter_upwards [hmem t ht (by simpa using hyt) (small_finset hω t) d] with w hw
  rw [hw.2 t Subset.rfl htc a hd]
  exact hpl

/-! ### The three layers -/

omit [LinearOrder L] in
/-- A function of two points can be read from the unordered pair. -/
theorem exists_pair_fun {B : L → Type u} (b : ∀ a, B a) (g : K → K → ∀ a, B a) :
    ∃ F : Finset K → ∀ a, B a, ∀ z y, z < y → F {z, y} = g z y := by
  classical
  refine ⟨fun t => if ht : t.Nonempty then g (t.min' ht) (t.max' ht) else b, fun z y h => ?_⟩
  have h1 : ({z, y} : Finset K).Nonempty := ⟨z, by simp⟩
  have h2 : ({z, y} : Finset K).min' h1 = z := by simp [h.le]
  have h3 : ({z, y} : Finset K).max' h1 = y := by simp [h.le]
  simp only [h1, h2, h3, dite_true]

omit [LinearOrder L] in
/-- A function of a point can be read from the singleton. -/
theorem exists_single_fun {B : L → Type u} (b : ∀ a, B a) (g : K → ∀ a, B a) :
    ∃ F : Finset K → ∀ a, B a, ∀ y, F {y} = g y := by
  classical
  refine ⟨fun t => if ht : t.Nonempty then g (t.min' ht) else b, fun y => ?_⟩
  simp

/-- The conclusions of `TypicalPoints` that are common to the three layers. -/
theorem layer (hω : ℵ₀ < #L) {X : Set K} {G : Finset K → L → Prop} {A : L → Type u}
    {h : Finset K → ∀ a, A a} (hh : Captures X G h) {y : K} (hy : y ∈ X) {U : Ultrafilter K}
    (hU : Conv X G y U) {ε : K → ∀ a, A a}
    (hε : ∀ z ∈ X, z ≠ y → ∀ a, ∀ᶠ w in (U : Filter K), h {z, w, y} a = ε z a)
    {Z : Set K} (hZX : Z ⊆ X) (hyZ : y ∉ Z) (hZ : #Z < #L) (a : L) :
    ∀ᶠ w in (U : Filter K), w ∈ X ∧ w < y ∧ SamePos Z w y ∧ (∀ z ∈ Z, h {z, w, y} a = ε z a) ∧
      ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → h {z, z', w} a = h {z, z', y} a := by
  have := hU.complete
  have h1 : ∀ᶠ w in (U : Filter K), ∀ z ∈ Z, h {z, w, y} a = ε z a :=
    (eventually_cardinal_ball hZ).2 fun z hz => hε z (hZX hz) (fun h => hyZ (h ▸ hz)) a
  have h2 : ∀ᶠ w in (U : Filter K), ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → h {z, z', w} a = h {z, z', y} a := by
    refine (eventually_cardinal_ball hZ).2 fun z hz => (eventually_cardinal_ball hZ).2 fun z' hz' => ?_
    have hsub : (({z, z'} : Finset K) : Set K) ⊆ Z := by
      rw [Finset.coe_pair]; exact insert_subset hz (singleton_subset_iff.2 hz')
    filter_upwards [captures_eventually hω hh hy hU (t := {z, z'}) (hsub.trans hZX)
      (fun h => hyZ (hsub h)) Finset.card_le_two a] with w hw _
    have h3 : ∀ x : K, ({z, z', x} : Finset K) = insert x {z, z'} := fun x => by
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [h3, h3, hw]
  filter_upwards [hU.mem Z hZX hyZ hZ a, h1, h2] with w hw hw1 hw2
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw1, hw2⟩

/-- Functions of pairs that are captured are continuous in one variable, uniformly on `Z`. -/
theorem pair_eventually (hω : ℵ₀ < #L) {X : Set K} {G : Finset K → L → Prop} {B : L → Type u}
    {F : Finset K → ∀ a, B a} (hF : Captures X G F) {y : K} (hy : y ∈ X) {U : Ultrafilter K}
    (hU : Conv X G y U) {Z : Set K} (hZX : Z ⊆ X) (hyZ : y ∉ Z) (hZ : #Z < #L) (a : L) :
    ∀ᶠ w in (U : Filter K), ∀ z ∈ Z, F {w, z} a = F {y, z} a := by
  have := hU.complete
  refine (eventually_cardinal_ball hZ).2 fun z hz => ?_
  exact captures_eventually hω hF hy hU (t := {z})
    (by rw [Finset.coe_singleton]; exact singleton_subset_iff.2 (hZX hz))
    (fun h => hyZ (Finset.mem_singleton.1 h ▸ hz)) (by simp) a

omit [LinearOrder L] in
/-- Reading `ε` from the function `F₁` of pairs: here the order of the pair does not matter. -/
theorem pair_values {A A' : L → Type u} {Φ : (∀ a, A a) → ∀ a, A' a} {ε : K → K → ∀ a, A a}
    {F₁ : Finset K → ∀ a, A' a × A' a × A a}
    (hF₁ : ∀ z y, z < y → F₁ {z, y} = fun a => (Φ (ε y z) a, Φ (ε z y) a, ε y z a))
    {w y z : K} {a : L} (hwz : w ≠ z) (hyz : y ≠ z) (hpos : z < w ↔ z < y)
    (hw : F₁ {w, z} a = F₁ {y, z} a) :
    Φ (ε z w) a = Φ (ε z y) a ∧ Φ (ε w z) a = Φ (ε y z) a := by
  by_cases hz : z < y
  · rw [Finset.pair_comm w z, Finset.pair_comm y z, hF₁ _ _ hz, hF₁ _ _ (hpos.2 hz)] at hw
    simp only [Prod.mk.injEq] at hw
    exact ⟨hw.2.1, hw.1⟩
  · have h1 : y < z := lt_of_le_of_ne (not_lt.1 hz) hyz
    have h2 : w < z := lt_of_le_of_ne (not_lt.1 fun h => hz (hpos.1 h)) hwz
    rw [hF₁ _ _ h1, hF₁ _ _ h2] at hw
    simp only [Prod.mk.injEq] at hw
    exact ⟨hw.1, hw.2.1⟩

/-- The conclusions of `TypicalPoints` that hold in the second and third layer. -/
theorem layer_pair (hω : ℵ₀ < #L) {X : Set K} {G : Finset K → L → Prop} {A A' : L → Type u}
    {Φ : (∀ a, A a) → ∀ a, A' a} {ε : K → K → ∀ a, A a} {F₁ : Finset K → ∀ a, A' a × A' a × A a}
    (hF₁ : ∀ z y, z < y → F₁ {z, y} = fun a => (Φ (ε y z) a, Φ (ε z y) a, ε y z a))
    (hF : Captures X G F₁) {y : K} (hy : y ∈ X) {U : Ultrafilter K} (hU : Conv X G y U)
    {Z : Set K} (hZX : Z ⊆ X) (hyZ : y ∉ Z) (hZ : #Z < #L) (a : L) :
    ∀ᶠ w in (U : Filter K), ∀ z ∈ Z,
      Φ (ε z w) a = Φ (ε z y) a ∧ Φ (ε w z) a = Φ (ε y z) a := by
  filter_upwards [hU.mem Z hZX hyZ hZ a, pair_eventually hω hF hy hU hZX hyZ hZ a] with w hw hw1 z hz
  exact pair_values hF₁ (fun h => hw.2.2.1.1 (h ▸ hz)) (fun h => hyZ (h ▸ hz))
    (hw.2.2.1.2 z hz) (hw1 z hz)

theorem conv_lt (hω : ℵ₀ < #L) {X : Set K} {G : Finset K → L → Prop} {y : K} {U : Ultrafilter K}
    (hU : Conv X G y U) (a : L) : ∀ᶠ w in (U : Filter K), w < y := by
  filter_upwards [hU.mem ∅ (empty_subset _) (notMem_empty _) (by simpa using aleph0_pos.trans hω) a]
    with w hw
  exact hw.2.1

end Typical

open Typical in
/-- In `V`: generic systems and strong compactness give typical points. -/
theorem typicalPoints_of_cohenClass {K L : Type u} [LinearOrder K] [WellFoundedLT K]
    [LinearOrder L] [WellFoundedLT L]
    (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L) (hsc : StronglyCompactOn K L)
    (C : CohenClass K L) : TypicalPoints K L := by
  intro A A' A'' hA hA' hA'' h Φ Ψ
  -- first layer
  obtain ⟨s₃, hs₃⟩ := C.nonempty
  obtain ⟨⟨X₀, G₀⟩, hs₂, -, -, hh₀⟩ := exists_step C hs₃ hA h
  have hU : ∀ y : K, ∃ U : Ultrafilter K, y ∈ limPts #L X₀ → Conv X₀ G₀ y U := by
    intro y
    by_cases hy : y ∈ limPts #L X₀
    · obtain ⟨U, hU⟩ := exists_conv hL hLi hsc (C.gen _ _ hs₂) hy
      exact ⟨U, fun _ => hU⟩
    · exact ⟨pure y, fun h => absurd h hy⟩
  choose U₀ hU₀ using hU
  have hε : ∀ (y z : K) (a : L), ∃ c, y ∈ limPts #L X₀ →
      ∀ᶠ w in (U₀ y : Filter K), h {z, w, y} a = c := by
    intro y z a
    by_cases hy : y ∈ limPts #L X₀
    · obtain ⟨c, hc⟩ := exists_lim (hU₀ y hy).complete (hA a) (fun w => h {z, w, y} a)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨h ∅ a, fun h => absurd h hy⟩
  choose ε hε using hε
  -- second layer
  have hB : ∀ a, #(A' a × A' a × A a) < #L := fun a => by
    simp only [mk_prod, lift_id]
    exact mul_lt_of_lt hL.aleph0_le (hA' a) (mul_lt_of_lt hL.aleph0_le (hA' a) (hA a))
  obtain ⟨F₁, hF₁⟩ := exists_pair_fun (K := K) (fun a => (Φ (h ∅) a, Φ (h ∅) a, h ∅ a))
    (fun z y a => (Φ (ε y z) a, Φ (ε z y) a, ε y z a))
  obtain ⟨⟨X₁, G₁⟩, hs₁, hX₁, hE₁, hF₁c⟩ := exists_step C hs₂ hB F₁
  dsimp only at hX₁ hE₁ hF₁c hh₀
  have hX₁₀ : X₁ ⊆ X₀ := hX₁.trans (sep_subset _ _)
  have hh₁ : Captures X₁ G₁ h := captures_of_extends hL hω hLi hh₀ hE₁ hX₁₀
  have hU : ∀ y : K, ∃ U : Ultrafilter K, y ∈ limPts #L X₁ → Conv X₁ G₁ y U ∧
      ∀ z ∈ X₁, z ≠ y → ∀ a, ∀ᶠ w in (U : Filter K), h {z, w, y} a = ε y z a := by
    intro y
    by_cases hy : y ∈ limPts #L X₁
    · have hy₀ : y ∈ limPts #L X₀ := hX₁ hy.1
      obtain ⟨U, hU, hUt⟩ := transfer hL hω hLi hsc hA (C.gen _ _ hs₁) hX₁₀ hE₁ hh₀ hy (hU₀ y hy₀)
      refine ⟨U, fun _ => ⟨hU, fun z hz hzy a => ?_⟩⟩
      have h1 : ∀ w, ({z, w, y} : Finset K) = insert w (insert y {z}) := fun w => by
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      simp only [h1]
      refine hUt {z} (by simpa using hz) (by simpa using hzy.symm) (by simp) a (· = ε y z a) ?_
      simpa only [h1] using hε y z a hy₀
    · exact ⟨pure y, fun h => absurd h hy⟩
  choose U₁ hU₁ using hU
  have hc : ∀ (y : K) (a : L), ∃ c : A' a × A' a × A a, y ∈ limPts #L X₁ →
      ∀ᶠ w in (U₁ y : Filter K), (Φ (ε y w) a, Φ (ε w y) a, ε y w a) = c := by
    intro y a
    by_cases hy : y ∈ limPts #L X₁
    · obtain ⟨c, hc⟩ := exists_lim (hU₁ y hy).1.complete (hB a)
        (fun w => (Φ (ε y w) a, Φ (ε w y) a, ε y w a))
      exact ⟨c, fun _ => hc⟩
    · exact ⟨(Φ (h ∅) a, Φ (h ∅) a, h ∅ a), fun h => absurd h hy⟩
  choose c hc using hc
  -- third layer
  obtain ⟨F₂, hF₂⟩ := exists_single_fun (K := K) (Ψ (Φ (h ∅)) (Φ (h ∅)))
    (fun y => Ψ (fun a => (c y a).1) (fun a => (c y a).2.1))
  obtain ⟨⟨X₂, G₂⟩, hs₀, hX₂, hE₂, hF₂c⟩ := exists_step C hs₁ hA'' F₂
  dsimp only at hX₂ hE₂ hF₂c
  have hX₂₁ : X₂ ⊆ X₁ := hX₂.trans (sep_subset _ _)
  have hh₂ : Captures X₂ G₂ h := captures_of_extends hL hω hLi hh₁ hE₂ hX₂₁
  have hF₁c₂ : Captures X₂ G₂ F₁ := captures_of_extends hL hω hLi hF₁c hE₂ hX₂₁
  have hU₂ : ∀ y ∈ limPts #L X₂, ∃ U : Ultrafilter K, Conv X₂ G₂ y U ∧
      (∀ z ∈ X₂, z ≠ y → ∀ a, ∀ᶠ w in (U : Filter K), h {z, w, y} a = ε y z a) ∧
      ∀ a, ∀ᶠ w in (U : Filter K), (Φ (ε y w) a, Φ (ε w y) a, ε y w a) = c y a := by
    intro y hy
    have hy₁ : y ∈ limPts #L X₁ := hX₂ hy.1
    obtain ⟨hU₁y, hU₁ε⟩ := hU₁ y hy₁
    have hAB : ∀ a, #(A a × A' a × A' a × A a) < #L := fun a => by
      rw [mk_prod, lift_id, lift_id]
      exact mul_lt_of_lt hL.aleph0_le (hA a) (hB a)
    obtain ⟨U, hU, hUt⟩ := transfer hL hω hLi hsc hAB (C.gen _ _ hs₀) hX₂₁ hE₂
      (captures_prod hh₁ hF₁c) hy hU₁y
    refine ⟨U, hU, fun z hz hzy a => ?_, fun a => ?_⟩
    · have h1 : ∀ w, ({z, w, y} : Finset K) = insert w (insert y {z}) := fun w => by
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      simp only [h1]
      refine hUt {z} (by simpa using hz) (by simpa using hzy.symm) (by simp) a
        (fun x => x.1 = ε y z a) ?_
      simpa only [h1] using hU₁ε z (hX₂₁ hz) hzy a
    · have h1 : ∀ᶠ w in (U : Filter K), F₁ {w, y} a = c y a := by
        refine hUt ∅ (by simp) (by simp) (by simp) a (fun x => x.2 = c y a) ?_
        filter_upwards [conv_lt hω hU₁y a, hc y a hy₁] with w hw hwc
        exact (congrFun (hF₁ _ _ hw) a).trans hwc
      filter_upwards [conv_lt hω hU a, h1] with w hw hwc
      exact (congrFun (hF₁ _ _ hw) a).symm.trans hwc
  -- the conclusions
  refine ⟨![X₀, X₁, X₂], ![limPts #L X₀, limPts #L X₁, limPts #L X₂], ε, fun y a => (c y a).2.2,
    fun y a => (c y a).1, fun y a => (c y a).2.1, C.lim_nonempty _ _ hs₀, ?_, hX₁, hX₂, ?_⟩
  · intro k
    fin_cases k <;> exact sep_subset _ _
  · intro k
    fin_cases k
    · intro y hy Z hZX hyZ hZ a
      have hU := hU₀ y hy
      obtain ⟨w, hwX, hwy, hpos, hw1, hw2⟩ :=
        (layer hω hh₀ hy.1 hU (fun z _ _ a => hε y z a hy) hZX hyZ hZ a).exists
      exact ⟨w, hwX, hwy, hpos, hw1, hw2, fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
    · intro y hy Z hZX hyZ hZ a
      obtain ⟨hU, hUε⟩ := hU₁ y hy
      obtain ⟨w, ⟨hwX, hwy, hpos, hw1, hw2⟩, hw3, hw4⟩ :=
        ((layer hω hh₁ hy.1 hU hUε hZX hyZ hZ a).and
          ((layer_pair hω hF₁ hF₁c hy.1 hU hZX hyZ hZ a).and (hc y a hy))).exists
      exact ⟨w, hwX, hwy, hpos, hw1, hw2,
        fun _ => ⟨hw3, congrArg Prod.fst hw4, congrArg (fun x => x.2.1) hw4,
          congrArg (fun x => x.2.2) hw4⟩, fun h => absurd h (by decide)⟩
    · intro y hy Z hZX hyZ hZ a
      obtain ⟨U, hU, hUε, hUc⟩ := hU₂ y hy
      have hw5 : ∀ᶠ w in (U : Filter K), F₂ {w} a = F₂ {y} a := by
        simpa using captures_eventually hω hF₂c hy.1 hU (t := ∅) (by simp) (by simp) (by simp) a
      obtain ⟨w, ⟨hwX, hwy, hpos, hw1, hw2⟩, hw3, hw4, hw5⟩ :=
        ((layer hω hh₂ hy.1 hU hUε hZX hyZ hZ a).and
          ((layer_pair hω hF₁ hF₁c₂ hy.1 hU hZX hyZ hZ a).and ((hUc a).and hw5))).exists
      rw [hF₂, hF₂] at hw5
      exact ⟨w, hwX, hwy, hpos, hw1, hw2,
        fun _ => ⟨hw3, congrArg Prod.fst hw4, congrArg (fun x => x.2.1) hw4,
          congrArg (fun x => x.2.2) hw4⟩, fun _ => hw5⟩

end Erdos1167
