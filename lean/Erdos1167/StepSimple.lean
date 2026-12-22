import Erdos1167.PairTools1
import Erdos1167.PairTools2

/-!
# The facts (K3) and (K7): `2 ^ κ ↛ (κ, (4)_ρ)³`, `2 ^ 2 ^ ρ ↛ (4)³_ρ`, `2 ^ κ ↛ (κ, 5)⁴`

EHMR84: Corollary 25.7 (p. 144), relation (11) (p. 142), and Corollary 19.8 (15) (p. 109) with Theorem 25.1 (4) (p. 138).
The proofs here are more direct than in the book. All three facts come from relations for pairs on the same set.

* `SS.not_arrow_pairs_cof`: `2 ^ κ ↛ (κ)²` with `2 · cf κ` colours, for every infinite `κ` (a weak form of Corollary 19.8 (15)). Split the
  places `κ` into `cf κ` blocks of size `< κ`. The colour of `{x, y}` is the block of the first difference of `x` and `y`, together with
  the Sierpiński colour (does the lexicographic order agree with a well-order at `{x, y}`?).
* `SS.exists_triples`: from a colouring `c` of the pairs with at most `2 ^ ρ` colours one gets a colouring of the triples `x < y < z` with
  the new colour `none` if `c x y = c y z`, and with `ρ` other colours, which have no homogeneous sets with four elements.
  For this the colours of the pairs are written as 0-1-sequences of length `ρ`.
* `SS.not_arrow_quadruples`: the proof of Theorem 25.1 (4) for `r = 2`. A quadruple `x < y < z < t` has the second colour if
  `c x y < c y z ≥ c z t`.
-/

open Cardinal Set
universe u
namespace Erdos1167

namespace SS

/-! ### Preliminaries -/

/-- The increasing enumeration of a finite set. -/
theorem sort_toFinset {W : Type u} [LinearOrder W] {l : List W} (hl : l.Pairwise (· < ·)) : l.toFinset.sort = l :=
  (List.toFinset_sort (· ≤ ·) (hl.imp ne_of_lt)).2 (hl.imp le_of_lt)

/-- A function of increasing triples as a colouring of sets. -/
theorem exists_col3 {W Γ : Type u} [LinearOrder W] [Nonempty Γ] (g : W → W → W → Γ) :
    ∃ f : Finset W → Γ, ∀ x y z, x < y → y < z → f {x, y, z} = g x y z := by
  refine ⟨fun s => match s.sort with
    | [x, y, z] => g x y z
    | _ => Classical.arbitrary Γ, fun x y z hxy hyz => ?_⟩
  have h : ({x, y, z} : Finset W).sort = [x, y, z] := by
    simpa using sort_toFinset (l := [x, y, z]) (by simp [hxy, hyz, hxy.trans hyz])
  simp only [h]

/-- A function of increasing quadruples as a colouring of sets. -/
theorem exists_col4 {W Γ : Type u} [LinearOrder W] [Nonempty Γ] (g : W → W → W → W → Γ) :
    ∃ f : Finset W → Γ, ∀ x y z t, x < y → y < z → z < t → f {x, y, z, t} = g x y z t := by
  refine ⟨fun s => match s.sort with
    | [x, y, z, t] => g x y z t
    | _ => Classical.arbitrary Γ, fun x y z t hxy hyz hzt => ?_⟩
  have h : ({x, y, z, t} : Finset W).sort = [x, y, z, t] := by
    simpa using sort_toFinset (l := [x, y, z, t])
      (by simp [hxy, hyz, hzt, hxy.trans hyz, hyz.trans hzt, (hxy.trans hyz).trans hzt])
  simp only [h]

/-- The increasing enumeration of a set with `n` elements. -/
theorem exists_enum {W : Type u} [LinearOrder W] {H : Set W} {n : ℕ} (h : #H = n) :
    ∃ x : Fin n → W, StrictMono x ∧ ∀ i, x i ∈ H := by
  obtain ⟨t, rfl, ht⟩ := mk_set_eq_nat_iff_finset.1 h
  exact ⟨t.orderEmbOfFin ht, (t.orderEmbOfFin ht).strictMono, fun i => t.orderEmbOfFin_mem ht i⟩

/-- Final segments of the initial ordinal of `κ` have size `κ`. -/
theorem mk_Ioi {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (b : κ.ord.ToType) : #(Ioi b) = κ := by
  have : Infinite κ.ord.ToType := by rw [infinite_iff, mk_ord_toType]; exact hκ
  rw [← compl_Iic, mk_compl_of_infinite _ (by rw [mk_ord_toType]; exact PT2.mk_Iic_lt hκ b), mk_ord_toType]

/-- A negative relation is given by a colouring of a well-order. -/
theorem exists_of_not_arrow {μ : Cardinal.{u}} {r : ℕ} {Γ : Type u} {ν : Γ → Cardinal.{u}} (h : ¬ Arrow μ r ν) :
    ∃ (W : Type u) (_ : LinearOrder W) (_ : WellFoundedLT W) (f : Finset W → Γ), #W = μ ∧
      ∀ (i : Γ) (H : Set W), #H = ν i → ∃ s : Finset W, s.card = r ∧ ↑s ⊆ H ∧ f s ≠ i := by
  unfold Arrow at h
  push Not at h
  obtain ⟨A, hA, f, hf⟩ := h
  exact ⟨A, IsWellOrder.linearOrder WellOrderingRel, (inferInstance : IsWellOrder A WellOrderingRel).wf, f, hA, hf⟩

/-- Pairs `x < y` are enough for a homogeneous set. -/
theorem hom_of_lt {W Γ : Type u} [LinearOrder W] {f : Finset W → Γ} {i : Γ} {H : Set W}
    (h : ∀ x ∈ H, ∀ y ∈ H, x < y → f {x, y} = i) (s : Finset W) (hs : s.card = 2) (hsH : ↑s ⊆ H) : f s = i :=
  PT2.pair_ext (fun x hx y hy hxy => by
    rcases lt_or_gt_of_ne hxy with h1 | h1
    · exact h x hx y hy h1
    · rw [Finset.pair_comm]; exact h y hy x hx h1) s hs hsH

theorem hom3 {W Γ : Type u} [LinearOrder W] {f : Finset W → Γ} {i : Γ} {H : Set W}
    (h : ∀ s : Finset W, s.card = 3 → ↑s ⊆ H → f s = i) {x y z : W} (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H)
    (hxy : x < y) (hyz : y < z) : f {x, y, z} = i := by
  refine h _ (Finset.card_eq_three.2 ⟨x, y, z, hxy.ne, (hxy.trans hyz).ne, hyz.ne, rfl⟩) ?_
  simp [insert_subset_iff, hx, hy, hz]

theorem hom4 {W Γ : Type u} [LinearOrder W] {f : Finset W → Γ} {i : Γ} {H : Set W}
    (h : ∀ s : Finset W, s.card = 4 → ↑s ⊆ H → f s = i) {x y z t : W} (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H) (ht : t ∈ H)
    (hxy : x < y) (hyz : y < z) (hzt : z < t) : f {x, y, z, t} = i := by
  refine h _ ?_ (by simp [insert_subset_iff, hx, hy, hz, ht])
  rw [Finset.card_insert_of_notMem (by simp [hxy.ne, (hxy.trans hyz).ne, ((hxy.trans hyz).trans hzt).ne]),
    Finset.card_eq_three.2 ⟨y, z, t, hyz.ne, (hyz.trans hzt).ne, hzt.ne, rfl⟩]

/-- A colouring without homogeneous sets of size `κ` is not constant on the pairs of a final segment of an increasing sequence of
length `κ`. -/
theorem not_const {W N : Type u} [LinearOrder W] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {c : Finset W → N}
    (hc : ∀ (i : N) (H : Set W), #H = κ → ∃ s : Finset W, s.card = 2 ∧ ↑s ⊆ H ∧ c s ≠ i) {g : κ.ord.ToType → W}
    (hg : StrictMono g) (b : κ.ord.ToType) (i : N) (h : ∀ y z, b < y → y < z → c {g y, g z} = i) : False := by
  obtain ⟨s, hs, hsH, hne⟩ := hc i (g '' Ioi b) (by rw [mk_image_eq hg.injective, mk_Ioi hκ])
  refine hne (hom_of_lt ?_ s hs hsH)
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hyz
  exact h y z hy (hg.lt_iff_lt.1 hyz)

/-! ### From pairs to triples -/

/-- The colours of the pairs are written as 0-1-sequences on `J`. If `c x y ≠ c y z`, then the colour of the triple `x < y < z` is a place
where `c x y` and `c y z` differ, together with the value of `c x y` at this place. -/
theorem exists_triples {W N J : Type u} [LinearOrder W] (c : W → W → N) (hJ : ℵ₀ ≤ #J) (hN : #N ≤ 2 ^ #J) :
    ∃ f : Finset W → Option J,
      (∀ (j : J) (H : Set W), (∀ s : Finset W, s.card = 3 → ↑s ⊆ H → f s = some j) → #H ≠ 4) ∧
      ∀ H : Set W, (∀ s : Finset W, s.card = 3 → ↑s ⊆ H → f s = none) →
        ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → c x y = c y z := by
  classical
  obtain ⟨h⟩ : #N ≤ #(J → Bool) := by simpa using hN
  obtain ⟨e⟩ : #(J × Bool) ≤ #J := by
    have h1 : #(J × Bool) = #J * 2 := by simp
    rw [h1]
    exact mul_le_of_le hJ le_rfl ((natCast_lt_aleph0 (n := 2)).le.trans hJ)
  have hd : ∀ m n : N, m ≠ n → ∃ a, h m a ≠ h n a := fun m n hmn => Function.ne_iff.1 (h.injective.ne hmn)
  have : Nonempty J := mk_ne_zero_iff.1 (aleph0_pos.trans_le hJ).ne'
  choose! a ha using hd
  obtain ⟨f, hf⟩ := exists_col3 (Γ := Option J) fun x y z =>
    if c x y = c y z then none else some (e (a (c x y) (c y z), h (c x y) (a (c x y) (c y z))))
  refine ⟨f, fun j H hH hc => ?_, fun H hH x hx y hy z hz hxy hyz => ?_⟩
  · obtain ⟨x, hx, hxH⟩ := exists_enum (n := 4) (by simpa using hc)
    have h01 : x 0 < x 1 := hx (by decide)
    have h12 : x 1 < x 2 := hx (by decide)
    have h23 : x 2 < x 3 := hx (by decide)
    have h1 := hom3 hH (hxH 0) (hxH 1) (hxH 2) h01 h12
    have h2 := hom3 hH (hxH 1) (hxH 2) (hxH 3) h12 h23
    rw [hf _ _ _ h01 h12] at h1
    rw [hf _ _ _ h12 h23] at h2
    split_ifs at h1 h2 with h3 h4
    have h5 := e.injective (Option.some.inj (h1.trans h2.symm))
    simp only [Prod.mk.injEq] at h5
    refine ha _ _ h3 ?_
    rw [h5.2, ← h5.1]
  · have h1 := hom3 hH hx hy hz hxy hyz
    rw [hf _ _ _ hxy hyz] at h1
    by_contra h2
    simp [h2] at h1

/-- If `μ ↛ (κ)²` with at most `2 ^ #J` colours, then `μ ↛ (κ, (4)_J)³`. -/
theorem not_arrow_triples {μ κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {N J : Type u} (hJ : ℵ₀ ≤ #J) (hN : #N ≤ 2 ^ #J)
    (h : ¬ Arrow μ 2 fun _ : N => κ) : ¬ Arrow μ 3 (tg (J := J) κ 4) := by
  obtain ⟨W, _, _, c, hW, hc⟩ := exists_of_not_arrow h
  obtain ⟨f, hf1, hf2⟩ := exists_triples (fun x y => c {x, y}) hJ hN
  intro hA
  obtain ⟨i | j, H, hH, h1⟩ := hA W hW f
  · obtain ⟨g, hg, hgH⟩ := PT2.exists_strictMono (σ := κ) hH
    have h2 : ∀ x y z, x < y → y < z → c {g x, g y} = c {g y, g z} := fun x y z hxy hyz =>
      hf2 H h1 _ (hgH x) _ (hgH y) _ (hgH z) (hg hxy) (hg hyz)
    obtain ⟨x₀⟩ : Nonempty κ.ord.ToType := by
      rw [← mk_ne_zero_iff, mk_ord_toType]; exact (aleph0_pos.trans_le hκ).ne'
    obtain ⟨y₀, hy₀⟩ := PT2.exists_gt' hκ x₀
    exact not_const hκ hc hg y₀ (c {g x₀, g y₀}) fun y z hy hyz => by
      rw [← h2 y₀ y z hy hyz, ← h2 x₀ y₀ y hy₀ hy]
  · exact hf1 j H h1 hH

/-! ### From pairs to quadruples -/

/-- EHMR84, Theorem 25.1 (4), for `r = 2`: if `μ ↛ (κ)²` with fewer than `κ` colours, then `μ ↛ (κ, 5)⁴`. -/
theorem not_arrow_quadruples {μ κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {N J : Type u} (hN : #N < κ)
    (h : ¬ Arrow μ 2 fun _ : N => κ) (hJ : #J = 1) : ¬ Arrow μ 4 (tg (J := J) κ 5) := by
  classical
  obtain ⟨W, _, _, c, hW, hc⟩ := exists_of_not_arrow h
  let _ : LinearOrder N := IsWellOrder.linearOrder WellOrderingRel
  have : WellFoundedLT N := (inferInstance : IsWellOrder N WellOrderingRel).wf
  obtain ⟨j₀⟩ : Nonempty J := mk_ne_zero_iff.1 (by rw [hJ]; exact one_ne_zero)
  obtain ⟨f, hf⟩ := exists_col4 (Γ := Option J) fun x y z t : W =>
    if c {x, y} < c {y, z} ∧ c {z, t} ≤ c {y, z} then some j₀ else none
  intro hA
  obtain ⟨i | j, H, hH, h1⟩ := hA W hW f
  · obtain ⟨g, hg, hgH⟩ := PT2.exists_strictMono (σ := κ) hH
    -- once `c` has increased, it goes on increasing
    have h2 : ∀ x y z t, x < y → y < z → z < t → c {g x, g y} < c {g y, g z} → c {g y, g z} < c {g z, g t} := by
      intro x y z t hxy hyz hzt hlt
      have h3 := hom4 h1 (hgH x) (hgH y) (hgH z) (hgH t) (hg hxy) (hg hyz) (hg hzt)
      rw [hf _ _ _ _ (hg hxy) (hg hyz) (hg hzt)] at h3
      by_contra h4
      rw [ite_eq_left ⟨hlt, not_lt.1 h4⟩] at h3
      exact absurd h3 (by simp)
    by_cases h3 : ∃ x y z, x < y ∧ y < z ∧ c {g x, g y} < c {g y, g z}
    · -- `c` increases somewhere: then there are `κ` colours
      obtain ⟨x, y, z, hxy, hyz, hlt⟩ := h3
      have h4 : ∀ a b d, z < a → a < b → b < d → c {g a, g b} < c {g b, g d} := fun a b d hza hab hbd =>
        h2 z a b d hza hab hbd (h2 y z a b hyz hza hab (h2 x y z a hxy hyz hza hlt))
      have h5 : ∀ a : κ.ord.ToType, ∃ b, a < b ∧ ∀ d, a < d → b ≤ d := fun a => by
        obtain ⟨b, hb, hmin⟩ := wellFounded_lt.has_min (Ioi a) (PT2.exists_gt' hκ a)
        exact ⟨b, hb, fun d hd => not_lt.1 (hmin d hd)⟩
      choose S hS1 hS2 using h5
      have h6 : ∀ a b, z < a → a < b → c {g a, g (S a)} < c {g b, g (S b)} := fun a b hza hab => by
        rcases (hS2 a b hab).eq_or_lt with h7 | h7
        · subst h7
          exact h4 a (S a) (S (S a)) hza (hS1 a) (hS1 _)
        · exact (h4 a (S a) b hza (hS1 a) h7).trans (h4 (S a) b (S b) (hza.trans (hS1 a)) h7 (hS1 b))
      have h7 : StrictMono fun a : Ioi z => c {g a, g (S a)} := fun a b hab => h6 a b a.2 hab
      have h8 := mk_le_of_injective h7.injective
      rw [mk_Ioi hκ] at h8
      exact absurd h8 (not_le.2 hN)
    · -- `c` never increases: then it is constant from some place on
      push Not at h3
      obtain ⟨x₀⟩ : Nonempty κ.ord.ToType := by
        rw [← mk_ne_zero_iff, mk_ord_toType]; exact (aleph0_pos.trans_le hκ).ne'
      obtain ⟨y₀, hy₀⟩ := PT2.exists_gt' hκ x₀
      obtain ⟨m, ⟨a, b, hab, rfl⟩, hmin⟩ := wellFounded_lt.has_min {n | ∃ a b, a < b ∧ c {g a, g b} = n} ⟨_, x₀, y₀, hy₀, rfl⟩
      exact not_const hκ hc hg b (c {g a, g b}) fun y z hby hyz =>
        le_antisymm ((h3 b y z hby hyz).trans (h3 a b y hab hby)) (not_lt.1 (hmin _ ⟨y, z, hyz, rfl⟩))
  · obtain ⟨x, hx, hxH⟩ := exists_enum (n := 5) (by simpa [tg] using hH)
    have h01 : x 0 < x 1 := hx (by decide)
    have h12 : x 1 < x 2 := hx (by decide)
    have h23 : x 2 < x 3 := hx (by decide)
    have h34 : x 3 < x 4 := hx (by decide)
    have h2 := hom4 h1 (hxH 0) (hxH 1) (hxH 2) (hxH 3) h01 h12 h23
    have h3 := hom4 h1 (hxH 1) (hxH 2) (hxH 3) (hxH 4) h12 h23 h34
    rw [hf _ _ _ _ h01 h12 h23] at h2
    rw [hf _ _ _ _ h12 h23 h34] at h3
    split_ifs at h2 h3 with h4 h5
    exact absurd h5.1 (not_lt.2 h4.2)

/-! ### Pairs of `2 ^ κ` with `2 · cf κ` colours -/

/-- If the first difference of `x` and `y` lies in `F`, then `x` and `y` have the same lexicographic order as their restrictions to `F`. -/
theorem lex_restrict {I T : Type u} [LinearOrder I] [LinearOrder T] {F : Set I} {x y : I → T} {i : I} (hi : i ∈ F)
    (h1 : ∀ j < i, x j = y j) (h2 : x i ≠ y i) (h : toLex x < toLex y) :
    toLex (fun j : F => x j) < toLex (fun j : F => y j) := by
  obtain ⟨k, hk1, hk2⟩ := h
  have hki : k = i := by
    rcases lt_trichotomy k i with h3 | h3 | h3
    · exact absurd (h1 k h3) hk2.ne
    · exact h3
    · exact absurd (hk1 i h3) h2
  subst hki
  exact ⟨⟨k, hi⟩, fun j hj => h1 j hj, hk2⟩

/-- A weak form of EHMR84, Corollary 19.8 (15), for every infinite `κ`: `2 ^ κ ↛ (κ)²` with `2 · cf κ` colours. -/
theorem not_arrow_pairs_cof {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {N : Type u} (hN : #N = κ.ord.cof) :
    ¬ Arrow (2 ^ κ) 2 fun _ : N × ULift.{u} Bool => κ := by
  classical
  -- the blocks
  obtain ⟨c, hc⟩ := PT2.exists_cofinal hN
  choose b hb using hc
  have hbs : ∀ n, #{i | b i = n} < κ := fun n =>
    (mk_le_mk_of_subset fun i (hi : b i = n) => show i ≤ c n from hi ▸ hb i).trans_lt (PT2.mk_Iic_lt hκ (c n))
  -- the points and their first differences
  obtain ⟨e⟩ : Nonempty ((2 ^ κ : Cardinal.{u}).ord.ToType ≃ (κ.ord.ToType → ULift.{u} Bool)) := Cardinal.eq.1 (by simp)
  have hne : Nonempty κ.ord.ToType := by
    rw [← mk_ne_zero_iff, mk_ord_toType]; exact (aleph0_pos.trans_le hκ).ne'
  have hd : ∀ x y : κ.ord.ToType → ULift.{u} Bool, x ≠ y → ∃ i, (∀ j < i, x j = y j) ∧ x i ≠ y i := fun x y hxy => by
    obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | x i ≠ y i} (Function.ne_iff.1 hxy)
    exact ⟨i, fun j hj => not_not.1 fun h => hmin j h hj, hi⟩
  choose! d hd1 hd2 using hd
  have : Nonempty N := hne.map b
  obtain ⟨f, hf⟩ := PT2.exists_col (A := (2 ^ κ : Cardinal.{u}).ord.ToType) (Γ := N × ULift.{u} Bool) fun x y =>
    (b (d (e x) (e y)), ⟨decide (toLex (e x) < toLex (e y))⟩)
  intro hA
  obtain ⟨⟨n, ⟨s⟩⟩, H, hH, h1⟩ := hA _ (mk_ord_toType _) f
  replace hH : #H = κ := hH
  have h2 : ∀ x ∈ H, ∀ y ∈ H, x < y → b (d (e x) (e y)) = n ∧ (toLex (e x) < toLex (e y) ↔ s = true) := by
    intro x hx y hy hxy
    have h3 := h1 {x, y} (Finset.card_pair hxy.ne) (by simp [insert_subset_iff, hx, hy])
    rw [hf x y hxy] at h3
    simp only [Prod.mk.injEq, ULift.up.injEq] at h3
    exact ⟨h3.1, by simp [← h3.2]⟩
  set F : Set κ.ord.ToType := {i | b i = n} with hF
  rcases lt_or_ge #F ℵ₀ with hF0 | hF0
  · -- a finite block
    have h3 : Function.Injective fun (x : H) (i : F) => e x.1 i.1 := by
      intro x y hxy
      by_contra hne
      wlog hlt : x < y generalizing x y
      · exact this hxy.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
      have hne' : e x.1 ≠ e y.1 := fun h => hne (Subtype.ext (e.injective h))
      exact hd2 _ _ hne' (congrFun hxy ⟨d (e x.1) (e y.1), (h2 x.1 x.2 y.1 y.2 hlt).1⟩)
    have h4 := mk_le_of_injective h3
    rw [hH] at h4
    have h5 : #(F → ULift.{u} Bool) < ℵ₀ := by
      have : #(F → ULift.{u} Bool) = 2 ^ #F := by simp
      rw [this]
      exact power_lt_aleph0 (natCast_lt_aleph0 (n := 2)) hF0
    exact absurd (hκ.trans h4) (not_le.2 h5)
  · -- an infinite block: a monotone sequence of length `(#F)⁺` in the lexicographic order on this block
    obtain ⟨H', hH', hc'⟩ := le_mk_iff_exists_subset.1 ((Order.succ_le_of_lt (hbs n)).trans hH.ge : Order.succ #F ≤ #H)
    obtain ⟨g, hg, hgH⟩ := PT2.exists_strictMono hc'
    have h3 : ∀ x y, x < y → e (g x) ≠ e (g y) := fun x y hxy h => (hg hxy).ne (e.injective h)
    have h4 : ∀ x y, x < y → d (e (g x)) (e (g y)) ∈ F ∧ (toLex (e (g x)) < toLex (e (g y)) ↔ s = true) :=
      fun x y hxy => h2 _ (hH' (hgH x)) _ (hH' (hgH y)) (hg hxy)
    cases s with
    | true =>
      refine PT2.not_strictMono_lex (isRegular_succ hF0) (I := F) (Order.lt_succ _)
        (by simpa using (natCast_lt_aleph0 (n := 2)).trans_le (hF0.trans (Order.le_succ _))) (fun x i => e (g x) i.1) fun x y hxy => ?_
      exact lex_restrict (h4 x y hxy).1 (hd1 _ _ (h3 x y hxy)) (hd2 _ _ (h3 x y hxy)) ((h4 x y hxy).2.2 rfl)
    | false =>
      refine PT2.not_strictAnti_lex (isRegular_succ hF0) (I := F) (Order.lt_succ _) (fun x i => e (g x) i.1) fun x y hxy => ?_
      refine lex_restrict (h4 x y hxy).1 (fun j hj => (hd1 _ _ (h3 x y hxy) j hj).symm) (hd2 _ _ (h3 x y hxy)).symm ?_
      exact lt_of_le_of_ne (not_lt.1 fun h => Bool.false_ne_true ((h4 x y hxy).2.1 h)) fun h => h3 x y hxy (toLex.injective h).symm

end SS

/-! ### The three facts -/

/-- (K3), first part: EHMR84, Corollary 25.7, p. 144. -/
theorem k3 : K3.{u} := by
  intro κ hκ J hJ
  have h0 := PT2.aleph0_le_cof hκ
  have hJi : ℵ₀ ≤ #J := by
    by_contra h
    exact absurd (h0.trans hJ) (not_le.2 (power_lt_aleph0 (natCast_lt_aleph0 (n := 2)) (not_le.1 h)))
  obtain ⟨N, hN⟩ : ∃ N : Type u, #N = κ.ord.cof := ⟨_, mk_out _⟩
  refine SS.not_arrow_triples hκ hJi ?_ (SS.not_arrow_pairs_cof hκ hN)
  have h1 : #(N × ULift.{u} Bool) = κ.ord.cof * 2 := by simp [hN]
  rw [h1]
  exact mul_le_of_le (h0.trans hJ) hJ ((natCast_lt_aleph0 (n := 2)).le.trans (h0.trans hJ))

/-- (K3), second part: EHMR84, relation (11), p. 142. -/
theorem k3' : K3'.{u} := by
  intro J hJ
  have h0 : ¬ Arrow (2 ^ #(Set J)) 2 fun _ : Set J => 3 := not_arrow_two_pow (by rw [mk_set]; exact hJ.trans (cantor _).le)
  rw [mk_set] at h0
  obtain ⟨W, _, _, c, hW, hc⟩ := SS.exists_of_not_arrow h0
  obtain ⟨f, hf1, hf2⟩ := SS.exists_triples (fun x y => c {x, y}) hJ (mk_set (α := J)).le
  have h1 : ¬ Arrow (2 ^ (2 ^ #J : Cardinal.{u})) 3 fun _ : Option J => 4 := by
    intro hA
    obtain ⟨i | j, H, hH, h1⟩ := hA W hW f
    · -- the first three points of `H` would be a homogeneous triangle
      obtain ⟨x, hx, hxH⟩ := SS.exists_enum (n := 4) (by simpa using hH)
      have h01 : x 0 < x 1 := hx (by decide)
      have h12 : x 1 < x 2 := hx (by decide)
      have h23 : x 2 < x 3 := hx (by decide)
      have e1 := hf2 H h1 _ (hxH 0) _ (hxH 1) _ (hxH 2) h01 h12
      have e2 := hf2 H h1 _ (hxH 0) _ (hxH 2) _ (hxH 3) (h01.trans h12) h23
      have e3 := hf2 H h1 _ (hxH 1) _ (hxH 2) _ (hxH 3) h12 h23
      have h3 : #({x 0, x 1, x 2} : Set W) = (3 : ℕ) := mk_set_eq_nat_iff_finset.2
        ⟨{x 0, x 1, x 2}, by simp, Finset.card_eq_three.2 ⟨x 0, x 1, x 2, h01.ne, (h01.trans h12).ne, h12.ne, rfl⟩⟩
      obtain ⟨s, hs, hsH, hne⟩ := hc (c {x 0, x 1}) {x 0, x 1, x 2} h3
      refine hne (SS.hom_of_lt ?_ s hs hsH)
      rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab
      · exact absurd hab (lt_irrefl _)
      · rfl
      · exact e2.trans (e3.symm.trans e1.symm)
      · exact absurd hab h01.not_gt
      · exact absurd hab (lt_irrefl _)
      · exact e1.symm
      · exact absurd hab (h01.trans h12).not_gt
      · exact absurd hab h12.not_gt
      · exact absurd hab (lt_irrefl _)
    · exact hf1 j H h1 hH
  obtain ⟨e⟩ : #(Option J) ≤ #J := by rw [mk_option]; exact (add_one_eq hJ).le
  exact not_arrow_of_injective e e.injective (fun _ => le_rfl) (fun _ => by norm_num) h1

/-- (K7): EHMR84, Corollary 19.8 (15), p. 109, and Theorem 25.1 (4), p. 138. -/
theorem k7 : K7.{u} := by
  intro κ hκ J hJ
  obtain ⟨N, hN⟩ : ∃ N : Type u, #N = κ.ord.cof := ⟨_, mk_out _⟩
  refine SS.not_arrow_quadruples hκ.1 ?_ (SS.not_arrow_pairs_cof hκ.1 hN) hJ
  have h1 : #(N × ULift.{u} Bool) = κ.ord.cof * 2 := by simp [hN]
  rw [h1]
  exact mul_lt_of_lt hκ.1 hκ.2 ((natCast_lt_aleph0 (n := 2)).trans_le hκ.1)

end Erdos1167
