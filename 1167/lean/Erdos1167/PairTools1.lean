import Erdos1167.Stepping

/-!
# Tools for pairs, part 1

* `Arrow.mono`, `not_arrow_of_injective`: monotonicity in the targets, and fewer colours.
* `ramsey`: the infinite Ramsey theorem for all exponents, with a nonprincipal ultrafilter.
* `erdos_dushnik_miller`: `lam → (lam, ω)²` for all infinite `lam`, also singular ones.
* `ramification`: Lemma 1.1 of Part II of the supplement.
* `arrow_three`: the analogue of Lemma 1.1 for triples (Part II of the supplement, 2.2, the case "`F` is finite").
-/

open Cardinal Set
universe u
namespace Erdos1167

namespace PT1

/-- It is enough to find homogeneous sets that are at least as large as required. -/
theorem arrow_intro {μ : Cardinal.{u}} {r : ℕ} {Γ : Type u} {ν : Γ → Cardinal.{u}}
    (h : ∀ A : Type u, #A = μ → ∀ f : Finset A → Γ,
      ∃ (i : Γ) (H : Set A), ν i ≤ #H ∧ ∀ s : Finset A, s.card = r → ↑s ⊆ H → f s = i) :
    Arrow μ r ν := by
  intro A hA f
  obtain ⟨i, H, hH, h1⟩ := h A hA f
  obtain ⟨H', hH', hc⟩ := Cardinal.le_mk_iff_exists_subset.1 hH
  exact ⟨i, H', hc, fun s hs hsH => h1 s hs (hsH.trans hH')⟩

end PT1

/-- Monotonicity in the targets. -/
theorem Arrow.mono {μ : Cardinal.{u}} {r : ℕ} {Γ : Type u} {ν ν' : Γ → Cardinal.{u}} (h : ∀ i, ν' i ≤ ν i)
    (hA : Arrow μ r ν) : Arrow μ r ν' := by
  refine PT1.arrow_intro fun A hAc f => ?_
  obtain ⟨i, H, hH, h1⟩ := hA A hAc f
  exact ⟨i, H, hH ▸ h i, h1⟩

/-- Fewer colours: if the colours are mapped injectively and the targets do not decrease, a negative relation is preserved. -/
theorem not_arrow_of_injective {μ : Cardinal.{u}} {r : ℕ} {Γ Γ' : Type u} {ν : Γ → Cardinal.{u}} {ν' : Γ' → Cardinal.{u}}
    (e : Γ → Γ') (he : Function.Injective e) (h : ∀ i, ν i ≤ ν' (e i)) (hr : ∀ i, (r : Cardinal.{u}) ≤ ν' i)
    (hA : ¬ Arrow μ r ν) : ¬ Arrow μ r ν' := by
  refine fun hA' => hA (PT1.arrow_intro fun A hAc f => ?_)
  obtain ⟨i, H, hH, h1⟩ := hA' A hAc fun s => e (f s)
  -- `H` has a subset with `r` elements, so `i` is in the range of `e`
  obtain ⟨t, htH, ht⟩ := Cardinal.le_mk_iff_exists_subset.1 (hH ▸ hr i : (r : Cardinal.{u}) ≤ #H)
  obtain ⟨s, rfl, hs⟩ := Cardinal.mk_set_eq_nat_iff_finset.1 ht
  obtain rfl := h1 s hs htH
  exact ⟨f s, H, hH ▸ h (f s), fun s' hs' hsH => he (h1 s' hs' hsH)⟩

namespace PT1

/-! ### Ramsey's theorem -/

section Ramsey

variable {A F : Type u} [Finite F]

/-- A map to a finite type is constant on a set of the ultrafilter. -/
theorem exists_eventually_eq (U : Ultrafilter A) (g : A → F) : ∃ c, ∀ᶠ x in U, g x = c := by
  obtain ⟨c, hc⟩ := (U.map g).eq_pure_of_finite
  refine ⟨c, ?_⟩
  have h : ({c} : Set F) ∈ U.map g := by rw [hc]; exact Ultrafilter.mem_pure.2 rfl
  exact h

open Classical in
/-- `lim U f k s` is the colour of `s ∪ {x_1, …, x_k}` for `U`-almost all `x_1`, for `U`-almost all `x_2`, … -/
noncomputable def lim (U : Ultrafilter A) (f : Finset A → F) : ℕ → Finset A → F
  | 0 => f
  | k + 1 => fun s => (exists_eventually_eq U fun x => lim U f k (insert x s)).choose

open Classical in
theorem lim_spec (U : Ultrafilter A) (f : Finset A → F) (k : ℕ) (s : Finset A) :
    ∀ᶠ x in U, lim U f k (insert x s) = lim U f (k + 1) s :=
  (exists_eventually_eq U fun x => lim U f k (insert x s)).choose_spec

/-- All subsets of `S` with at most `r` elements have the same limit colour. -/
def RGood (U : Ultrafilter A) (f : Finset A → F) (r : ℕ) (S : Set A) : Prop :=
  ∀ s : Finset A, ↑s ⊆ S → ∀ k, s.card + k = r → lim U f k s = lim U f r ∅

theorem rGood_empty (U : Ultrafilter A) (f : Finset A → F) (r : ℕ) : RGood U f r ∅ := by
  intro s hs k hk
  obtain rfl : s = ∅ := by simpa using hs
  obtain rfl : k = r := by simpa using hk
  rfl

theorem rGood_finiteCharacter (U : Ultrafilter A) (f : Finset A → F) (r : ℕ) :
    Order.IsOfFiniteCharacter {S | RGood U f r S} := by
  intro S
  constructor
  · intro h T hT _ s hs k hk
    exact h s (hs.trans hT) k hk
  · intro h s hs k hk
    exact h ↑s hs s.finite_toSet s subset_rfl k hk

/-- A finite good set can be extended by one point. -/
theorem rGood_extend [Infinite A] {f : Finset A → F} {r : ℕ} {S : Set A}
    (hS : RGood (Filter.hyperfilter A) f r S) (hf : S.Finite) :
    ∃ x ∉ S, RGood (Filter.hyperfilter A) f r (insert x S) := by
  classical
  have h1 : ∀ᶠ x in Filter.hyperfilter A, x ∉ S := hf.compl_mem_hyperfilter
  have h2 : ∀ᶠ x in Filter.hyperfilter A, ∀ s ∈ hf.toFinset.powerset,
      lim (Filter.hyperfilter A) f (r - s.card - 1) (insert x s) =
        lim (Filter.hyperfilter A) f (r - s.card - 1 + 1) s :=
    (Filter.eventually_all_finset _).2 fun s _ => by
      convert lim_spec (Filter.hyperfilter A) f (r - s.card - 1) s
  obtain ⟨x, hx, hx2⟩ := (h1.and h2).exists
  refine ⟨x, hx, fun s hs k hk => ?_⟩
  by_cases hxs : x ∈ s
  · have e1 : insert x (s.erase x) = s := Finset.insert_erase hxs
    have e2 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hxs
    have e3 : ↑(s.erase x) ⊆ S := by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_erase] at hy
      exact (hs hy.2).resolve_left hy.1
    have h3 := hx2 (s.erase x) (Finset.mem_powerset.2 fun y hy => hf.mem_toFinset.2 (e3 hy))
    have e4 : r - (s.erase x).card - 1 = k := by omega
    rw [e4, e1] at h3
    rw [h3]
    exact hS _ e3 (k + 1) (by omega)
  · exact hS s (fun y hy => (hs hy).resolve_left (by rintro rfl; exact hxs hy)) k hk

end Ramsey

end PT1

/-- The infinite Ramsey theorem. -/
theorem ramsey (r : ℕ) {F : Type u} [Nonempty F] (hF : #F < ℵ₀) : Arrow (ℵ₀ : Cardinal.{u}) r fun _ : F => ℵ₀ := by
  have : Finite F := Cardinal.lt_aleph0_iff_finite.1 hF
  refine PT1.arrow_intro fun A hA f => ?_
  have : Infinite A := Cardinal.infinite_iff.2 hA.ge
  obtain ⟨S, -, hS⟩ := (PT1.rGood_finiteCharacter (Filter.hyperfilter A) f r).exists_maximal
    (PT1.rGood_empty _ f r)
  have hSi : S.Infinite := fun hf => by
    obtain ⟨x, hx, h⟩ := PT1.rGood_extend hS.1 hf
    exact hx (hS.2 h (subset_insert x S) (mem_insert x S))
  exact ⟨_, S, Cardinal.infinite_iff.1 hSi.to_subtype, fun s hs hsS => hS.1 s hsS 0 hs⟩

namespace PT1

/-! ### The Erdős–Dushnik–Miller theorem for graphs -/

section Graph

variable {A : Type u} (G : SimpleGraph A)

/-- A maximal independent set. -/
theorem exists_maximal_isIndepSet :
    ∃ S : Set A, G.IsIndepSet S ∧ ∀ x ∉ S, ∃ y ∈ S, G.Adj y x := by
  obtain ⟨S, hS⟩ := zorn_subset {S : Set A | G.IsIndepSet S} fun c hc hch =>
    ⟨⋃₀ c, (Set.pairwise_sUnion hch.directedOn).2 hc, fun s hs => subset_sUnion_of_mem hs⟩
  refine ⟨S, hS.1, fun x hx => ?_⟩
  by_contra! h
  refine hx (hS.2 (y := insert x S) ?_ (subset_insert x S) (mem_insert x S))
  rintro a (rfl | ha) b (rfl | hb) hab
  · exact absurd rfl hab
  · exact fun h' => h b hb h'.symm
  · exact h a ha
  · exact hS.1 ha hb hab

/-- Regular case, if all degrees are small. -/
theorem exists_isIndepSet_of_regular (hA : (#A).IsRegular) (hd : ∀ x, #(G.neighborSet x) < #A) :
    ∃ S : Set A, G.IsIndepSet S ∧ #S = #A := by
  obtain ⟨S, hS, h⟩ := exists_maximal_isIndepSet G
  refine ⟨S, hS, (mk_set_le S).antisymm (not_lt.1 fun hlt => ?_)⟩
  have h1 : #(⋃ y ∈ S, G.neighborSet y) < #A :=
    (card_biUnion_lt_iff_forall_of_isRegular hA hlt).2 fun y _ => hd y
  have h2 : (univ : Set A) ⊆ S ∪ ⋃ y ∈ S, G.neighborSet y := by
    intro x _
    by_cases hx : x ∈ S
    · exact Or.inl hx
    · obtain ⟨y, hy, hyx⟩ := h x hx
      exact Or.inr (mem_biUnion hy hyx)
  have h3 := (mk_le_mk_of_subset h2).trans (mk_union_le _ _)
  rw [mk_univ] at h3
  exact h3.not_gt (add_lt_of_lt hA.aleph0_le hlt h1)

/-- If there is no infinite clique, then all degrees are small in some large set. -/
theorem exists_small_degrees (hc : ∀ S : Set A, G.IsClique S → S.Finite) :
    ∃ X : Set A, #X = #A ∧ ∀ x ∈ X, #(G.neighborSet x ∩ X : Set A) < #A := by
  by_contra! hcon
  have hstep : ∀ X : {X : Set A // #X = #A},
      ∃ x ∈ X.1, #(G.neighborSet x ∩ X.1 : Set A) = #A := by
    intro X
    obtain ⟨x, hx, h⟩ := hcon X.1 X.2
    exact ⟨x, hx, (mk_set_le _).antisymm h⟩
  choose p hp hp' using hstep
  let Y : ℕ → {X : Set A // #X = #A} := fun n =>
    Nat.rec ⟨univ, mk_univ⟩ (fun _ X => ⟨G.neighborSet (p X) ∩ X.1, hp' X⟩) n
  have hY : ∀ n, (Y (n + 1)).1 = G.neighborSet (p (Y n)) ∩ (Y n).1 := fun n => rfl
  have hanti : Antitone fun n => (Y n).1 :=
    antitone_nat_of_succ_le fun n => by rw [hY]; exact inter_subset_right
  have hadj : ∀ m n, m < n → G.Adj (p (Y m)) (p (Y n)) := fun m n hmn => by
    have h1 : p (Y n) ∈ (Y (m + 1)).1 := hanti (Nat.succ_le_of_lt hmn) (hp (Y n))
    rw [hY] at h1
    exact h1.1
  have hinj : Function.Injective fun n => p (Y n) := by
    intro m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hadj m n h).ne hmn
    · exact (hadj n m h).ne hmn.symm
  refine Set.infinite_range_of_injective hinj (hc _ ?_)
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
  rcases lt_trichotomy m n with h | h | h
  · exact hadj m n h
  · exact absurd (by rw [h]) hne
  · exact (hadj n m h).symm

/-! Passing to the induced graph on a subset. -/

theorem mk_neighborSet_induce (X : Set A) (x : X) :
    #((G.induce X).neighborSet x) = #(G.neighborSet x.1 ∩ X : Set A) := by
  rw [← mk_image_eq (s := (G.induce X).neighborSet x) Subtype.val_injective]
  congr 2
  ext y
  simp [and_comm]

variable {G} in
theorem isIndepSet_image {X : Set A} {S : Set X} (hS : (G.induce X).IsIndepSet S) :
    G.IsIndepSet (Subtype.val '' S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  exact hS ha hb fun h => hab (congrArg _ h)

variable {G} in
theorem finite_of_isClique_induce (hc : ∀ S : Set A, G.IsClique S → S.Finite) (X : Set A)
    (S : Set X) (hS : (G.induce X).IsClique S) : S.Finite :=
  (Set.finite_image_iff Subtype.val_injective.injOn).1
    (hc _ (SimpleGraph.isClique_induce_iff.1 hS))

/-- The regular case. -/
theorem edm_regular (hA : (#A).IsRegular) (hc : ∀ S : Set A, G.IsClique S → S.Finite) :
    ∃ S : Set A, G.IsIndepSet S ∧ #S = #A := by
  obtain ⟨X, hX, hd⟩ := exists_small_degrees G hc
  obtain ⟨S, hS, hcard⟩ := exists_isIndepSet_of_regular (G.induce X) (by rwa [hX]) fun x => by
    rw [mk_neighborSet_induce, hX]; exact hd x.1 x.2
  exact ⟨_, isIndepSet_image hS, by rw [mk_image_eq Subtype.val_injective, hcard, hX]⟩

/-- The regular case, for the subsets of a larger set. -/
theorem exists_isIndepSet_subset (hc : ∀ S : Set A, G.IsClique S → S.Finite) {Y : Set A}
    (hY : (#Y).IsRegular) : ∃ S ⊆ Y, G.IsIndepSet S ∧ #S = #Y := by
  obtain ⟨S, hS, hcard⟩ := edm_regular (G.induce Y) hY (finite_of_isClique_induce hc Y)
  exact ⟨_, Subtype.coe_image_subset Y S, isIndepSet_image hS,
    by rw [mk_image_eq Subtype.val_injective, hcard]⟩

/-- There are `cof lam` cardinals below `lam` that are cofinal in `lam`. -/
theorem exists_cofinal_family (lam : Cardinal.{u}) : ∃ (ι : Type u) (c : ι → Cardinal.{u}),
    #ι = lam.ord.cof ∧ (∀ i, c i < lam) ∧ ∀ a < lam, ∃ i, a ≤ c i := by
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq lam.ord.ToType
  refine ⟨s, fun i => #(Iio i.1), by rw [hcard, Ordinal.cof_toType],
    fun i => by simpa using Cardinal.mk_Iio_lt i.1, fun a ha => ?_⟩
  obtain ⟨x, hx⟩ := Ordinal.typein_surj (α := lam.ord.ToType) (· < ·) (o := a.ord) (by simpa using ha)
  obtain ⟨y, hy, hxy⟩ := hs x
  refine ⟨⟨y, hy⟩, ?_⟩
  calc a = (Ordinal.typein (α := lam.ord.ToType) (· < ·) x).card := by rw [hx, card_ord]
    _ = #(Iio x) := rfl
    _ ≤ #(Iio y) := mk_le_mk_of_subset (Iio_subset_Iio hxy)

/-- Singular case: there are independent sets of any size below `#A` with bounded degrees. -/
theorem exists_large_bounded (h0 : ℵ₀ < #A) (hcof : (#A).ord.cof < #A)
    (hc : ∀ S : Set A, G.IsClique S → S.Finite) (hd : ∀ x, #(G.neighborSet x) < #A)
    {μ : Cardinal.{u}} (hμ : μ < #A) :
    ∃ σ < #A, ∃ Y : Set A, G.IsIndepSet Y ∧ μ < #Y ∧ ∀ y ∈ Y, #(G.neighborSet y) ≤ σ := by
  obtain ⟨μ', h1, h2, h3, h4⟩ : ∃ μ' < #A, μ ≤ μ' ∧ ℵ₀ ≤ μ' ∧ (#A).ord.cof ≤ μ' :=
    ⟨max (max μ ℵ₀) (#A).ord.cof, max_lt (max_lt hμ h0) hcof,
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  have hreg := isRegular_succ h3
  obtain ⟨Y₀, hY₀⟩ := le_mk_iff_exists_set.1 (Order.succ_le_of_lt h1)
  obtain ⟨Y₁, -, hY₁, hcard⟩ := exists_isIndepSet_subset G hc (Y := Y₀) (by rwa [hY₀])
  obtain ⟨ι, c, hι, hc1, hc2⟩ := exists_cofinal_family #A
  choose g hg using fun y : Y₁ => hc2 _ (hd y.1)
  obtain ⟨i, hi⟩ := infinite_pigeonhole_card g (Order.succ μ') (by rw [hcard, hY₀])
    hreg.aleph0_le (by rw [hreg.cof_ord, hι]; exact Order.lt_succ_of_le h4)
  refine ⟨c i, hc1 i, Subtype.val '' (g ⁻¹' {i}), hY₁.mono (Subtype.coe_image_subset _ _), ?_, ?_⟩
  · rw [mk_image_eq Subtype.val_injective]
    exact (h2.trans_lt (Order.lt_succ _)).trans_le hi
  · rintro _ ⟨y, hy, rfl⟩
    have : g y = i := hy
    exact this ▸ hg y

/-- Singular case: a small independent set with bounded degrees has a large extension of the same kind. -/
theorem exists_extension (h0 : ℵ₀ < #A) (hcof : (#A).ord.cof < #A)
    (hc : ∀ S : Set A, G.IsClique S → S.Finite) (hd : ∀ x, #(G.neighborSet x) < #A)
    {S : Set A} (hS : G.IsIndepSet S) (hSlt : #S < #A) {σ : Cardinal.{u}} (hσ : σ < #A)
    (hSσ : ∀ x ∈ S, #(G.neighborSet x) ≤ σ) {μ : Cardinal.{u}} (hμ : μ < #A) :
    ∃ T, S ⊆ T ∧ G.IsIndepSet T ∧ μ < #T ∧ ∃ σ' < #A, ∀ x ∈ T, #(G.neighborSet x) ≤ σ' := by
  obtain ⟨μ', h1, h2, h3, h4, h5⟩ : ∃ μ' < #A, μ ≤ μ' ∧ ℵ₀ ≤ μ' ∧ #S ≤ μ' ∧ σ ≤ μ' :=
    ⟨max (max μ ℵ₀) (max #S σ), max_lt (max_lt hμ h0) (max_lt hSlt hσ),
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨σ', hσ', Y, hY, hYcard, hYσ⟩ := exists_large_bounded G h0 hcof hc hd h1
  -- remove the neighbours of `S` from `Y`
  let R : Set A := ⋃ s ∈ S, G.neighborSet s
  have hR : #R ≤ μ' :=
    calc #R ≤ #S * ⨆ s : S, #(G.neighborSet s.1) := mk_biUnion_le _ _
      _ ≤ μ' * μ' := mul_le_mul' h4 (ciSup_le' fun s => (hSσ s.1 s.2).trans h5)
      _ = μ' := mul_eq_self h3
  have hYR : μ' < #(Y \ R : Set A) := by
    by_contra! h
    refine hYcard.not_ge ?_
    calc #Y ≤ #((Y \ R) ∪ R : Set A) := mk_le_mk_of_subset (by rw [sdiff_union_self]; exact subset_union_left)
      _ ≤ #(Y \ R : Set A) + #R := mk_union_le _ _
      _ ≤ μ' + μ' := add_le_add h hR
      _ = μ' := add_eq_self h3
  refine ⟨S ∪ (Y \ R), subset_union_left, ?_, ?_, max σ σ', max_lt hσ hσ', ?_⟩
  · refine Set.pairwise_union.2 ⟨hS, hY.mono sdiff_subset, fun a ha b hb _ => ?_⟩
    have hab : ¬ G.Adj a b := fun h => hb.2 (mem_biUnion ha h)
    exact ⟨hab, fun h => hab h.symm⟩
  · exact (h2.trans_lt hYR).trans_le (mk_le_mk_of_subset subset_union_right)
  · rintro x (hx | hx)
    · exact (hSσ x hx).trans (le_max_left _ _)
    · exact (hYσ x hx.1).trans (le_max_right _ _)

/-- The singular case, if all degrees are small. Zorn's lemma is applied to the independent sets with bounded degrees;
`T` is above `S` if `S ⊆ T` and `T` is larger than `S`, and at least as large as all degrees of the points of `S`. -/
theorem exists_isIndepSet_of_singular (h0 : ℵ₀ < #A) (hcof : (#A).ord.cof < #A)
    (hc : ∀ S : Set A, G.IsClique S → S.Finite) (hd : ∀ x, #(G.neighborSet x) < #A) :
    ∃ S : Set A, G.IsIndepSet S ∧ #S = #A := by
  by_contra! hno
  have hlt : ∀ S : Set A, G.IsIndepSet S → #S < #A := fun S hS =>
    lt_of_le_of_ne (mk_set_le S) (hno S hS)
  let P := {S : Set A // G.IsIndepSet S ∧ ∃ σ < #A, ∀ x ∈ S, #(G.neighborSet x) ≤ σ}
  let r : P → P → Prop := fun S T =>
    S = T ∨ (S.1 ⊆ T.1 ∧ #S.1 < #T.1 ∧ ∀ x ∈ S.1, #(G.neighborSet x) ≤ #T.1)
  obtain ⟨m, hm⟩ : ∃ m, ∀ a, r m a → r a m := by
    refine exists_maximal_of_chains_bounded (fun c hch => ?_) ?_
    · by_cases hmax : ∃ m ∈ c, ∀ a ∈ c, r a m
      · obtain ⟨m, _, hm⟩ := hmax
        exact ⟨m, hm⟩
      push Not at hmax
      -- there is no last element, so the union is an upper bound
      have hnext : ∀ m ∈ c, ∃ a ∈ c, m.1 ⊆ a.1 ∧ #m.1 < #a.1 ∧
          ∀ x ∈ m.1, #(G.neighborSet x) ≤ #a.1 := by
        intro m hmc
        obtain ⟨a, hac, ha⟩ := hmax m hmc
        have hne : a ≠ m := fun h => ha (Or.inl h)
        rcases hch hac hmc hne with h | h | h
        · exact absurd h ha
        · exact absurd h.symm hne
        · exact ⟨a, hac, h⟩
      let U : Set A := ⋃₀ (Subtype.val '' c)
      have hsub : ∀ m ∈ c, m.1 ⊆ U := fun m hm => subset_sUnion_of_mem ⟨m, hm, rfl⟩
      have hU : G.IsIndepSet U := by
        refine (Set.pairwise_sUnion ?_).2 ?_
        · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          by_cases hab : a = b
          · exact ⟨a.1, ⟨a, ha, rfl⟩, subset_rfl, by rw [hab]⟩
          rcases hch ha hb hab with (h | h) | (h | h)
          · exact absurd h hab
          · exact ⟨b.1, ⟨b, hb, rfl⟩, h.1, subset_rfl⟩
          · exact absurd h.symm hab
          · exact ⟨a.1, ⟨a, ha, rfl⟩, subset_rfl, h.1⟩
        · rintro _ ⟨a, _, rfl⟩
          exact a.2.1
      refine ⟨⟨U, hU, #U, hlt U hU, ?_⟩, fun m hm => ?_⟩
      · rintro x ⟨_, ⟨m, hm, rfl⟩, hx⟩
        obtain ⟨a, ha, -, -, h3⟩ := hnext m hm
        exact (h3 x hx).trans (mk_le_mk_of_subset (hsub a ha))
      · obtain ⟨a, ha, -, h2, h3⟩ := hnext m hm
        have h4 := mk_le_mk_of_subset (hsub a ha)
        exact Or.inr ⟨hsub m hm, h2.trans_le h4, fun x hx => (h3 x hx).trans h4⟩
    · rintro a b c (rfl | ⟨h1, h2, h3⟩) hbc
      · exact hbc
      · rcases hbc with rfl | ⟨h4, h5, -⟩
        · exact Or.inr ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h1.trans h4, h2.trans h5, fun x hx => (h3 x hx).trans h5.le⟩
  obtain ⟨σ, hσ, hmσ⟩ := m.2.2
  obtain ⟨T, hmT, hT, hcard, hTσ⟩ := exists_extension G h0 hcof hc hd m.2.1 (hlt _ m.2.1) hσ hmσ
    (max_lt (hlt _ m.2.1) hσ)
  have h1 : #m.1 < #T := (le_max_left _ _).trans_lt hcard
  rcases hm ⟨T, hT, hTσ⟩ (Or.inr ⟨hmT, h1, fun x hx =>
    (hmσ x hx).trans ((le_max_right _ _).trans hcard.le)⟩) with h | h
  · rw [← h] at h1
    exact h1.false
  · exact h1.not_gt h.2.1

/-- The Erdős–Dushnik–Miller theorem: an infinite graph has an infinite clique, or an independent set that is as large as the graph. -/
theorem edm_graph (hA : ℵ₀ ≤ #A) (hc : ∀ S : Set A, G.IsClique S → S.Finite) :
    ∃ S : Set A, G.IsIndepSet S ∧ #S = #A := by
  by_cases hreg : (#A).IsRegular
  · exact edm_regular G hreg hc
  have hcof : (#A).ord.cof < #A := not_le.1 fun h => hreg ⟨hA, h⟩
  have h0 : ℵ₀ < #A := lt_of_le_of_ne hA fun h => hreg (h ▸ isRegular_aleph0)
  obtain ⟨X, hX, hd⟩ := exists_small_degrees G hc
  obtain ⟨S, hS, hcard⟩ := exists_isIndepSet_of_singular (G.induce X) (by rwa [hX]) (by rwa [hX])
    (finite_of_isClique_induce hc X) fun x => by
      rw [mk_neighborSet_induce, hX]; exact hd x.1 x.2
  exact ⟨_, isIndepSet_image hS, by rw [mk_image_eq Subtype.val_injective, hcard, hX]⟩

end Graph

/-- The Erdős–Dushnik–Miller theorem for a colouring of the pairs: the colour `none` against all other colours. -/
theorem edm_coloring {A C : Type u} (hA : ℵ₀ ≤ #A) (f : Finset A → Option C) :
    (∃ S : Set A, #S = #A ∧ ∀ s : Finset A, s.card = 2 → ↑s ⊆ S → f s = none) ∨
      ∃ S : Set A, S.Infinite ∧ ∀ s : Finset A, s.card = 2 → ↑s ⊆ S → f s ≠ none := by
  classical
  let G : SimpleGraph A :=
    { Adj := fun a b => a ≠ b ∧ f {a, b} ≠ none
      symm := ⟨fun a b h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  by_cases hc : ∀ S : Set A, G.IsClique S → S.Finite
  · obtain ⟨S, hS, hcard⟩ := edm_graph G hA hc
    refine Or.inl ⟨S, hcard, fun s hs hsS => ?_⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs
    by_contra hne
    exact hS (hsS (by simp)) (hsS (by simp)) hab ⟨hab, hne⟩
  · push Not at hc
    obtain ⟨S, hS, hinf⟩ := hc
    refine Or.inr ⟨S, hinf, fun s hs hsS => ?_⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs
    exact (hS (hsS (by simp)) (hsS (by simp)) hab).2

end PT1

/-- The Erdős–Dushnik–Miller theorem, for all infinite cardinals. -/
theorem erdos_dushnik_miller {lam : Cardinal.{u}} (h : ℵ₀ ≤ lam) {J : Type u} (hJ : #J = 1) :
    Arrow lam 2 (tg (J := J) lam ℵ₀) := by
  refine PT1.arrow_intro fun A hA f => ?_
  rcases PT1.edm_coloring (h.trans hA.ge) f with ⟨S, hS, h1⟩ | ⟨S, hS, h1⟩
  · exact ⟨none, S, (hS.trans hA).ge, h1⟩
  · obtain ⟨_, ⟨j⟩⟩ := Cardinal.eq_one_iff_unique.1 hJ
    refine ⟨some j, S, Cardinal.infinite_iff.1 hS.to_subtype, fun s hs hsS => ?_⟩
    obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 (h1 s hs hsS)
    rw [hj', Subsingleton.elim j' j]

namespace PT1

/-! ### End-homogeneous sequences of length `τ`

This is the argument with canonical sequences of `Erdos1167/ErdosRado.lean`, with the bound that is needed here:
the sequences have length `τ`, and `2 ^ σ ≤ τ` for all `σ < τ`. -/

section Canonical

variable {W C T : Type u} [DecidableEq W]

/-- A point outside the range of `e` that has the type `p` over `e`, if there is one. -/
noncomputable def next [Nonempty W] {ι : Type u} (f : Finset W → C) (e : ι → W) (p : Finset ι → C) : W :=
  Classical.epsilon fun z => (∀ i, e i ≠ z) ∧ ∀ s : Finset ι, f (insert z (s.image e)) = p s

variable [LinearOrder T] [WellFoundedLT T]

/-- The canonical sequence of `x`. The next point depends only on the earlier points and on the type of `x` over them. -/
noncomputable def canon [Nonempty W] (f : Finset W → C) (x : W) : T → W :=
  WellFoundedLT.fix fun ξ ih => next f (fun η : Iio ξ => ih η.1 η.2)
    fun s => f (insert x (s.image fun η : Iio ξ => ih η.1 η.2))

theorem canon_eq [Nonempty W] (f : Finset W → C) (x : W) (ξ : T) :
    canon f x ξ = next f (fun η : Iio ξ => canon f x η.1)
      fun s => f (insert x (s.image fun η : Iio ξ => canon f x η.1)) :=
  WellFoundedLT.fix_eq _ ξ

/-- As long as `x` has not occurred, its canonical sequence is one-to-one and end-homogeneous. -/
theorem canon_spec [Nonempty W] (f : Finset W → C) {x : W} (ξ : T) (hx : ∀ η < ξ, canon f x η ≠ x) :
    (∀ η < ξ, canon f x η ≠ canon f x ξ) ∧ ∀ s : Finset T, (∀ η ∈ s, η < ξ) →
      f (insert (canon f x ξ) (s.image (canon f x))) = f (insert x (s.image (canon f x))) := by
  have key := Classical.epsilon_spec (p := fun z : W =>
    (∀ i : Iio ξ, canon f x i.1 ≠ z) ∧ ∀ s : Finset (Iio ξ),
      f (insert z (s.image fun η : Iio ξ => canon f x η.1)) =
        f (insert x (s.image fun η : Iio ξ => canon f x η.1)))
    ⟨x, fun i => hx i.1 i.2, fun s => rfl⟩
  have e := canon_eq f x ξ
  unfold next at e
  rw [← e] at key
  refine ⟨fun η hη => key.1 ⟨η, hη⟩, fun s hs => ?_⟩
  have hs' : (s.subtype (· ∈ Iio ξ)).image (fun η : Iio ξ => canon f x η.1) = s.image (canon f x) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_subtype]
    constructor
    · rintro ⟨⟨η, hη⟩, hmem, rfl⟩
      exact ⟨η, hmem, rfl⟩
    · rintro ⟨η, hmem, rfl⟩
      exact ⟨⟨η, hs η hmem⟩, hmem, rfl⟩
  rw [← hs']
  exact key.2 _

/-- The canonical sequence up to `ξ` is determined by the type of `x` over the points before `ξ`. -/
theorem canon_congr [Nonempty W] (f : Finset W → C) {x y : W} (ξ : T)
    (h : ∀ s : Finset (Iio ξ), f (insert x (s.image fun η => canon f x η.1)) =
      f (insert y (s.image fun η => canon f y η.1))) (η : T) (hη : η ≤ ξ) :
    canon f x η = canon f y η := by
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    have hprev : (fun ζ : Iio η => canon f x ζ.1) = fun ζ : Iio η => canon f y ζ.1 :=
      funext fun ζ => ih ζ.1 ζ.2 ((le_of_lt ζ.2).trans hη)
    have htype : (fun s : Finset (Iio η) => f (insert x (s.image fun ζ : Iio η => canon f x ζ.1))) =
        fun s : Finset (Iio η) => f (insert y (s.image fun ζ : Iio η => canon f y ζ.1)) := by
      funext s
      have := h (s.image fun ζ => ⟨ζ.1, lt_of_lt_of_le ζ.2 hη⟩)
      simpa only [Finset.image_image, Function.comp_def] using this
    rw [canon_eq f x η, canon_eq f y η, htype, hprev]

/-- If every point occurs in its canonical sequence, there are at most `τ` points. -/
theorem mk_le_of_forall_occurs [Nonempty W] {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (hT : #T ≤ τ)
    (hTC : ∀ ξ : T, #(Finset (Iio ξ) → C) ≤ τ) (f : Finset W → C)
    (h : ∀ x : W, ∃ ξ : T, canon f x ξ = x) : #W ≤ τ := by
  choose r hr using h
  let tp : ∀ ξ : T, W → Finset (Iio ξ) → C := fun ξ x s =>
    f (insert x (s.image fun η : Iio ξ => canon f x η.1))
  let code : W → Σ ξ : T, (Finset (Iio ξ) → C) := fun x => ⟨r x, tp (r x) x⟩
  have hinj : Function.Injective code := by
    intro x y hxy
    have h1 : r x = r y := congrArg Sigma.fst hxy
    have h2 : (⟨r x, tp (r x) x⟩ : Σ ξ : T, (Finset (Iio ξ) → C)) = ⟨r y, tp (r y) y⟩ := hxy
    rw [← h1] at h2
    have h3 : tp (r x) x = tp (r x) y := sigma_mk_injective h2
    calc x = canon f x (r x) := (hr x).symm
      _ = canon f y (r x) := canon_congr f (r x) (fun s => congrFun h3 s) (r x) le_rfl
      _ = canon f y (r y) := by rw [h1]
      _ = y := hr y
  calc #W ≤ #(Σ ξ : T, (Finset (Iio ξ) → C)) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.sum fun ξ : T => #(Finset (Iio ξ) → C) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum fun _ : T => τ := Cardinal.sum_le_sum _ _ hTC
    _ = #T * τ := Cardinal.sum_const' _ _
    _ ≤ τ * τ := by gcongr
    _ = τ := Cardinal.mul_eq_self hτ

omit [WellFoundedLT T] in
/-- A homogeneous set for the colouring `s ↦ f (insert x (e '' s))` of the sets with `n + 1` elements
gives a homogeneous set for the colouring `f` of the sets with `n + 2` elements. -/
theorem homogeneous_image {f : Finset W → C} {x : W} {e : T → W} (he : Function.Injective e)
    (hhom : ∀ ξ, ∀ s : Finset T, (∀ η ∈ s, η < ξ) →
      f (insert (e ξ) (s.image e)) = f (insert x (s.image e)))
    {n : ℕ} {H : Set T} {c : C}
    (hc : ∀ s : Finset T, s.card = n + 1 → ↑s ⊆ H → f (insert x (s.image e)) = c)
    (s : Finset W) (hcard : s.card = n + 2) (hs : ↑s ⊆ e '' H) : f s = c := by
  obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
  rw [Finset.card_image_of_injective _ he] at hcard
  have hne : t.Nonempty := Finset.card_pos.1 (by omega)
  have hmem := t.max'_mem hne
  have h1 : t.image e = insert (e (t.max' hne)) ((t.erase (t.max' hne)).image e) := by
    rw [← Finset.image_insert, Finset.insert_erase hmem]
  rw [h1, hhom _ _ fun η hη => Finset.lt_max'_of_mem_erase_max' _ _ hη]
  refine hc _ ?_ fun η hη => ht (Finset.mem_of_mem_erase hη)
  rw [Finset.card_erase_of_mem hmem, hcard]
  rfl

end Canonical

theorem power_le_of_lt {τ a b : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (h2 : ∀ σ < τ, 2 ^ σ ≤ τ) (ha : a < τ)
    (hb : b < τ) : a ^ b ≤ τ := by
  rcases lt_or_ge (max a b) ℵ₀ with h | h
  · exact (power_lt_aleph0 ((le_max_left _ _).trans_lt h) ((le_max_right _ _).trans_lt h)).le.trans hτ
  · calc a ^ b ≤ max a b ^ b := power_le_power_right (le_max_left _ _)
      _ ≤ max a b ^ max a b := power_le_power_left (aleph0_pos.trans_le h).ne' (le_max_right _ _)
      _ = 2 ^ max a b := power_self_eq h
      _ ≤ τ := h2 _ (max_lt ha hb)

/-- An end-homogeneous sequence of length `τ` in a set of size `> τ`. -/
theorem exists_endHomogeneous {W C : Type u} [DecidableEq W] {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ)
    (h2 : ∀ σ < τ, 2 ^ σ ≤ τ) (hC : #C < τ) (hW : τ < #W) (f : Finset W → C) :
    ∃ (x : W) (e : τ.ord.ToType → W), Function.Injective e ∧
      ∀ ξ, ∀ s : Finset τ.ord.ToType, (∀ η ∈ s, η < ξ) →
        f (insert (e ξ) (s.image e)) = f (insert x (s.image e)) := by
  have : Nonempty W := Cardinal.mk_ne_zero_iff.1 (ne_bot_of_gt hW)
  have hTC : ∀ ξ : τ.ord.ToType, #(Finset (Iio ξ) → C) ≤ τ := fun ξ => by
    have h1 : #(Iio ξ) < τ := by simpa using Cardinal.mk_Iio_lt ξ
    have h3 : #(Finset (Iio ξ)) < τ := by
      rcases finite_or_infinite (Iio ξ) with h | h
      · exact (Cardinal.lt_aleph0_of_finite _).trans_le hτ
      · rwa [Cardinal.mk_finset_of_infinite]
    rw [← Cardinal.power_def]
    exact power_le_of_lt hτ h2 hC h3
  obtain ⟨x, hx⟩ : ∃ x : W, ∀ ξ : τ.ord.ToType, canon f x ξ ≠ x := by
    by_contra! hcon
    exact hW.not_ge (mk_le_of_forall_occurs hτ (Cardinal.mk_ord_toType τ).le hTC f hcon)
  refine ⟨x, canon f x, fun a b hab => ?_, fun ξ => (canon_spec f ξ fun η _ => hx η).2⟩
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab ((canon_spec f b fun η _ => hx η).1 a h)
  · exact h
  · exact absurd hab.symm ((canon_spec f a fun η _ => hx η).1 b h)

end PT1

/-- Lemma 1.1 of Part II of the supplement. -/
theorem ramification {ν τ : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hντ : ν < τ) (h2 : ∀ σ < τ, 2 ^ σ ≤ τ) {Γ : Type u}
    (hΓ : #Γ ≤ ν) (J : Set Γ) (hJ : #J < τ.ord.cof) {A : Type u} (hA : #A = Order.succ τ) (f : Finset A → Γ) :
    ∃ (i : Γ) (H : Set A), (∀ s : Finset A, s.card = 2 → ↑s ⊆ H → f s = i) ∧
      ((i ∈ J ∧ #H = τ) ∨ (i ∉ J ∧ #H = Order.succ ν)) := by
  classical
  have hτ : ℵ₀ ≤ τ := hν.trans hντ.le
  obtain ⟨x, e, he, hh⟩ := PT1.exists_endHomogeneous hτ h2 (hΓ.trans_lt hντ)
    (by rw [hA]; exact Order.lt_succ τ) f
  -- `g ξ` is the colour of `{x, e ξ}`; the set `P i` of all `ξ` with `g ξ = i` is homogeneous
  let g : τ.ord.ToType → Γ := fun ξ => f (insert x (({ξ} : Finset _).image e))
  let P : Γ → Set τ.ord.ToType := fun i => g ⁻¹' {i}
  have hom : ∀ i, ∀ s : Finset A, s.card = 2 → ↑s ⊆ e '' P i → f s = i := fun i s hs hsP =>
    PT1.homogeneous_image he hh (n := 0) (fun t ht htP => by
      obtain ⟨ξ, rfl⟩ := Finset.card_eq_one.1 ht
      exact htP (by simp : ξ ∈ (({ξ} : Finset _) : Set τ.ord.ToType))) s hs hsP
  have key : ∀ i (c : Cardinal.{u}), c ≤ #(P i) → ∃ H : Set A,
      (∀ s : Finset A, s.card = 2 → ↑s ⊆ H → f s = i) ∧ #H = c := fun i c hc => by
    rw [← mk_image_eq (s := P i) he] at hc
    obtain ⟨H, hH, hcard⟩ := le_mk_iff_exists_subset.1 hc
    exact ⟨H, fun s hs hsH => hom i s hs (hsH.trans hH), hcard⟩
  by_cases hbig : ∃ i ∉ J, Order.succ ν ≤ #(P i)
  · obtain ⟨i, hi, hc⟩ := hbig
    obtain ⟨H, hH, hcard⟩ := key i _ hc
    exact ⟨i, H, hH, Or.inr ⟨hi, hcard⟩⟩
  push Not at hbig
  -- few points have a colour outside `J`
  have hT : #τ.ord.ToType = τ := Cardinal.mk_ord_toType τ
  have : Infinite τ.ord.ToType := Cardinal.infinite_iff.2 (hτ.trans hT.ge)
  have h3 : #(⋃ i ∈ Jᶜ, P i) < #τ.ord.ToType := by
    rw [hT]
    refine lt_of_le_of_lt ?_ hντ
    calc #(⋃ i ∈ Jᶜ, P i) ≤ #(Jᶜ : Set Γ) * ⨆ i : (Jᶜ : Set Γ), #(P i.1) := mk_biUnion_le _ _
      _ ≤ ν * ν := mul_le_mul' ((mk_set_le _).trans hΓ)
          (ciSup_le' fun i => Order.lt_succ_iff.1 (hbig i.1 i.2))
      _ = ν := mul_eq_self hν
  obtain ⟨Q, hQ, hQJ⟩ : ∃ Q : Set τ.ord.ToType, #Q = τ ∧ ∀ ξ ∈ Q, g ξ ∈ J :=
    ⟨(⋃ i ∈ Jᶜ, P i)ᶜ, (mk_compl_of_infinite _ h3).trans hT, fun ξ hξ => by
      by_contra h
      exact hξ (mem_biUnion (x := g ξ) h rfl)⟩
  let q : Q → J := fun ξ => ⟨g ξ.1, hQJ ξ.1 ξ.2⟩
  obtain ⟨i, hi⟩ := infinite_pigeonhole_card q τ hQ.ge hτ hJ
  have h6 : τ ≤ #(P i.1) := by
    rw [← mk_image_eq (s := q ⁻¹' {i}) Subtype.val_injective] at hi
    refine hi.trans (mk_le_mk_of_subset ?_)
    rintro _ ⟨ξ, hξ, rfl⟩
    exact congrArg Subtype.val (hξ : q ξ = i)
  obtain ⟨H, hH, hcard⟩ := key i.1 _ h6
  exact ⟨i.1, H, hH, Or.inl ⟨i.2, hcard⟩⟩

/-- The corresponding fact for triples and finitely many colours; see the proof of Proposition 2.2 in Part II of the supplement. -/
theorem arrow_three {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (h2 : ∀ σ < κ, 2 ^ σ ≤ κ) {F : Type u} (hF : #F < ℵ₀) :
    Arrow (Order.succ κ) 3 (tg (J := F) κ ℵ₀) := by
  classical
  refine PT1.arrow_intro fun A hA f => ?_
  have : Finite F := Cardinal.lt_aleph0_iff_finite.1 hF
  obtain ⟨x, e, he, hh⟩ := PT1.exists_endHomogeneous hκ h2
    ((Cardinal.lt_aleph0_of_finite (Option F)).trans_le hκ) (by rw [hA]; exact Order.lt_succ κ) f
  have hT : #κ.ord.ToType = κ := Cardinal.mk_ord_toType κ
  rcases PT1.edm_coloring (hκ.trans hT.ge) fun s => f (insert x (s.image e)) with
    ⟨S, hS, h1⟩ | ⟨S, hS, h1⟩
  · refine ⟨none, e '' S, ?_, PT1.homogeneous_image he hh h1⟩
    rw [mk_image_eq he, hS, hT]
    exact le_rfl
  · -- Ramsey's theorem for the pairs of a countable subset of `S`
    obtain ⟨S₀, hS₀, hcard⟩ := le_mk_iff_exists_subset.1 (Cardinal.infinite_iff.1 hS.to_subtype)
    have : Nonempty F := by
      obtain ⟨t, ht, htc⟩ := hS.exists_subset_card_eq 2
      exact ⟨(Option.ne_none_iff_exists'.1 (h1 t htc ht)).choose⟩
    obtain ⟨i, H, hH, h3⟩ := ramsey 2 hF S₀ hcard fun s =>
      (f (insert x ((s.image Subtype.val).image e))).getD (Classical.arbitrary F)
    refine ⟨some i, e '' (Subtype.val '' H), ?_, PT1.homogeneous_image he hh fun s hs hsH => ?_⟩
    · rw [mk_image_eq he, mk_image_eq Subtype.val_injective, hH]
      exact le_rfl
    · obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hsH
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1
        (h1 _ hs (hsH.trans ((Subtype.coe_image_subset _ _).trans hS₀)))
      have h4 := h3 t (by rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hs) ht
      rw [hj] at h4 ⊢
      exact congrArg some h4

end Erdos1167
