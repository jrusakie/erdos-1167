import Erdos1167.PairTools1
import Erdos1167.PairTools2
import Erdos1167.Pairs

/-!
# The positive side: the case analysis (sections 2 and 4 of Part II of the supplement)

`statement_of_facts`: GCH, the classical facts (K1)–(K7) on stepping up and `HypH` imply the statement of problem 1167.

* exponent `r ≥ 4`: (K1);
* exponent `r = 3`: `step_three` (Proposition 2.2);
* exponent `r = 2`: `step_two` (Theorem 2.1).

`Γ` is the set of colours and `κ a` the target of the colour `a`.
-/

open Cardinal Set
universe u
namespace Erdos1167
namespace Cases

/-! ### Partition relations: restriction, renaming of colours -/

/-- A positive relation gives homogeneous sets inside every large set. -/
theorem exists_on_set {μ : Cardinal.{u}} {r : ℕ} {Γ : Type u} {ν : Γ → Cardinal.{u}} (h : Arrow μ r ν)
    {A : Type u} (S : Set A) (hS : μ ≤ #S) (f : Finset A → Γ) :
    ∃ (i : Γ) (H : Set A), H ⊆ S ∧ #H = ν i ∧ ∀ s : Finset A, s.card = r → ↑s ⊆ H → f s = i := by
  classical
  obtain ⟨B, hBS, hB⟩ := le_mk_iff_exists_subset.1 hS
  obtain ⟨i, H, hH, h1⟩ := h B hB fun s => f (s.map (Function.Embedding.subtype _))
  refine ⟨i, Subtype.val '' H, ?_, ?_, fun s hs hsH => ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact hBS x.2
  · rw [mk_image_eq Subtype.val_injective, hH]
  · have hsB : ∀ x ∈ s, x ∈ B := fun x hx => by
      obtain ⟨y, _, rfl⟩ := hsH hx
      exact y.2
    have hm : (s.subtype (· ∈ B)).map (Function.Embedding.subtype _) = s := Finset.subtype_map_of_mem hsB
    have h2 := h1 (s.subtype (· ∈ B)) (by rw [← hs, ← hm, Finset.card_map, hm]) fun x hx => by
      obtain ⟨y, hy, hyx⟩ := hsH (Finset.mem_subtype.1 hx)
      rwa [← Subtype.ext hyx]
    rwa [hm] at h2

/-- Monotonicity in the cardinal on the left. -/
theorem arrow_mono_left {μ μ' : Cardinal.{u}} {r : ℕ} {Γ : Type u} {ν : Γ → Cardinal.{u}} (h : μ ≤ μ')
    (hA : Arrow μ r ν) : Arrow μ' r ν := by
  intro A hA' f
  obtain ⟨i, H, _, hH, h1⟩ := exists_on_set hA (univ : Set A) (by rwa [mk_univ, hA']) f
  exact ⟨i, H, hH, h1⟩

/-- A set of size at least `r` has a subset with `r` elements. -/
theorem exists_finset {A : Type u} {H : Set A} {r : ℕ} (h : (r : Cardinal.{u}) ≤ #H) :
    ∃ s : Finset A, ↑s ⊆ H ∧ s.card = r := by
  obtain ⟨p, hp, hpc⟩ := le_mk_iff_exists_subset.1 h
  obtain ⟨t, rfl, ht⟩ := mk_set_eq_nat_iff_finset.1 hpc
  exact ⟨t, hp, ht⟩

/-- All sets get the colour `a₀`. -/
theorem not_arrow_const {μ : Cardinal.{u}} {r : ℕ} {Γ : Type u} (a₀ : Γ) {t : Γ → Cardinal.{u}} (h0 : μ < t a₀)
    (ht : ∀ a, (r : Cardinal.{u}) ≤ t a) : ¬ Arrow μ r t := by
  intro hA
  obtain ⟨i, H, hH, h1⟩ := hA μ.out (mk_out μ) fun _ => a₀
  obtain ⟨s, hs, hsc⟩ := exists_finset (hH ▸ ht i : (r : Cardinal.{u}) ≤ #H)
  obtain rfl := h1 s hsc hs
  exact absurd ((mk_set_le H).trans (mk_out μ).le) (not_le.2 (hH ▸ h0))

/-- From the targets `(a, (b)_J)` to targets on `Γ`: `a₁` is the name of the first colour. -/
theorem not_arrow_of_tg {μ : Cardinal.{u}} {r : ℕ} {Γ J : Type u} {ν : Γ → Cardinal.{u}} {a b : Cardinal.{u}} (a₁ : Γ)
    {e : J → Γ} (he : Function.Injective e) (hne : ∀ j, e j ≠ a₁) (ha : a ≤ ν a₁) (hb : ∀ j, b ≤ ν (e j))
    (hr : ∀ i, (r : Cardinal.{u}) ≤ ν i) (h : ¬ Arrow μ r (tg (J := J) a b)) : ¬ Arrow μ r ν := by
  refine not_arrow_of_injective (fun i : Option J => i.elim a₁ e) ?_ ?_ hr h
  · rintro (_ | i) (_ | j) hij
    · rfl
    · exact absurd hij.symm (hne j)
    · exact absurd hij (hne i)
    · exact congrArg some (he hij)
  · rintro (_ | j)
    · exact ha
    · exact hb j

/-- From targets on `Γ` to the targets `(a, (b)_J)`, where `J` consists of the colours different from `a₁`. -/
theorem not_arrow_tg {μ : Cardinal.{u}} {r : ℕ} {Γ : Type u} {ν : Γ → Cardinal.{u}} {a b : Cardinal.{u}} (a₁ : Γ)
    (ha : ν a₁ ≤ a) (hb : ∀ i ≠ a₁, ν i ≤ b) (hra : (r : Cardinal.{u}) ≤ a) (hrb : (r : Cardinal.{u}) ≤ b)
    (h : ¬ Arrow μ r ν) : ¬ Arrow μ r (tg (J := {i // i ≠ a₁}) a b) := by
  classical
  refine not_arrow_of_injective (Equiv.optionSubtypeNe a₁).symm (Equiv.injective _) (fun i => ?_) ?_ h
  · by_cases hi : i = a₁
    · subst hi
      simpa [tg] using ha
    · simpa [tg, Equiv.optionSubtypeNe_symm_of_ne hi] using hb i hi
  · rintro (_ | j)
    · exact hra
    · exact hrb

/-! ### Cardinal arithmetic under GCH -/

theorem isSingular_iff {κ : Cardinal.{u}} : Singular κ ↔ κ.IsSingular :=
  ⟨fun h => ⟨h.1, h.2.ne⟩, fun h => ⟨h.aleph0_le, h.cof_ord_lt⟩⟩

theorem aleph0_lt_of_isSingular {κ : Cardinal.{u}} (h : κ.IsSingular) : ℵ₀ < κ :=
  h.aleph0_le.lt_of_ne fun h1 => not_isSingular_aleph0 (h1 ▸ h)

/-- The cofinality of an infinite cardinal is regular. -/
theorem isRegular_cof_ord {κ : Cardinal.{u}} (h : ℵ₀ ≤ κ) : κ.ord.cof.IsRegular :=
  isRegular_cof (isSuccLimit_ord h)

theorem two_pow_lt_aleph0 {σ : Cardinal.{u}} (h : σ < ℵ₀) : (2 : Cardinal.{u}) ^ σ < ℵ₀ :=
  power_lt_aleph0 (natCast_lt_aleph0 (n := 2)) h

theorem two_pow_le (hG : GCH.{u}) {σ τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (h : σ < τ) : 2 ^ σ ≤ τ := by
  rcases lt_or_ge σ ℵ₀ with h0 | h0
  · exact (two_pow_lt_aleph0 h0).le.trans hτ
  · rw [hG σ h0]
    exact Order.succ_le_of_lt h

/-- Under GCH an uncountable limit cardinal is a strong limit. -/
theorem two_pow_lt (hG : GCH.{u}) {σ τ : Cardinal.{u}} (h0 : ℵ₀ < τ) (hτ : Order.IsSuccLimit τ) (h : σ < τ) :
    2 ^ σ < τ := by
  rcases lt_or_ge σ ℵ₀ with h1 | h1
  · exact (two_pow_lt_aleph0 h1).trans h0
  · rw [hG σ h1]
    exact hτ.succ_lt h

theorem pow_le (hG : GCH.{u}) {ν μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) : ν ^ μ ≤ Order.succ (max ν μ) := by
  have h : ℵ₀ ≤ max ν μ := hμ.trans (le_max_right _ _)
  calc ν ^ μ ≤ max ν μ ^ μ := power_le_power_right (le_max_left _ _)
    _ ≤ max ν μ ^ max ν μ := power_le_power_left (aleph0_pos.trans_le h).ne' (le_max_right _ _)
    _ = 2 ^ max ν μ := power_self_eq h
    _ = Order.succ (max ν μ) := hG _ h

/-- Under GCH, `ν < ν ^ μ` with `μ < ν` implies `cf ν ≤ μ`. -/
theorem cof_le_of_lt_pow (hG : GCH.{u}) {ν μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hν : μ < ν) (h : ν < ν ^ μ) :
    ν.ord.cof ≤ μ := by
  by_contra! hcof
  refine absurd h (not_lt.2 ?_)
  have hν0 : ℵ₀ ≤ ν := hμ.trans hν.le
  -- every function from `μ` to `ν` is bounded
  have h1 : (univ : Set (μ.out → ν.ord.ToType)) ⊆ ⋃ x : ν.ord.ToType, {g | ∀ m, g m ∈ Iio x} := fun g _ => by
    by_contra! hg
    have hc : IsCofinal (range g) := fun x => by
      by_contra! hx
      exact hg (mem_iUnion.2 ⟨x, fun m => hx _ (mem_range_self m)⟩)
    have h2 := (Order.cof_le hc).trans mk_range_le
    rw [Ordinal.cof_toType, mk_out] at h2
    exact absurd h2 (not_le.2 hcof)
  have h2 : ∀ x : ν.ord.ToType, #{g : μ.out → ν.ord.ToType | ∀ m, g m ∈ Iio x} ≤ ν := fun x => by
    have hx : #(Iio x) < ν := by simpa using mk_Iio_lt x (by simp)
    have h3 : #{g : μ.out → ν.ord.ToType | ∀ m, g m ∈ Iio x} = #(Iio x) ^ μ := by
      rw [← mk_out μ, power_def, mk_out μ]
      exact mk_congr (Equiv.subtypePiEquivPi (p := fun (_ : μ.out) (y : ν.ord.ToType) => y ∈ Iio x))
    rw [h3]
    exact (pow_le hG hμ).trans (Order.succ_le_of_lt (max_lt hx hν))
  calc ν ^ μ = #(univ : Set (μ.out → ν.ord.ToType)) := by simp
    _ ≤ #(⋃ x : ν.ord.ToType, {g : μ.out → ν.ord.ToType | ∀ m, g m ∈ Iio x}) := mk_le_mk_of_subset h1
    _ ≤ sum fun x : ν.ord.ToType => #{g : μ.out → ν.ord.ToType | ∀ m, g m ∈ Iio x} := mk_iUnion_le_sum_mk
    _ ≤ sum fun _ : ν.ord.ToType => ν := sum_le_sum _ _ h2
    _ = ν := by rw [sum_const', mk_ord_toType, mul_eq_self hν0]

/-! ### Positive relations -/

/-- Lemma 1.1 as a partition relation: few targets are larger than `ν`. -/
theorem arrow_of_ramification (hG : GCH.{u}) {ν τ : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hντ : ν < τ) {Γ : Type u}
    (hΓ : #Γ ≤ ν) {κ : Γ → Cardinal.{u}} (hκ : ∀ a, κ a ≤ τ) (hJ : #{a | ν < κ a} < τ.ord.cof) :
    Arrow (Order.succ τ) 2 κ := by
  intro A hA f
  obtain ⟨i, H, h1, h2⟩ := ramification hν hντ (fun σ hσ => two_pow_le hG (hν.trans hντ.le) hσ) hΓ
    {a | ν < κ a} hJ hA f
  have h3 : κ i ≤ #H := by
    rcases h2 with ⟨_, h2⟩ | ⟨hi, h2⟩
    · rw [h2]
      exact hκ i
    · rw [h2]
      exact (not_lt.1 hi).trans (Order.le_succ ν)
  obtain ⟨H', hH', hc⟩ := le_mk_iff_exists_subset.1 h3
  exact ⟨i, H', hc, fun s hs hsH => h1 s hs (hsH.trans hH')⟩

/-- (K4), the Erdős–Rado theorem for pairs under GCH: `ν⁺⁺ → (ν⁺)²_ν`. -/
theorem arrow_of_succ_succ_le (hG : GCH.{u}) {lam ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν)
    (hlam : Order.succ (Order.succ ν) ≤ lam) {Γ : Type u} (hΓ : #Γ ≤ ν) {κ : Γ → Cardinal.{u}}
    (hκ : ∀ a, κ a ≤ Order.succ ν) : Arrow lam 2 κ := by
  refine arrow_mono_left hlam fun A hA f => ?_
  obtain ⟨i, H, h1, h2⟩ := ramification hν (Order.lt_succ ν)
    (fun σ hσ => two_pow_le hG (hν.trans (Order.le_succ ν)) hσ) hΓ ∅
    (by rw [(isRegular_succ hν).cof_ord]; simp) hA f
  rcases h2 with ⟨h2, _⟩ | ⟨_, h2⟩
  · exact absurd h2 (notMem_empty i)
  · obtain ⟨H', hH', hc⟩ := le_mk_iff_exists_subset.1 (h2 ▸ hκ i : κ i ≤ #H)
    exact ⟨i, H', hc, fun s hs hsH => h1 s hs (hsH.trans hH')⟩

/-- Cases 2 and 3a of Theorem 2.1 do not occur: `lam` is an uncountable limit cardinal, and the targets are bounded below
`lam`. -/
theorem arrow_of_bounded (hG : GCH.{u}) {lam : Cardinal.{u}} (h0 : ℵ₀ < lam) (hlam : Order.IsSuccLimit lam) {Γ : Type u}
    (hΓ : #Γ < lam) {κ : Γ → Cardinal.{u}} {σ : Cardinal.{u}} (hσ : σ < lam) (hκ : ∀ a, κ a ≤ σ) : Arrow lam 2 κ := by
  have h1 : max ℵ₀ (max #Γ σ) < lam := max_lt h0 (max_lt hΓ hσ)
  refine arrow_of_succ_succ_le hG (ν := max ℵ₀ (max #Γ σ)) (le_max_left _ _) (hlam.succ_lt (hlam.succ_lt h1)).le
    ((le_max_left _ _).trans (le_max_right _ _)) fun a => ?_
  exact (hκ a).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (Order.le_succ _))

/-! ### Choice of colours -/

/-- Different elements of the sets `S j`, `j ∈ J`, if each `S j` has at least `#J` elements. -/
theorem exists_injective_choice {J Γ : Type u} (S : J → Set Γ) (h : ∀ j, #J ≤ #(S j)) :
    ∃ e : J → Γ, Function.Injective e ∧ ∀ j, e j ∈ S j := by
  classical
  obtain ⟨g⟩ : Nonempty (J ≃ (#J).ord.ToType) := Cardinal.eq.1 (by simp)
  have hwf : WellFounded ((· < ·) : (#J).ord.ToType → (#J).ord.ToType → Prop) := wellFounded_lt
  have key : ∀ (w : (#J).ord.ToType) (F : Iio w → Γ), ∃ x ∈ S (g.symm w), ∀ i, F i ≠ x := fun w F => by
    by_contra! hcon
    have h1 : S (g.symm w) ⊆ range F := fun x hx => hcon x hx
    have h2 := ((h (g.symm w)).trans (mk_le_mk_of_subset h1)).trans mk_range_le
    have h3 : #(Iio w) < #J := by simpa using mk_Iio_lt w (by simp)
    exact absurd h2 (not_le.2 h3)
  choose G hG1 hG2 using key
  let a : (#J).ord.ToType → Γ := hwf.fix fun w ih => G w fun i => ih i.1 i.2
  have ha : ∀ w, a w = G w fun i => a i.1 := fun w => hwf.fix_eq _ w
  have hne : ∀ {v w}, v < w → a v ≠ a w := fun {v w} hvw => by
    rw [ha w]
    exact hG2 w (fun i => a i.1) ⟨v, hvw⟩
  refine ⟨fun j => a (g j), fun i j hij => ?_, fun j => ?_⟩
  · rcases lt_trichotomy (g i) (g j) with h1 | h1 | h1
    · exact absurd hij (hne h1)
    · exact g.injective h1
    · exact absurd hij.symm (hne h1)
  · have := hG1 (g j) fun i => a i.1
    rw [← ha, g.symm_apply_apply] at this
    exact this

/-- Infinitely many colours with finite targets: a sequence with weakly increasing targets. -/
theorem exists_monotone_seq {Γ : Type u} {κ : Γ → Cardinal.{u}} {F : Set Γ} (hF : ℵ₀ ≤ #F) :
    ∃ β : ℕ → Γ, Function.Injective β ∧ (∀ n, β n ∈ F) ∧ ∀ m n, m ≤ n → κ (β m) ≤ κ (β n) := by
  have : Infinite F := infinite_iff.2 hF
  obtain ⟨g, hg⟩ := (wellQuasiOrdered_le (α := Cardinal.{u})).exists_monotone_subseq
    fun n => κ (Infinite.natEmbedding F n).1
  exact ⟨fun n => (Infinite.natEmbedding F (g n)).1,
    Subtype.val_injective.comp ((Infinite.natEmbedding F).injective.comp g.injective), fun n => Subtype.property _, hg⟩

/-- We free `m` colours: `β 0, …, β (m - 1)` are not needed. -/
theorem not_arrow_shift {μ : Cardinal.{u}} {r : ℕ} {Γ : Type u} {κ : Γ → Cardinal.{u}}
    (hr : ∀ a, (r : Cardinal.{u}) ≤ κ a) {β : ℕ → Γ} (hβ : Function.Injective β)
    (hm : ∀ m n, m ≤ n → κ (β m) ≤ κ (β n)) (m : ℕ) (h : ¬ Arrow μ r κ) :
    ¬ Arrow μ r fun a : {a // ∀ n < m, a ≠ β n} => κ a.1 := by
  classical
  let σ : Γ → Γ := fun a => if h : ∃ n, β n = a then β (h.choose + m) else a
  have hσβ : ∀ n, σ (β n) = β (n + m) := fun n => by
    have h1 : ∃ k, β k = β n := ⟨n, rfl⟩
    have h2 : h1.choose = n := hβ h1.choose_spec
    simp only [σ, dite_eq_left h1, h2]
  have hσ : ∀ a, (¬ ∃ n, β n = a) → σ a = a := fun a ha => dite_eq_right ha
  have hmem : ∀ a, ∀ n < m, σ a ≠ β n := fun a n hn => by
    by_cases ha : ∃ k, β k = a
    · obtain ⟨k, rfl⟩ := ha
      rw [hσβ]
      exact fun h1 => absurd (hβ h1) (by omega)
    · rw [hσ a ha]
      exact fun h1 => ha ⟨n, h1.symm⟩
  refine not_arrow_of_injective (fun a => (⟨σ a, hmem a⟩ : {a // ∀ n < m, a ≠ β n})) (fun a b hab => ?_)
    (fun a => ?_) (fun a => hr a.1) h
  · have hab : σ a = σ b := congrArg Subtype.val hab
    by_cases ha : ∃ k, β k = a <;> by_cases hb : ∃ k, β k = b
    · obtain ⟨k, rfl⟩ := ha
      obtain ⟨l, rfl⟩ := hb
      rw [hσβ, hσβ] at hab
      have := hβ hab
      rw [show k = l by omega]
    · obtain ⟨k, rfl⟩ := ha
      rw [hσβ, hσ b hb] at hab
      exact absurd ⟨_, hab⟩ hb
    · obtain ⟨l, rfl⟩ := hb
      rw [hσβ, hσ a ha] at hab
      exact absurd ⟨_, hab.symm⟩ ha
    · rwa [hσ a ha, hσ b hb] at hab
  · by_cases ha : ∃ k, β k = a
    · obtain ⟨k, rfl⟩ := ha
      simp only [hσβ]
      exact hm _ _ (Nat.le_add_right k m)
    · simp only [hσ a ha]
      exact le_rfl

/-! ### Some target is larger than `lam`: (K5) -/

theorem succ_le_target {r : ℕ} {c : Cardinal.{u}} (h : (r : Cardinal.{u}) < c) : ((r + 1 : ℕ) : Cardinal.{u}) ≤ c := by
  push_cast
  exact add_one_le_of_lt h

theorem succ_le_target' {r : ℕ} {c : Cardinal.{u}} (h : (r : Cardinal.{u}) < c) :
    ((r + 1 : ℕ) : Cardinal.{u}) ≤ c + 1 :=
  (succ_le_target h).trans (self_le_add_right _ _)

theorem succ_succ_le_target {r : ℕ} {c : Cardinal.{u}} (h : (r : Cardinal.{u}) < c) :
    ((r + 2 : ℕ) : Cardinal.{u}) ≤ c + 1 := by
  have := add_le_add_left (succ_le_target h) 1
  exact_mod_cast this

theorem step_of_large (h5 : K5.{u}) {r : ℕ} (hr : 2 ≤ r) {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {Γ : Type u}
    (hΓ : 2 ≤ #Γ) {κ : Γ → Cardinal.{u}} (hκ : ∀ a, (r : Cardinal.{u}) < κ a) {a₁ : Γ} (h : lam < κ a₁) :
    ¬ Arrow (2 ^ lam) (r + 1) fun a => κ a + 1 := by
  obtain ⟨b, hb⟩ := (two_le_iff' a₁).1 hΓ
  exact not_arrow_of_tg a₁ (J := PUnit) (e := fun _ => b) (fun _ _ _ => rfl) (fun _ => hb)
    ((Order.succ_le_of_lt h).trans (self_le_add_right _ _)) (fun _ => succ_succ_le_target (hκ b))
    (fun i => succ_le_target' (hκ i)) (h5 r hr lam hlam PUnit (by simp))

/-! ### Exponent 2, exactly one infinite target -/

/-- Finitely many colours: this case does not occur. -/
theorem arrow_two_of_finite {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {Γ : Type u} {κ : Γ → Cardinal.{u}} {a₁ b : Γ}
    (hb : b ≠ a₁) (h1 : κ a₁ ≤ lam) (hfin : ∀ a ≠ a₁, κ a < ℵ₀) (hF : #{a // a ≠ a₁} < ℵ₀) : Arrow lam 2 κ := by
  classical
  intro A hA f
  obtain ⟨i, H, hH, h2⟩ := erdos_dushnik_miller hlam (J := PUnit.{u + 1}) (by simp) A hA
    fun s => if f s = a₁ then none else some PUnit.unit
  cases i with
  | none =>
    obtain ⟨H', hH', hc⟩ := le_mk_iff_exists_subset.1 (hH ▸ h1 : κ a₁ ≤ #H)
    refine ⟨a₁, H', hc, fun s hs hsH => ?_⟩
    have h3 := h2 s hs (hsH.trans hH')
    by_contra h4
    simp [h4] at h3
  | some j =>
    have : Nonempty {a // a ≠ a₁} := ⟨⟨b, hb⟩⟩
    obtain ⟨a, H', hH', hc, h3⟩ := exists_on_set (ramsey 2 hF) H hH.ge
      fun s => if h : f s = a₁ then ⟨b, hb⟩ else ⟨f s, h⟩
    obtain ⟨H'', hH'', hc'⟩ := le_mk_iff_exists_subset.1 (hc ▸ (hfin a.1 a.2).le : κ a.1 ≤ #H')
    refine ⟨a.1, H'', hc', fun s hs hsH => ?_⟩
    have h4 := h2 s hs ((hsH.trans hH'').trans hH')
    have h5 : ¬ f s = a₁ := fun h5 => by simp [h5] at h4
    have h6 := h3 s hs (hsH.trans hH'')
    rw [dite_eq_right h5] at h6
    exact congrArg Subtype.val h6

/-- The infinite target is regular, and there are infinitely many colours: (K2), after one colour has been freed. -/
theorem step_two_regular (h2 : K2.{u}) {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {Γ : Type u} {κ : Γ → Cardinal.{u}}
    (hκ : ∀ a, 2 < κ a) (hle : ∀ a, κ a ≤ lam) {a₁ : Γ} (h1 : (κ a₁).IsRegular) (hF : ℵ₀ ≤ #{a // a ≠ a₁})
    (h : ¬ Arrow lam 2 κ) : ¬ Arrow (2 ^ lam) 3 fun a => κ a + 1 := by
  obtain ⟨β, hβ, hβF, hm⟩ := exists_monotone_seq (κ := κ) (F := {a | a ≠ a₁}) hF
  have h3 := not_arrow_shift (r := 2) (fun a => (hκ a).le) hβ hm 1 h
  have h4 := h2 lam hlam {a // ∀ n < 1, a ≠ β n} (fun a => κ a.1) (fun a => hκ a.1) (fun a => hle a.1)
    ⟨⟨a₁, fun n _ => (hβF n).symm⟩, h1⟩ h3
  refine not_arrow_of_injective (fun i => i.elim (β 0) Subtype.val) ?_ ?_ (fun a => succ_le_target' (hκ a)) h4
  · rintro (_ | i) (_ | j) hij
    · rfl
    · exact absurd hij.symm (j.2 0 (by simp))
    · exact absurd hij (i.2 0 (by simp))
    · exact congrArg some (Subtype.ext hij)
  · rintro (_ | j)
    · exact succ_succ_le_target (r := 2) (hκ (β 0))
    · exact le_rfl

/-- The number of all colours, if there are infinitely many. -/
theorem mk_le_mk_ne {Γ : Type u} (a₁ : Γ) (hF : ℵ₀ ≤ #{a // a ≠ a₁}) : #Γ ≤ #{a // a ≠ a₁} := by
  classical
  rw [← mk_congr (Equiv.optionSubtypeNe a₁), mk_option]
  exact (add_one_eq hF).le

/-- The infinite target is singular, and there are infinitely many colours. What remains at the end is case (E) of Theorem 2.1. -/
theorem step_two_singular (hG : GCH.{u}) (h3 : K3.{u}) (h3' : K3'.{u}) (hH : HypH.{u}) {lam : Cardinal.{u}}
    {Γ : Type u} {κ : Γ → Cardinal.{u}} (hκ : ∀ a, 2 < κ a) (hle : ∀ a, κ a ≤ lam) {a₁ : Γ}
    (h1 : (κ a₁).IsSingular) (hfin : ∀ a ≠ a₁, κ a < ℵ₀) (hF : ℵ₀ ≤ #{a // a ≠ a₁}) (h : ¬ Arrow lam 2 κ) :
    ¬ Arrow (2 ^ lam) 3 fun a => κ a + 1 := by
  classical
  have hr : ∀ a, ((3 : ℕ) : Cardinal.{u}) ≤ κ a + 1 := fun a => succ_le_target' (r := 2) (hκ a)
  have hr4 : ∀ a, 4 ≤ κ a + 1 := fun a => succ_succ_le_target (r := 2) (hκ a)
  have hΓ := mk_le_mk_ne a₁ hF
  -- `lam ≤ 2 ^ μ`, where `μ` is the number of the other colours
  rcases le_or_gt lam (2 ^ #{a // a ≠ a₁}) with hl | hl
  · exact not_arrow_of_injective Subtype.val Subtype.val_injective (fun i => hr4 i.1) hr
      fun hA => h3' {a // a ≠ a₁} hF (arrow_mono_left (power_le_power_left two_ne_zero hl) hA)
  rw [hG _ hF] at hl
  -- `κ a₁ ≤ μ⁺` is impossible
  have hk : Order.succ #{a // a ≠ a₁} < κ a₁ := by
    by_contra! hk
    refine h (arrow_of_succ_succ_le hG hF (Order.succ_le_of_lt hl) hΓ fun a => ?_)
    by_cases ha : a = a₁
    · rw [ha]
      exact hk
    · exact ((hfin a ha).le.trans hF).trans (Order.le_succ _)
  have hreg := isRegular_cof_ord h1.aleph0_le
  -- `κ a₁ < lam` is impossible
  obtain rfl : lam = κ a₁ := by
    by_contra hne
    refine h (arrow_mono_left (Order.succ_le_of_lt ((hle a₁).lt_of_ne' hne))
      (arrow_of_ramification hG hF ((Order.lt_succ _).trans hk) hΓ (fun a => ?_) ?_))
    · by_cases ha : a = a₁
      · rw [ha]
      · exact (hfin a ha).le.trans h1.aleph0_le
    · have hsub : {a | #{a // a ≠ a₁} < κ a} ⊆ {a₁} := fun a ha => by
        by_contra hne'
        exact absurd (hF.trans (le_of_lt ha)) (not_le.2 (hfin a hne'))
      refine (mk_le_mk_of_subset hsub).trans_lt ?_
      rw [mk_singleton]
      exact one_lt_aleph0.trans_le hreg.aleph0_le
  -- `cf (κ a₁) ≤ 2 ^ μ`
  rcases le_or_gt (κ a₁).ord.cof (2 ^ #{a // a ≠ a₁}) with hc | hc
  · exact not_arrow_of_tg a₁ (J := {a // a ≠ a₁}) Subtype.val_injective (fun j => j.2) (self_le_add_right _ _)
      (fun j => hr4 _) hr (h3 (κ a₁) h1.aleph0_le _ hc)
  rw [hG _ hF] at hc
  -- the relation is reflected to the cofinality
  have h4 := not_arrow_cof (isSingular_iff.2 h1)
    (fun c hc => two_pow_lt hG (aleph0_lt_of_isSingular h1) h1.isSuccLimit hc)
    ((hΓ.trans (Order.le_succ _)).trans_lt hk) a₁ κ rfl
    ⟨ℵ₀, aleph0_lt_of_isSingular h1, fun a ha => (hfin a ha).le⟩ h
  obtain ⟨ν, hνχ, hν⟩ : ∃ ν < (κ a₁).ord.cof, (κ a₁).ord.cof ≤ ν ^ #{a // a ≠ a₁} := by
    by_contra! hcon
    refine not_arrow_tg a₁ ?_ (fun a ha => ?_) ?_ ?_ h4 (arrow_regular hreg hF hcon le_rfl)
    · simp
    · rw [Function.update_of_ne ha]
      exact ((hfin a ha).le.trans hF).trans (Order.le_succ _)
    · exact (natCast_lt_aleph0.le).trans hreg.aleph0_le
    · exact ((natCast_lt_aleph0.le).trans hF).trans (Order.le_succ _)
  have hν' := hν.trans (pow_le hG hF)
  have hμν : #{a // a ≠ a₁} < ν := by
    by_contra! hcon
    rw [max_eq_right hcon] at hν'
    exact absurd hν' (not_le.2 hc)
  rw [max_eq_left hμν.le] at hν'
  have hχ : (κ a₁).ord.cof = Order.succ ν := hν'.antisymm (Order.succ_le_of_lt hνχ)
  have hcν : ν.ord.cof ≤ #{a // a ≠ a₁} :=
    cof_le_of_lt_pow hG hF hμν ((Order.lt_succ ν).trans_le (hχ ▸ hν))
  -- case (E)
  obtain ⟨e⟩ : Nonempty (ν.ord.cof.out ↪ {a // a ≠ a₁}) := by
    rwa [← mk_out ν.ord.cof] at hcν
  rw [hG _ h1.aleph0_le]
  exact not_arrow_of_tg a₁ (Subtype.val_injective.comp e.injective) (fun j => (e j).2) (self_le_add_right _ _)
    (fun j => hr4 _) hr (hH (κ a₁) ν (isSingular_iff.2 h1) ⟨hF.trans hμν.le, hcν.trans_lt hμν⟩ hχ _ (mk_out _))

/-! ### Exponent 2, at least two infinite targets

If no infinite target is regular, we look for smaller targets as in (2) of Theorem 2.1. -/

/-- (2) of Theorem 2.1: the negative relation also holds for smaller targets `κ'`; two of them are infinite, and one of
these is regular. -/
def Red (lam : Cardinal.{u}) {Γ : Type u} (κ : Γ → Cardinal.{u}) : Prop :=
  ∃ κ' : Γ → Cardinal.{u}, (∀ a, 2 < κ' a) ∧ (∀ a, κ' a ≤ κ a) ∧
    (∃ a b, a ≠ b ∧ (κ' a).IsRegular ∧ ℵ₀ ≤ κ' b) ∧ ¬ Arrow lam 2 κ'

theorem step_of_red (h12 : K1two.{u}) {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {Γ : Type u} {κ : Γ → Cardinal.{u}}
    (hle : ∀ a, κ a ≤ lam) (h : Red lam κ) : ¬ Arrow (2 ^ lam) 3 fun a => κ a + 1 := by
  obtain ⟨κ', h2, h3, h4, h5⟩ := h
  exact fun hA => h12 lam hlam Γ κ' h2 (fun a => (h3 a).trans (hle a)) h4 h5
    (hA.mono fun a => add_le_add_left (h3 a) 1)

/-- It is enough to use some of the colours. -/
theorem red_of_injective {lam : Cardinal.{u}} {Γ J : Type u} {κ : Γ → Cardinal.{u}} (hκ : ∀ a, 2 < κ a) {e : J → Γ}
    (he : Function.Injective e) {t : J → Cardinal.{u}} (ht : ∀ j, t j ≤ κ (e j)) (ht2 : ∀ j, 2 < t j)
    (hreg : ∃ i j, i ≠ j ∧ (t i).IsRegular ∧ ℵ₀ ≤ t j) (h : ¬ Arrow lam 2 t) : Red lam κ := by
  classical
  have h1 : ∀ j, Function.extend e t κ (e j) = t j := fun j => he.extend_apply t κ j
  have h2 : ∀ a, 2 < Function.extend e t κ a ∧ Function.extend e t κ a ≤ κ a := fun a => by
    by_cases ha : ∃ j, e j = a
    · obtain ⟨j, rfl⟩ := ha
      rw [h1]
      exact ⟨ht2 j, ht j⟩
    · rw [Function.extend_apply' _ _ _ ha]
      exact ⟨hκ a, le_rfl⟩
  obtain ⟨i, j, hij, hi, hj⟩ := hreg
  refine ⟨Function.extend e t κ, fun a => (h2 a).1, fun a => (h2 a).2, ⟨e i, e j, he.ne hij, ?_, ?_⟩, ?_⟩
  · rwa [h1]
  · rwa [h1]
  · exact not_arrow_of_injective e he (fun j => (h1 j).ge) (fun a => (h2 a).1.le) h

theorem three_le_of_two_lt {c : Cardinal.{u}} (h : 2 < c) : 3 ≤ c := succ_le_target (r := 2) h

theorem two_lt_of_aleph0_le {c : Cardinal.{u}} (h : ℵ₀ ≤ c) : 2 < c := (natCast_lt_aleph0 (n := 2)).trans_le h

/-- `lam ≤ 2 ^ ρ`, where `ρ` is the number of colours. -/
theorem red_of_le_two_pow {lam : Cardinal.{u}} {Γ : Type u} {κ : Γ → Cardinal.{u}} (hκ : ∀ a, 2 < κ a) {a₀ a₁ : Γ}
    (h01 : a₀ ≠ a₁) (h0 : ℵ₀ ≤ κ a₀) (h1 : ℵ₀ ≤ κ a₁) (hΓ : ℵ₀ ≤ #Γ) (hl : lam ≤ 2 ^ #Γ) : Red lam κ := by
  have h2 : ∀ a, 2 < min (κ a) ℵ₀ := fun a => lt_min (hκ a) (two_lt_of_aleph0_le le_rfl)
  refine ⟨fun a => min (κ a) ℵ₀, h2, fun a => min_le_left _ _, ⟨a₀, a₁, h01, ?_, ?_⟩, fun hA => ?_⟩
  · simp only [min_eq_right h0, isRegular_aleph0]
  · simp only [min_eq_right h1, le_refl]
  · exact not_arrow_two_pow hΓ (arrow_mono_left hl (hA.mono fun a => three_le_of_two_lt (h2 a)))

/-- Case 1 of Theorem 2.1: `lam = τ⁺`. -/
theorem red_of_succ (hG : GCH.{u}) {τ : Cardinal.{u}} {Γ : Type u} {κ : Γ → Cardinal.{u}} (hκ : ∀ a, 2 < κ a)
    (hτ : ℵ₀ < τ) (hle : ∀ a, κ a ≤ τ) (hΓ : #Γ < τ) (h : ¬ Arrow (Order.succ τ) 2 κ) : Red (Order.succ τ) κ := by
  -- for every `ν < τ` there are at least `cf τ` targets larger than `ν`
  have h1 : ∀ ν < τ, τ.ord.cof ≤ #{a | ν < κ a} := fun ν hν => by
    by_contra! hcon
    refine h (arrow_of_ramification hG (ν := max ℵ₀ (max #Γ ν)) (le_max_left _ _) (max_lt hτ (max_lt hΓ hν))
      ((le_max_left _ _).trans (le_max_right _ _)) hle ((mk_le_mk_of_subset fun a ha => ?_).trans_lt hcon))
    have ha' : max ℵ₀ (max #Γ ν) < κ a := ha
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt ha'
  -- so `τ` is singular
  have hτs : Singular τ := ⟨hτ.le, ((h1 _ hτ).trans (mk_set_le _)).trans_lt hΓ⟩
  obtain ⟨t, ht, ht2⟩ := not_arrow_prod hτs (mk_out τ.ord.cof)
  obtain ⟨e, he, he2⟩ := exists_injective_choice (fun j => {a | t j < κ a}) fun j => by
    rw [mk_out]
    exact h1 _ (ht j).2
  have h2 : ∀ j, ℵ₀ ≤ Order.succ (t j) := fun j => (ht j).1.trans (Order.le_succ _)
  have hcof : 2 ≤ #τ.ord.cof.out := by
    rw [mk_out]
    exact (two_lt_of_aleph0_le (isRegular_cof_ord hτ.le).aleph0_le).le
  obtain ⟨i, j, hij⟩ := two_le_iff.1 hcof
  exact red_of_injective hκ he (fun j => Order.succ_le_of_lt (he2 j)) (fun j => two_lt_of_aleph0_le (h2 j))
    ⟨i, j, hij, isRegular_succ (ht i).1, h2 j⟩ ht2

/-- An uncountable cardinal `lam` is a sum of `cf lam` smaller infinite cardinals. -/
theorem exists_le_sum {lam : Cardinal.{u}} (h : ℵ₀ < lam) :
    ∃ (X : Type u) (c : X → Cardinal.{u}), #X = lam.ord.cof ∧ (∀ x, ℵ₀ ≤ c x ∧ c x < lam) ∧ lam ≤ sum c := by
  obtain ⟨s, hs, hsc⟩ := Order.exists_cof_eq lam.ord.ToType
  rw [Ordinal.cof_toType] at hsc
  refine ⟨s, fun x => max ℵ₀ #(Iic x.1), hsc, fun x => ⟨le_max_left _ _, max_lt h ?_⟩, ?_⟩
  · have h1 : #(Iio x.1) < lam := by simpa using mk_Iio_lt x.1 (by simp)
    rw [← Iio_insert]
    exact mk_insert_le.trans_lt (add_lt_of_lt h.le h1 (one_lt_aleph0.trans h))
  · calc lam = #(univ : Set lam.ord.ToType) := by simp
      _ ≤ #(⋃ x : s, Iic x.1) := mk_le_mk_of_subset fun y _ => by
        obtain ⟨x, hx, hyx⟩ := hs y
        exact mem_iUnion.2 ⟨⟨x, hx⟩, hyx⟩
      _ ≤ sum fun x : s => #(Iic x.1) := mk_iUnion_le_sum_mk
      _ ≤ sum fun x : s => max ℵ₀ #(Iic x.1) := sum_le_sum _ _ fun x => le_max_right _ _

/-- The colouring of case 3b: the pairs inside the block `x` get the colour `some x`, all other pairs the colour `none`. -/
theorem not_arrow_sum {X : Type u} {c : X → Cardinal.{u}} (hc : ∀ x, ℵ₀ ≤ c x) :
    ¬ Arrow (sum c) 2 fun i : Option X => i.elim (Order.succ #X) fun x => Order.succ (c x) := by
  classical
  intro hA
  obtain ⟨i, H, hH, h1⟩ := hA (Σ x, (c x).out) (by simp) fun s =>
    if h : ∃ x, ∀ p ∈ s, p.1 = x then some h.choose else none
  have h2 : ∀ p ∈ H, ∀ q ∈ H, p ≠ q → (p.1 = q.1 ∧ i = some p.1) ∨ (p.1 ≠ q.1 ∧ i = none) := fun p hp q hq hpq => by
    have h3 := h1 {p, q} (Finset.card_pair hpq) (by simp [insert_subset_iff, hp, hq])
    by_cases h4 : ∃ x, ∀ y ∈ ({p, q} : Finset (Σ x, (c x).out)), y.1 = x
    · rw [dite_eq_left h4] at h3
      have hp' := h4.choose_spec p (by simp)
      have hq' := h4.choose_spec q (by simp)
      exact Or.inl ⟨hp'.trans hq'.symm, by rw [← h3, ← hp']⟩
    · rw [dite_eq_right h4] at h3
      refine Or.inr ⟨fun h5 => h4 ⟨p.1, fun y hy => ?_⟩, h3.symm⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rfl
      · rw [Finset.mem_singleton.1 hy, h5]
  cases i with
  | none =>
    have hinj : InjOn Sigma.fst H := fun p hp q hq hpq => by
      by_contra hne
      rcases h2 p hp q hq hne with ⟨_, h3⟩ | ⟨h3, _⟩
      · simp at h3
      · exact h3 hpq
    have h3 : #H ≤ #X := by
      rw [← mk_image_eq_of_injOn _ _ hinj]
      exact mk_set_le _
    exact absurd (hH ▸ h3) (not_le.2 (Order.lt_succ _))
  | some x =>
    have hH' : #H = Order.succ (c x) := hH
    have h3 : ∀ p ∈ H, p.1 = x := fun p hp => by
      have h4 : 2 ≤ #H := by
        rw [hH']
        exact (two_lt_of_aleph0_le ((hc x).trans (Order.le_succ _))).le
      obtain ⟨⟨q, hq⟩, hqp⟩ := (two_le_iff' (⟨p, hp⟩ : H)).1 h4
      rcases h2 p hp q hq fun h5 => hqp (Subtype.ext h5.symm) with ⟨_, h5⟩ | ⟨_, h5⟩
      · exact (Option.some.inj h5).symm
      · simp at h5
    have h4 : H ⊆ range fun z : (c x).out => (⟨x, z⟩ : Σ x, (c x).out) := by
      rintro ⟨y, z⟩ hp
      obtain rfl : y = x := h3 _ hp
      exact ⟨z, rfl⟩
    have h5 := (mk_le_mk_of_subset h4).trans mk_range_le
    rw [hH', mk_out] at h5
    exact absurd h5 (not_le.2 (Order.lt_succ _))

/-- Case 3b of Theorem 2.1: `lam` is singular, all targets are smaller than `lam`, and they are unbounded in `lam`. -/
theorem red_of_unbounded {lam : Cardinal.{u}} (hlam : lam.IsSingular) {Γ : Type u} {κ : Γ → Cardinal.{u}}
    (hκ : ∀ a, 2 < κ a) (hlt : ∀ a, κ a < lam) (hub : ∀ σ < lam, ∃ a, σ < κ a) : Red lam κ := by
  have h1 : ∀ σ < lam, lam.ord.cof ≤ #{a | σ < κ a} := fun σ hσ => by
    by_contra! hcon
    have h2 : ⨆ a : {a | σ < κ a}, κ a.1 < lam := iSup_lt_of_lt_cof_ord hcon fun a => hlt a.1
    obtain ⟨a, ha⟩ := hub _ (max_lt hσ h2)
    have ha1 : σ < κ a := (le_max_left _ _).trans_lt ha
    have ha2 : κ a ≤ ⨆ a : {a | σ < κ a}, κ a.1 :=
      le_ciSup (f := fun a : {a | σ < κ a} => κ a.1) (bddAbove_of_small) ⟨a, ha1⟩
    exact absurd ((le_max_right _ _).trans_lt ha) (not_lt.2 ha2)
  have hcof := (isRegular_cof_ord hlam.aleph0_le).aleph0_le
  obtain ⟨X, c, hX, hc, hsum⟩ := exists_le_sum (aleph0_lt_of_isSingular hlam)
  obtain ⟨e, he, he2⟩ := exists_injective_choice (fun j : Option X => {a | j.elim #X c < κ a}) fun j => by
    rw [mk_option, hX, add_one_eq hcof]
    refine h1 _ ?_
    cases j with
    | none => exact hX ▸ hlam.cof_ord_lt
    | some x => exact (hc x).2
  obtain ⟨x₀⟩ : Nonempty X := mk_ne_zero_iff.1 (by rw [hX]; exact (aleph0_pos.trans_le hcof).ne')
  have h2 : ∀ i : Option X, ℵ₀ ≤ i.elim (Order.succ #X) fun x => Order.succ (c x) := by
    rintro (_ | x)
    · exact (hX ▸ hcof).trans (Order.le_succ _)
    · exact (hc x).1.trans (Order.le_succ _)
  refine red_of_injective hκ he (t := fun i => i.elim (Order.succ #X) fun x => Order.succ (c x)) ?_
    (fun i => two_lt_of_aleph0_le (h2 i)) ⟨none, some x₀, by simp, ?_, h2 _⟩
    fun hA => not_arrow_sum (fun x => (hc x).1) (arrow_mono_left hsum hA)
  · rintro (_ | x)
    · exact Order.succ_le_of_lt (he2 none)
    · exact Order.succ_le_of_lt (he2 (some x))
  · exact isRegular_succ (hX ▸ hcof)

/-- Lemma 1.3 (a) for the targets `(lam, (b)_J)`. -/
theorem not_arrow_tg_of_cof {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {J : Type u} {b : Cardinal.{u}} (hb : 2 ≤ b)
    (h : ¬ Arrow lam.ord.cof 2 (tg (J := J) lam.ord.cof b)) : ¬ Arrow lam 2 (tg (J := J) lam b) := by
  classical
  have h1 := not_arrow_of_cof hlam (none : Option J) (tg lam.ord.cof b) (fun i => ?_) rfl h
  · have h2 : Function.update (tg (J := J) lam.ord.cof b) none lam = tg lam b := by
      funext i
      cases i with
      | none => simp [tg]
      | some j => simp [tg]
    rwa [h2] at h1
  · cases i with
    | none => exact (two_lt_of_aleph0_le (isRegular_cof_ord hlam).aleph0_le).le
    | some j => exact hb

/-- We use `a₁` with the target `lam`, and `a₀` with a regular target `b`. -/
theorem red_of_tg_regular {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {Γ : Type u} {κ : Γ → Cardinal.{u}}
    (hκ : ∀ a, 2 < κ a) {a₀ a₁ : Γ} (h01 : a₀ ≠ a₁) (h1 : κ a₁ = lam) {b : Cardinal.{u}} (hb : b.IsRegular)
    (h0 : b ≤ κ a₀) (h : ¬ Arrow lam 2 (tg (J := PUnit.{u + 1}) lam b)) : Red lam κ := by
  refine red_of_injective hκ (e := fun i : Option PUnit.{u + 1} => i.elim a₁ fun _ => a₀) ?_ ?_ ?_
    ⟨some PUnit.unit, none, by simp, hb, hlam⟩ h
  · rintro (_ | i) (_ | j) hij
    · rfl
    · exact absurd hij.symm h01
    · exact absurd hij h01
    · rfl
  · rintro (_ | j)
    · exact h1.ge
    · exact h0
  · rintro (_ | j)
    · exact two_lt_of_aleph0_le hlam
    · exact two_lt_of_aleph0_le hb.aleph0_le

/-- We use `a₁` with the target `lam`, and other colours with the target `3`. Then the infinite target `κ a₀` can be
replaced by `ℵ₀`. -/
theorem red_of_tg_three {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {Γ : Type u} {κ : Γ → Cardinal.{u}}
    (hκ : ∀ a, 2 < κ a) {a₀ a₁ : Γ} (h01 : a₀ ≠ a₁) (h1 : κ a₁ = lam) (h0 : ℵ₀ ≤ κ a₀) {J : Type u} {e : J → Γ}
    (he : Function.Injective e) (hne : ∀ j, e j ≠ a₁) (h : ¬ Arrow lam 2 (tg (J := J) lam 3)) : Red lam κ := by
  classical
  have h2 : ∀ a, 2 < if a = a₁ then lam else min (κ a) ℵ₀ := fun a => by
    split_ifs
    · exact two_lt_of_aleph0_le hlam
    · exact lt_min (hκ a) (two_lt_of_aleph0_le le_rfl)
  refine ⟨fun a => if a = a₁ then lam else min (κ a) ℵ₀, h2, fun a => ?_, ⟨a₀, a₁, h01, ?_, ?_⟩,
    not_arrow_of_tg a₁ he hne ?_ (fun j => three_le_of_two_lt (h2 _)) (fun a => (h2 a).le) h⟩
  · dsimp only
    split_ifs with ha
    · rw [ha, h1]
    · exact min_le_left _ _
  · simp only [ite_eq_right h01, min_eq_right h0, isRegular_aleph0]
  · simpa using hlam
  · simp

/-- Case 3c of Theorem 2.1: `κ a₁ = lam` is singular, and another target is larger than `cf lam`. -/
theorem red_of_cof_lt {lam : Cardinal.{u}} (hlam : lam.IsSingular) {Γ : Type u} {κ : Γ → Cardinal.{u}}
    (hκ : ∀ a, 2 < κ a) {a₀ a₁ : Γ} (h01 : a₀ ≠ a₁) (h1 : κ a₁ = lam) (h0 : lam.ord.cof < κ a₀) : Red lam κ := by
  have hcof := (isRegular_cof_ord hlam.aleph0_le).aleph0_le
  have h2 := (two_lt_of_aleph0_le hcof).le
  have h3 : 2 ≤ Order.succ lam.ord.cof := h2.trans (Order.le_succ _)
  refine red_of_tg_regular hlam.aleph0_le hκ h01 h1 (isRegular_succ hcof) (Order.succ_le_of_lt h0)
    (not_arrow_tg_of_cof hlam.aleph0_le h3 (not_arrow_const (some PUnit.unit) (Order.lt_succ _) ?_))
  rintro (_ | j)
  · exact h2
  · exact h3

/-- Case 3d of Theorem 2.1: `κ a₁ = lam` is singular, and the other targets are at most `cf lam`. -/
theorem red_of_le_cof (hG : GCH.{u}) {lam : Cardinal.{u}} (hlam : lam.IsSingular) {Γ : Type u} {κ : Γ → Cardinal.{u}}
    (hκ : ∀ a, 2 < κ a) {a₀ a₁ : Γ} (h01 : a₀ ≠ a₁) (h1 : κ a₁ = lam) (h0 : ℵ₀ ≤ κ a₀)
    (hsing : ∀ a, ℵ₀ ≤ κ a → (κ a).IsSingular) (hsmall : ∀ a ≠ a₁, κ a ≤ lam.ord.cof) (hΓ : #Γ < lam)
    (h : ¬ Arrow lam 2 κ) : Red lam κ := by
  classical
  have hreg := isRegular_cof_ord hlam.aleph0_le
  -- the targets are finite or singular, so they are different from regular cardinals
  have hlt : ∀ ρ : Cardinal.{u}, ρ.IsRegular → ∀ a, κ a ≤ ρ → κ a < ρ := fun ρ hρ a ha =>
    ha.lt_of_ne fun h2 => (hsing a (h2 ▸ hρ.aleph0_le)).not_isRegular (h2 ▸ hρ)
  have h2 := not_arrow_cof (isSingular_iff.2 hlam)
    (fun c hc => two_pow_lt hG (aleph0_lt_of_isSingular hlam) hlam.isSuccLimit hc) hΓ a₁ κ h1
    ⟨_, hlam.cof_ord_lt, hsmall⟩ h
  -- `cf lam ≤ 2 ^ ρ'`, where `ρ'` is the number of the other colours
  rcases le_or_gt lam.ord.cof (2 ^ #{a // a ≠ a₁}) with hl | hl
  · have hM : ℵ₀ ≤ #{a // a ≠ a₁} := by
      by_contra! hM
      exact absurd (hreg.aleph0_le.trans hl) (not_le.2 (two_pow_lt_aleph0 hM))
    have h23 : (2 : Cardinal.{u}) ≤ 3 := by norm_num
    refine red_of_tg_three hlam.aleph0_le hκ h01 h1 h0 (J := {a // a ≠ a₁}) Subtype.val_injective (fun j => j.2)
      (not_arrow_tg_of_cof hlam.aleph0_le h23 ?_)
    refine not_arrow_of_injective some (Option.some_injective _) (fun i => le_rfl) ?_
      fun hA => not_arrow_two_pow hM (arrow_mono_left hl hA)
    rintro (_ | j)
    · exact (two_lt_of_aleph0_le hreg.aleph0_le).le
    · exact h23
  -- `μ` is a common bound for `ℵ₀`, the number of the other colours, and their targets
  obtain ⟨μ, hμ0, hμM, hμκ, hbd⟩ : ∃ μ : Cardinal.{u}, ℵ₀ ≤ μ ∧ #{a // a ≠ a₁} ≤ μ ∧ (∀ a ≠ a₁, κ a ≤ μ) ∧
      ∀ ρ : Cardinal.{u}, ρ.IsRegular → #{a // a ≠ a₁} < ρ → (∀ a ≠ a₁, κ a ≤ ρ) → μ < ρ := by
    refine ⟨max ℵ₀ (max #{a // a ≠ a₁} (⨆ a : {a // a ≠ a₁}, κ a.1)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), fun a ha => ?_, fun ρ hρ h3 h4 => ?_⟩
    · exact (le_ciSup (f := fun a : {a // a ≠ a₁} => κ a.1) bddAbove_of_small ⟨a, ha⟩).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · exact max_lt (h0.trans_lt (hlt ρ hρ a₀ (h4 a₀ h01))) (max_lt h3
        (iSup_lt_of_lt_cof_ord (by rwa [hρ.cof_ord]) fun a => hlt ρ hρ a.1 (h4 a.1 a.2)))
  have hμχ : μ < lam.ord.cof := hbd _ hreg ((cantor _).trans hl) hsmall
  -- `cf lam = τ⁺` with `cf τ ≤ μ ≤ τ`
  obtain ⟨ν, hν, hνχ⟩ : ∃ ν < lam.ord.cof, lam.ord.cof ≤ ν ^ μ := by
    by_contra! hcon
    refine not_arrow_tg a₁ ?_ (fun a ha => ?_) ?_ ?_ h2 (arrow_regular hreg hμ0 hcon hμM)
    · simp
    · rw [Function.update_of_ne ha]
      exact (hμκ a ha).trans (Order.le_succ _)
    · exact (two_lt_of_aleph0_le hreg.aleph0_le).le
    · exact (two_lt_of_aleph0_le (hμ0.trans (Order.le_succ _))).le
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = max ν μ := ⟨_, rfl⟩
  have hχ : lam.ord.cof = Order.succ τ :=
    le_antisymm (hτ ▸ hνχ.trans (pow_le hG hμ0)) (Order.succ_le_of_lt (hτ ▸ max_lt hν hμχ))
  have hμτ : μ ≤ τ := hτ ▸ le_max_right _ _
  have hcτ : τ.ord.cof ≤ μ := by
    rcases le_or_gt ν μ with h3 | h3
    · rw [max_eq_right h3] at hτ
      rw [hτ]
      exact Ordinal.cof_ord_le μ
    · rw [max_eq_left h3.le] at hτ
      subst hτ
      exact cof_le_of_lt_pow hG hμ0 h3 ((Order.lt_succ _).trans_le (hχ ▸ hνχ))
  have hτ0 : ℵ₀ ≤ τ := hμ0.trans hμτ
  have hτs : τ.IsSingular := by
    refine IsSingular.of_not_isRegular hτ0 fun hr => ?_
    rw [hr.cof_ord] at hcτ
    rw [hχ] at hl
    exact absurd hcτ (not_le.2 (hbd τ hr ((cantor _).trans_le (Order.lt_succ_iff.1 hl)) fun a ha =>
      (hμκ a ha).trans hμτ))
  have hθ := isRegular_cof_ord hτ0
  by_cases h3 : ∃ b ≠ a₁, τ.ord.cof < κ b
  · -- Lemma 1.4 (a)
    obtain ⟨b, hb, hb2⟩ := h3
    refine red_of_tg_regular hlam.aleph0_le hκ hb h1 (isRegular_succ hθ.aleph0_le) (Order.succ_le_of_lt hb2)
      (not_arrow_tg_of_cof hlam.aleph0_le ?_ ?_)
    · exact (two_lt_of_aleph0_le (hθ.aleph0_le.trans (Order.le_succ _))).le
    · rw [hχ]
      exact not_arrow_succ (isSingular_iff.2 hτs) (by simp)
  · -- Lemma 1.4 (c)
    push Not at h3
    have h4 : τ.ord.cof ≤ #{a // a ≠ a₁} := by
      by_contra! h4
      exact absurd hcτ (not_le.2 (hbd _ hθ h4 h3))
    obtain ⟨e⟩ : Nonempty (τ.ord.cof.out ↪ {a // a ≠ a₁}) := by
      rwa [← mk_out τ.ord.cof] at h4
    exact red_of_tg_three hlam.aleph0_le hκ h01 h1 h0 (Subtype.val_injective.comp e.injective) (fun j => (e j).2)
      (not_arrow_pairs hτ0 hτs.cof_ord_lt (hG _ hτ0) hlam.aleph0_le hχ (mk_out _))

/-- At least two infinite targets (second part of Theorem 2.1). -/
theorem step_two_of_two_infinite (hG : GCH.{u}) (h12 : K1two.{u}) {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {Γ : Type u}
    {κ : Γ → Cardinal.{u}} (hκ : ∀ a, 2 < κ a) (hle : ∀ a, κ a ≤ lam) {a₀ a₁ : Γ} (h01 : a₀ ≠ a₁) (h0 : ℵ₀ ≤ κ a₀)
    (h1 : ℵ₀ ≤ κ a₁) (h : ¬ Arrow lam 2 κ) : ¬ Arrow (2 ^ lam) 3 fun a => κ a + 1 := by
  -- every colour `a` differs from a colour with an infinite target
  have hother : ∀ a, ∃ b, b ≠ a ∧ ℵ₀ ≤ κ b := fun a => by
    by_cases ha : a = a₀
    · exact ⟨a₁, ha ▸ h01.symm, h1⟩
    · exact ⟨a₀, fun h2 => ha h2.symm, h0⟩
  by_cases hreg : ∃ a, (κ a).IsRegular
  · obtain ⟨a, ha⟩ := hreg
    obtain ⟨b, hb, hb0⟩ := hother a
    exact h12 lam hlam Γ κ hκ hle ⟨a, b, hb.symm, ha, hb0⟩ h
  push Not at hreg
  have hsing : ∀ a, ℵ₀ ≤ κ a → (κ a).IsSingular := fun a ha => IsSingular.of_not_isRegular ha (hreg a)
  have h2 := aleph0_lt_of_isSingular (hsing a₀ h0)
  have hlam0 : ℵ₀ < lam := h2.trans_le (hle a₀)
  refine step_of_red h12 hlam hle ?_
  -- (3) of Theorem 2.1
  rcases le_or_gt lam (2 ^ #Γ) with hl | hl
  · refine red_of_le_two_pow hκ h01 h0 h1 ?_ hl
    by_contra! hΓ
    exact absurd (hlam.trans hl) (not_le.2 (two_pow_lt_aleph0 hΓ))
  have hΓ : #Γ < lam := (cantor _).trans hl
  by_cases hs : ∃ τ, lam = Order.succ τ
  · -- case 1
    obtain ⟨τ, rfl⟩ := hs
    have hτ : ℵ₀ ≤ τ := Order.lt_succ_iff.1 hlam0
    have h3 : ∀ a, κ a ≤ τ := fun a =>
      Order.lt_succ_iff.1 ((hle a).lt_of_ne fun h4 => hreg a (h4 ▸ isRegular_succ hτ))
    exact red_of_succ hG hκ (h2.trans_le (h3 a₀)) h3 ((cantor _).trans_le (Order.lt_succ_iff.1 hl)) h
  have hlim : Order.IsSuccLimit lam := by
    rw [Cardinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_ne]
    exact ⟨(aleph0_pos.trans hlam0).ne', fun τ h3 => hs ⟨τ, h3.symm⟩⟩
  rcases isRegular_or_isSingular hlam with hr | hsg
  · -- case 2
    have h3 : ⨆ a, κ a < lam := iSup_lt_of_lt_cof_ord (by rwa [hr.cof_ord])
      fun a => (hle a).lt_of_ne fun h4 => hreg a (h4 ▸ hr)
    exact absurd (arrow_of_bounded hG hlam0 hlim hΓ h3 fun a => le_ciSup bddAbove_of_small a) h
  · -- case 3
    by_cases h3 : ∃ a, κ a = lam
    · obtain ⟨a, ha⟩ := h3
      by_cases h4 : ∃ b ≠ a, lam.ord.cof < κ b
      · obtain ⟨b, hb, hb2⟩ := h4
        exact red_of_cof_lt hsg hκ hb ha hb2
      · push Not at h4
        obtain ⟨b, hb, hb0⟩ := hother a
        exact red_of_le_cof hG hsg hκ hb ha hb0 hsing h4 hΓ h
    · push Not at h3
      by_cases h4 : ∀ σ < lam, ∃ a, σ < κ a
      · exact red_of_unbounded hsg hκ (fun a => (hle a).lt_of_ne (h3 a)) h4
      · push Not at h4
        obtain ⟨σ, hσ, h4⟩ := h4
        exact absurd (arrow_of_bounded hG hlam0 hlim hΓ hσ h4) h

/-- Theorem 2.1, with `HypH` in case (E). -/
theorem step_two (hG : GCH.{u}) (h1f : K1fin.{u}) (h12 : K1two.{u}) (h2 : K2.{u}) (h3 : K3.{u}) (h3' : K3'.{u})
    (h5 : K5.{u}) (hH : HypH.{u}) {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {Γ : Type u} (hΓ : 2 ≤ #Γ)
    {κ : Γ → Cardinal.{u}} (hκ : ∀ a, 2 < κ a) (h : ¬ Arrow lam 2 κ) : ¬ Arrow (2 ^ lam) 3 fun a => κ a + 1 := by
  by_cases hle : ∀ a, κ a ≤ lam
  swap
  · push Not at hle
    obtain ⟨a₁, ha⟩ := hle
    exact step_of_large h5 le_rfl hlam hΓ (r := 2) hκ ha
  by_cases hI : ∀ a, κ a < ℵ₀
  · exact h1f 2 le_rfl lam hlam Γ κ hΓ hκ hI h
  push Not at hI
  obtain ⟨a₁, h1⟩ := hI
  by_cases hfin : ∀ a ≠ a₁, κ a < ℵ₀
  swap
  · push Not at hfin
    obtain ⟨a₀, h01, h0⟩ := hfin
    exact step_two_of_two_infinite hG h12 hlam hκ hle h01 h0 h1 h
  rcases lt_or_ge #{a // a ≠ a₁} ℵ₀ with hF | hF
  · obtain ⟨b, hb⟩ := (two_le_iff' a₁).1 hΓ
    exact absurd (arrow_two_of_finite hlam hb (hle a₁) hfin hF) h
  rcases isRegular_or_isSingular h1 with hr | hs
  · exact step_two_regular h2 hlam hκ hle hr hF h
  · exact step_two_singular hG h3 h3' hH hκ hle hs hfin hF h

/-! ### Exponent 3 -/

/-- Proposition 2.2. -/
theorem step_three (hG : GCH.{u}) (h1f : K1fin.{u}) (h13 : K1three.{u}) (h5 : K5.{u}) (h6 : K6.{u}) (h7 : K7.{u})
    {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {Γ : Type u} (hΓ : 2 ≤ #Γ) {κ : Γ → Cardinal.{u}} (hκ : ∀ a, 3 < κ a)
    (h : ¬ Arrow lam 3 κ) : ¬ Arrow (2 ^ lam) 4 fun a => κ a + 1 := by
  by_cases hle : ∀ a, κ a ≤ lam
  swap
  · push Not at hle
    obtain ⟨a₁, ha⟩ := hle
    exact step_of_large h5 (by norm_num) hlam hΓ (r := 3) hκ ha
  by_cases hI : ∀ a, κ a < ℵ₀
  · exact h1f 3 (by norm_num) lam hlam Γ κ hΓ hκ hI h
  push Not at hI
  obtain ⟨a₁, h1⟩ := hI
  by_cases hfin : ∀ a ≠ a₁, κ a < ℵ₀
  swap
  · push Not at hfin
    obtain ⟨a₀, h01, h0⟩ := hfin
    exact h13 lam hlam Γ κ hΓ hκ hle (Or.inl ⟨a₀, a₁, h01, h0, h1⟩) h
  rcases isRegular_or_isSingular h1 with hr | hs
  · exact h13 lam hlam Γ κ hΓ hκ hle (Or.inr ⟨a₁, hr⟩) h
  -- exactly one target is infinite, and it is singular
  have hr4 : ∀ a, ((4 : ℕ) : Cardinal.{u}) ≤ κ a + 1 := fun a => succ_le_target' (r := 3) (hκ a)
  have hr5 : ∀ a, 5 ≤ κ a + 1 := fun a => succ_succ_le_target (r := 3) (hκ a)
  rcases lt_or_ge #{a // a ≠ a₁} ℵ₀ with hF | hF
  · -- finitely many colours: `lam = κ a₁`, and (K7) applies
    obtain ⟨b, hb⟩ := (two_le_iff' a₁).1 hΓ
    obtain rfl : lam = κ a₁ := by
      by_contra hne
      refine h (arrow_mono_left (Order.succ_le_of_lt ((hle a₁).lt_of_ne' hne)) ?_)
      by_contra h2
      exact not_arrow_tg a₁ le_rfl (fun a ha => (hfin a ha).le) (natCast_lt_aleph0.le.trans h1) natCast_lt_aleph0.le h2
        (arrow_three h1 (fun σ hσ => two_pow_le hG h1 hσ) hF)
    exact not_arrow_of_tg a₁ (J := PUnit) (e := fun _ => b) (fun _ _ _ => rfl) (fun _ => hb) (self_le_add_right _ _)
      (fun _ => hr5 b) hr4 (h7 (κ a₁) (isSingular_iff.2 hs) PUnit (by simp))
  · -- infinitely many colours: (K6), after eight colours have been freed
    obtain ⟨β, hβ, hβF, hm⟩ := exists_monotone_seq (κ := κ) (F := {a | a ≠ a₁}) hF
    have h3 := not_arrow_shift (r := 3) (fun a => (hκ a).le) hβ hm 8 h
    have h4 := h6 lam hlam {a // ∀ n < 8, a ≠ β n} (fun a => κ a.1) (fun a => hκ a.1) (fun a => hle a.1) h3
    refine not_arrow_of_injective (fun i => i.elim (fun n => β n.down) Subtype.val) ?_ ?_ hr4 h4
    · rintro (i | i) (j | j) hij
      · exact congrArg Sum.inl (ULift.ext _ _ (Fin.ext (hβ hij)))
      · exact absurd hij.symm (j.2 i.down i.down.2)
      · exact absurd hij (i.2 j.down j.down.2)
      · exact congrArg Sum.inr (Subtype.ext hij)
    · rintro (i | j)
      · exact hr5 _
      · exact le_rfl

end Cases

/-! ### All exponents -/

/-- GCH, the classical facts (K1)–(K7) and `HypH` imply the statement of problem 1167. No square principle is assumed. -/
theorem statement_of_facts (hG : GCH.{u}) (h1 : K1big.{u}) (h1f : K1fin.{u}) (h13 : K1three.{u}) (h12 : K1two.{u})
    (h2 : K2.{u}) (h3 : K3.{u}) (h3' : K3'.{u}) (h5 : K5.{u}) (h6 : K6.{u}) (h7 : K7.{u}) (hH : HypH.{u}) :
    Statement.{u} := by
  intro r hr lam hlam γ hγ κ hκ hA
  have hΓ : 2 ≤ #γ.ToType := by
    rw [mk_toType]
    simpa using Ordinal.card_le_card hγ
  have : Nonempty γ.ToType := mk_ne_zero_iff.1 (two_pos.trans_le hΓ).ne'
  rw [cardinalPartitionRel_iff] at hA ⊢
  by_contra h
  refine absurd hA ?_
  rcases (by omega : r = 2 ∨ r = 3 ∨ 4 ≤ r) with rfl | rfl | h4
  · exact Cases.step_two hG h1f h12 h2 h3 h3' h5 hH hlam hΓ hκ h
  · exact Cases.step_three hG h1f h13 h5 h6 h7 hlam hΓ hκ h
  · by_cases hle : ∀ a, κ a ≤ lam
    · exact h1 r h4 lam hlam _ κ hΓ hκ hle h
    · push Not at hle
      obtain ⟨a₁, ha⟩ := hle
      exact Cases.step_of_large h5 hr hlam hΓ hκ ha

end Erdos1167
