import Erdos1167.MainB
import Transfer.Magidor

/-!
# What ZFC proves about problem 1167, and the shape of every counterexample

The theorems of this file, except the last one, have no hypotheses beyond ZFC (no GCH, no squares, no large cardinals). They follow from the facts (K1)–(K7) of `Erdos1167/Stepping.lean`, which
are proved in this project. Nothing here is used for the independence result. The file is a control.

* It proves the cases of problem 1167 that are claimed in three preprints of Y. Yu (Zenodo 24715695, 24731188 and part (1) of 24731328; 1 December 2026): `palette_or_quartet`,
  `pairs_three_cases`, `two_infinite_or_large`. All of them are contained in P. Erdős, A. Hajnal, A. Máté, R. Rado, *Combinatorial set theory*, 1984, or follow quickly from it.
* It shows what these cases say about a counterexample: `remaining_cases`, and `counterexample_shape` for the parameters of our model: if `2^λ → (λ,(4)_J)³` and `λ ↛ (λ,(3)_J)²`,
  then `λ` is singular, `2^#J < cf λ`, and `2^ρ < 2^λ` for all `ρ < λ`. The second condition corresponds to the hypothesis `2 ^ #Γ < #I` of `positive_relation_magidor`, since `#I` is the cofinality of `λ`
  in the last model. So a hypothesis of this kind is necessary.
* `shape_of_holds`: so in every model of `PhiW K L`, that is, in the model `W`, these three conditions hold for `λ = #L` and `#J = ω`. No property of `W` other than `PhiW` is used.

The last theorem, `statement_of_gch_of_weak_square`, is Theorem 3 of Part II of the supplement: it assumes GCH, and the square principle only for those `κ` for which the proof uses it.
-/

open Cardinal Set
universe u
namespace Erdos1167.KnownCases
open Cases

/-- Finitely many points and infinitely many colours: give different colours to different sets. -/
theorem not_arrow_of_finite {μ : Cardinal.{u}} (hμ : μ < ℵ₀) {r : ℕ} {Γ : Type u} (hΓ : ℵ₀ ≤ #Γ) {t : Γ → Cardinal.{u}}
    (ht : ∀ a, ((r + 2 : ℕ) : Cardinal.{u}) ≤ t a) : ¬ Arrow μ (r + 1) t := by
  classical
  intro hA
  have hfin : Finite μ.out := lt_aleph0_iff_finite.1 (by rwa [mk_out])
  have : Finite (Finset μ.out) := by
    have := Fintype.ofFinite μ.out
    infer_instance
  obtain ⟨g⟩ : Nonempty (Finset μ.out ↪ Γ) := (lt_aleph0_iff_finite.2 this).le.trans hΓ
  obtain ⟨i, H, hH, h1⟩ := hA μ.out (mk_out μ) g
  obtain ⟨s, hs, hsc⟩ := exists_finset (hH ▸ ht i : ((r + 2 : ℕ) : Cardinal.{u}) ≤ #H)
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < s.card)
  have h2 : ∀ z ∈ s, g (s.erase z) = i := fun z hz =>
    h1 _ (by rw [Finset.card_erase_of_mem hz, hsc]; rfl) ((Finset.coe_subset.2 (Finset.erase_subset z s)).trans hs)
  have h3 : s.erase x = s.erase y := g.injective ((h2 x hx).trans (h2 y hy).symm)
  exact Finset.notMem_erase x s (h3 ▸ Finset.mem_erase.2 ⟨hxy, hx⟩)

/-- `r ≥ 4`: the statement of problem 1167 is a theorem of ZFC. -/
theorem large_exponent {r : ℕ} (hr : 4 ≤ r) {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {Γ : Type u} (hΓ : 2 ≤ #Γ) {κ : Γ → Cardinal.{u}}
    (hκ : ∀ a, (r : Cardinal.{u}) < κ a) (hA : Arrow (2 ^ lam) (r + 1) fun a => κ a + 1) : Arrow lam r κ := by
  by_contra h
  by_cases hle : ∀ a, κ a ≤ lam
  · exact k1big r hr lam hlam Γ κ hΓ hκ hle h hA
  · push Not at hle
    obtain ⟨a₁, ha⟩ := hle
    exact step_of_large k5 (by omega) hlam hΓ hκ ha hA

/-- `r = 3` and infinitely many colours: (K6), after eight colours have been freed. -/
theorem three_infinite_palette {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {Γ : Type u} (hΓ : ℵ₀ ≤ #Γ) {κ : Γ → Cardinal.{u}}
    (hκ : ∀ a, 3 < κ a) (hA : Arrow (2 ^ lam) 4 fun a => κ a + 1) : Arrow lam 3 κ := by
  by_contra h
  by_cases hle : ∀ a, κ a ≤ lam
  swap
  · push Not at hle
    obtain ⟨a₁, ha⟩ := hle
    exact step_of_large k5 (by norm_num) hlam ((natCast_lt_aleph0 (n := 2)).le.trans hΓ) (r := 3) hκ ha hA
  obtain ⟨β, hβ, -, hm⟩ := exists_monotone_seq (κ := κ) (F := univ) (by rwa [mk_univ])
  have h3 := not_arrow_shift (r := 3) (fun a => (hκ a).le) hβ hm 8 h
  have h4 := k6 lam hlam {a // ∀ n < 8, a ≠ β n} (fun a => κ a.1) (fun a => hκ a.1) (fun a => hle a.1) h3
  refine not_arrow_of_injective (fun i => i.elim (fun n => β n.down) Subtype.val) ?_ ?_ (fun a => succ_le_target' (r := 3) (hκ a)) h4 hA
  · rintro (i | i) (j | j) hij
    · exact congrArg Sum.inl (ULift.ext _ _ (Fin.ext (hβ hij)))
    · exact absurd hij.symm (j.2 i.down i.down.2)
    · exact absurd hij (i.2 j.down j.down.2)
    · exact congrArg Sum.inr (Subtype.ext hij)
  · rintro (i | j)
    · exact succ_succ_le_target (r := 3) (hκ (β i.down))
    · exact le_rfl

/-- The relation `χ → (χ,5)⁴` fails for singular `χ`. -/
theorem isRegular_of_quartets {χ : Cardinal.{u}} (h0 : ℵ₀ ≤ χ) (h : Arrow χ 4 (tg (J := PUnit.{u + 1}) χ 5)) : χ.IsRegular := by
  rcases isRegular_or_isSingular h0 with hr | hs
  · exact hr
  · exact absurd (arrow_mono_left (cantor χ).le h) (k7 χ (isSingular_iff.2 hs) PUnit (by simp))

/-- **The theorem of Zenodo 24715695**, with its hypotheses: `r ≥ 3`, all targets are larger than `r`, `lam` is any cardinal, and the palette is infinite, or some infinite target
`χ` satisfies `χ → (χ,5)⁴`. -/
theorem palette_or_quartet {r : ℕ} (hr : 3 ≤ r) (lam : Cardinal.{u}) {Γ : Type u} {κ : Γ → Cardinal.{u}} (hκ : ∀ a, (r : Cardinal.{u}) < κ a)
    (h : ℵ₀ ≤ #Γ ∨ ∃ b, ℵ₀ ≤ κ b ∧ Arrow (κ b) 4 (tg (J := PUnit.{u + 1}) (κ b) 5)) (hA : Arrow (2 ^ lam) (r + 1) fun a => κ a + 1) :
    Arrow lam r κ := by
  rcases h with hΓ | ⟨b, hb, hq⟩
  · rcases lt_or_ge lam ℵ₀ with hlam | hlam
    · exact absurd hA (not_arrow_of_finite (two_pow_lt_aleph0 hlam) hΓ fun a => succ_succ_le_target (hκ a))
    · rcases hr.eq_or_lt with rfl | h4
      · exact three_infinite_palette hlam hΓ (by exact_mod_cast hκ) hA
      · exact large_exponent h4 hlam ((natCast_lt_aleph0 (n := 2)).le.trans hΓ) hκ hA
  · -- a distinguished target
    rcases lt_or_ge lam ℵ₀ with hlam | hlam
    · exact absurd hA (not_arrow_const b (((two_pow_lt_aleph0 hlam).trans_le hb).trans_le (self_le_add_right _ _)) fun a => succ_le_target' (hκ a))
    rcases lt_or_ge #Γ 2 with h1 | hΓ
    · -- one colour
      have hsub : ∀ a, a = b := fun a => by
        by_contra hab
        exact absurd ((two_le_iff' b).2 ⟨a, hab⟩) (not_le.2 h1)
      have hbl : κ b ≤ lam := by
        by_contra h2
        push Not at h2
        -- `κ b ≤ 2 ^ lam`, because there is a homogeneous set
        obtain ⟨i, H, hH, -⟩ := hA (2 ^ lam : Cardinal.{u}).out (mk_out _) fun _ => b
        have h3 : κ b ≤ 2 ^ lam := by
          have := (mk_set_le H).trans (mk_out _).le
          rw [hH, hsub i] at this
          exact (self_le_add_right _ _).trans this
        refine k5 3 (by norm_num) lam hlam PUnit (by simp) (Arrow.mono (ν := tg (κ b) 5) ?_ (arrow_mono_left h3 hq))
        rintro (_ | j)
        · exact Order.succ_le_of_lt h2
        · exact le_rfl
      refine arrow_of_le (mk_out lam) fun f => ⟨b, univ, by rwa [mk_univ, mk_out], fun s _ _ => hsub _⟩
    · rcases hr.eq_or_lt with rfl | h4
      · by_contra h
        by_cases hle : ∀ a, κ a ≤ lam
        · exact k1three lam hlam Γ κ hΓ (by exact_mod_cast hκ) hle (Or.inr ⟨b, isRegular_of_quartets hb hq⟩) h hA
        · push Not at hle
          obtain ⟨a₁, ha⟩ := hle
          exact step_of_large k5 (by norm_num) hlam hΓ hκ ha hA
      · exact large_exponent h4 hlam hΓ hκ hA

/-- One target `ℵ₀` is enough for `r ≥ 3`. -/
theorem countable_target {r : ℕ} (hr : 3 ≤ r) (lam : Cardinal.{u}) {Γ : Type u} {κ : Γ → Cardinal.{u}} (hκ : ∀ a, (r : Cardinal.{u}) < κ a)
    {b : Γ} (hb : κ b = ℵ₀) (hA : Arrow (2 ^ lam) (r + 1) fun a => κ a + 1) : Arrow lam r κ := by
  refine palette_or_quartet hr lam hκ (Or.inr ⟨b, hb.ge, ?_⟩) hA
  rw [hb]
  refine Arrow.mono ?_ (ramsey 4 (F := Option PUnit.{u + 1}) (lt_aleph0_of_finite _))
  rintro (_ | j)
  · exact le_rfl
  · exact (natCast_lt_aleph0 (n := 5)).le

/-- **The theorem of Zenodo 24731188**: `r = 2`, infinitely many colours besides `a₁`, and an infinite target `χ = κ a₁` which is regular, or larger than `lam`, or equal to `lam`
with `cf χ ≤ 2^γ`. (In the first case the preprint asks that the other targets are finite. This is not needed.) -/
theorem pairs_three_cases {lam : Cardinal.{u}} {Γ : Type u} {κ : Γ → Cardinal.{u}} (hκ : ∀ a, 2 < κ a) {a₁ : Γ} (hF : ℵ₀ ≤ #{a // a ≠ a₁}) (h1 : ℵ₀ ≤ κ a₁)
    (h : (κ a₁).IsRegular ∨ lam < κ a₁ ∨ lam = κ a₁ ∧ (κ a₁).ord.cof ≤ 2 ^ #{a // a ≠ a₁}) (hA : Arrow (2 ^ lam) 3 fun a => κ a + 1) : Arrow lam 2 κ := by
  have hr3 : ∀ a, ((3 : ℕ) : Cardinal.{u}) ≤ κ a + 1 := fun a => succ_le_target' (r := 2) (hκ a)
  rcases lt_or_ge lam ℵ₀ with hlam | hlam
  · exact absurd hA (not_arrow_const a₁ (((two_pow_lt_aleph0 hlam).trans_le h1).trans_le (self_le_add_right _ _)) hr3)
  have hΓ : 2 ≤ #Γ := (natCast_lt_aleph0 (n := 2)).le.trans (hF.trans (mk_subtype_le _))
  by_contra hn
  by_cases hle : ∀ a, κ a ≤ lam
  swap
  · push Not at hle
    obtain ⟨a₂, ha⟩ := hle
    exact step_of_large k5 le_rfl hlam hΓ (r := 2) hκ ha hA
  rcases h with h | h | ⟨rfl, h⟩
  · exact step_two_regular k2 hlam hκ hle h hF hn hA
  · exact absurd h (not_lt.2 (hle a₁))
  · exact not_arrow_of_tg a₁ (J := {a // a ≠ a₁}) Subtype.val_injective (fun j => j.2) (self_le_add_right _ _)
      (fun j => succ_succ_le_target (r := 2) (hκ j.1)) hr3 (k3 _ h1 _ h) hA

/-- **Part (1) of the theorem of Zenodo 24731328**: `r = 3` and two infinite targets, or `r ≥ 4`. (In the second case the preprint asks for an infinite target.) -/
theorem two_infinite_or_large {r : ℕ} {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {Γ : Type u} (hΓ : 2 ≤ #Γ) {κ : Γ → Cardinal.{u}}
    (hκ : ∀ a, (r : Cardinal.{u}) < κ a) (h : (r = 3 ∧ ∃ a b, a ≠ b ∧ ℵ₀ ≤ κ a ∧ ℵ₀ ≤ κ b) ∨ 4 ≤ r) (hA : Arrow (2 ^ lam) (r + 1) fun a => κ a + 1) :
    Arrow lam r κ := by
  rcases h with ⟨rfl, h⟩ | h
  · by_contra hn
    by_cases hle : ∀ a, κ a ≤ lam
    · exact k1three lam hlam Γ κ hΓ (by exact_mod_cast hκ) hle (Or.inl h) hn hA
    · push Not at hle
      obtain ⟨a₁, ha⟩ := hle
      exact step_of_large k5 (by norm_num) hlam hΓ hκ ha hA
  · exact large_exponent h hlam hΓ hκ hA

/-- **What is left.** In a counterexample to the statement of problem 1167 every infinite target is singular and at most `lam`, there is at least one infinite target, and

* either `r = 3`, there are finitely many colours, and exactly one target is infinite;
* or `r = 2`, and there are infinitely many colours or at least two infinite targets. -/
theorem remaining_cases {r : ℕ} (hr : 2 ≤ r) {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {Γ : Type u} (hΓ : 2 ≤ #Γ) {κ : Γ → Cardinal.{u}}
    (hκ : ∀ a, (r : Cardinal.{u}) < κ a) (hA : Arrow (2 ^ lam) (r + 1) fun a => κ a + 1) (h : ¬ Arrow lam r κ) :
    (∀ a, κ a ≤ lam) ∧ ∃ a₁, ℵ₀ ≤ κ a₁ ∧ (∀ a, ℵ₀ ≤ κ a → Singular (κ a)) ∧
      ((r = 3 ∧ #Γ < ℵ₀ ∧ ∀ a ≠ a₁, κ a < ℵ₀) ∨ (r = 2 ∧ (ℵ₀ ≤ #Γ ∨ ∃ a ≠ a₁, ℵ₀ ≤ κ a))) := by
  have hle : ∀ a, κ a ≤ lam := fun a => by
    by_contra ha
    exact step_of_large k5 hr hlam hΓ hκ (not_le.1 ha) hA
  refine ⟨hle, ?_⟩
  obtain ⟨a₁, h1⟩ : ∃ a₁, ℵ₀ ≤ κ a₁ := by
    by_contra hI
    push Not at hI
    exact k1fin r hr lam hlam Γ κ hΓ hκ hI h hA
  have hr4 : ¬ 4 ≤ r := fun h4 => h (large_exponent h4 hlam hΓ hκ hA)
  rcases (by omega : r = 2 ∨ r = 3) with rfl | rfl
  · have hfin : ℵ₀ ≤ #Γ ∨ ∃ a ≠ a₁, ℵ₀ ≤ κ a := by
      by_contra hc
      push Not at hc
      obtain ⟨b, hb⟩ := (two_le_iff' a₁).1 hΓ
      exact h (arrow_two_of_finite hlam hb (hle a₁) hc.2 ((mk_subtype_le _).trans_lt hc.1))
    refine ⟨a₁, h1, fun a ha => ?_, Or.inr ⟨rfl, hfin⟩⟩
    rcases isRegular_or_isSingular ha with hreg | hs
    · by_cases h2 : ∃ b ≠ a, ℵ₀ ≤ κ b
      · obtain ⟨b, hba, hb⟩ := h2
        exact absurd hA (k1two lam hlam Γ κ (by exact_mod_cast hκ) hle ⟨a, b, hba.symm, hreg, hb⟩ h)
      · push Not at h2
        have h3 : a₁ = a := by
          by_contra h3
          exact absurd h1 (not_le.2 (h2 a₁ h3))
        subst h3
        have h4 : ℵ₀ ≤ #Γ := hfin.resolve_right fun ⟨b, hb, hb'⟩ => absurd hb' (not_le.2 (h2 b hb))
        have hF : ℵ₀ ≤ #{b // b ≠ a₁} := by
          have : Infinite Γ := infinite_iff.2 h4
          exact infinite_iff.1 (Set.Infinite.to_subtype ((Set.finite_singleton a₁).infinite_compl))
        exact absurd hA (step_two_regular k2 hlam (by exact_mod_cast hκ) hle hreg hF h)
    · exact isSingular_iff.2 hs
  · have hκ' : ∀ a, 3 < κ a := by exact_mod_cast hκ
    refine ⟨a₁, h1, fun a ha => ?_, Or.inl ⟨rfl, ?_, fun a hne => ?_⟩⟩
    · rcases isRegular_or_isSingular ha with hreg | hs
      · exact absurd hA (k1three lam hlam Γ κ hΓ hκ' hle (Or.inr ⟨a, hreg⟩) h)
      · exact isSingular_iff.2 hs
    · by_contra hc
      exact h (three_infinite_palette hlam (not_lt.1 hc) hκ' hA)
    · by_contra hc
      exact k1three lam hlam Γ κ hΓ hκ' hle (Or.inl ⟨a, a₁, hne, not_lt.1 hc, h1⟩) h hA

/-- If `2^λ → (λ,(4)_J)³` with at least one colour in `J`, then `2^ρ < 2^λ` for all `ρ < λ`: otherwise (K5), `2^ρ ↛ (ρ⁺,4)³`, is a contradiction. -/
theorem two_pow_lt_of_arrow {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {J : Type u} (j : J) (hA : Arrow (2 ^ lam) 3 (tg (J := J) lam 4)) {ρ : Cardinal.{u}}
    (hρ : ρ < lam) : (2 : Cardinal.{u}) ^ ρ < 2 ^ lam := by
  rcases lt_or_ge ρ ℵ₀ with h0 | h0
  · exact (two_pow_lt_aleph0 h0).trans_le (hlam.trans (cantor lam).le)
  by_contra hc
  refine not_arrow_of_tg (none : Option J) (J := PUnit.{u + 1}) (e := fun _ => some j) (fun _ _ _ => rfl) (fun _ => by simp) (ν := tg lam 4) (Order.succ_le_of_lt hρ)
    (fun _ => ?_) ?_ (k5 2 le_rfl ρ h0 PUnit (by simp)) (arrow_mono_left (not_lt.1 hc) hA)
  · exact (by norm_num : ((2 + 2 : ℕ) : Cardinal.{u}) = 4).le
  · rintro (_ | i)
    · exact (natCast_lt_aleph0 (n := 3)).le.trans hlam
    · exact (by exact_mod_cast (by norm_num : (3 : ℕ) ≤ 4) : ((3 : ℕ) : Cardinal.{u}) ≤ 4)

/-- **The parameters of our model.** If `2^λ → (λ,(4)_J)³` and `λ ↛ (λ,(3)_J)²` with infinitely many colours `J`, then `λ` is singular, `2^#J < cf λ`, and
`2^ρ < 2^λ` for all `ρ < λ`. -/
theorem counterexample_shape {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {J : Type u} (hJ : ℵ₀ ≤ #J)
    (hA : Arrow (2 ^ lam) 3 (tg (J := J) lam 4)) (h : ¬ Arrow lam 2 (tg (J := J) lam 3)) :
    Singular lam ∧ 2 ^ #J < lam.ord.cof ∧ ∀ ρ < lam, (2 : Cardinal.{u}) ^ ρ < 2 ^ lam := by
  have hκ : ∀ a, 2 < tg (J := J) lam 3 a := by
    rintro (_ | j)
    · exact (natCast_lt_aleph0 (n := 2)).trans_le hlam
    · exact (by exact_mod_cast (by norm_num : (2 : ℕ) < 3) : (2 : Cardinal.{u}) < 3)
  have hA' : Arrow (2 ^ lam) 3 fun a => tg (J := J) lam 3 a + 1 := by
    refine Arrow.mono ?_ hA
    rintro (_ | j)
    · exact (add_one_eq hlam).le
    · exact (by norm_num : (3 : Cardinal.{u}) + 1 = 4).le
  have hF : #{a : Option J // a ≠ none} = #J := by
    classical
    exact mk_congr
      { toFun := fun a => a.1.get (Option.isSome_iff_ne_none.2 a.2)
        invFun := fun j => ⟨some j, by simp⟩
        left_inv := fun a => Subtype.ext (by simp)
        right_inv := fun j => by simp }
  have h2 := fun h' => h (pairs_three_cases (lam := lam) hκ (a₁ := none) (by rwa [hF]) hlam h' hA')
  rw [hF] at h2
  simp only [tg, Option.elim, true_and, lt_self_iff_false] at h2
  have h3 : ¬ lam.IsRegular ∧ 2 ^ #J < lam.ord.cof := by
    constructor
    · exact fun hreg => h2 (Or.inl hreg)
    · by_contra hc
      exact h2 (Or.inr (Or.inr (not_lt.1 hc)))
  obtain ⟨j⟩ : Nonempty J := mk_ne_zero_iff.1 (aleph0_pos.trans_le hJ).ne'
  exact ⟨isSingular_iff.2 ((isRegular_or_isSingular hlam).resolve_left h3.1), h3.2, fun ρ hρ => two_pow_lt_of_arrow hlam j hA hρ⟩

/-- The second part follows from the positive relation alone. -/
theorem cof_gt_of_arrow {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {J : Type u} (hA : Arrow (2 ^ lam) 3 (tg (J := J) lam 4)) : 2 ^ #J < lam.ord.cof :=
  not_le.1 fun h => k3 lam hlam J h hA

/-- **The model `W`.** If `PhiW K L` is true, then `λ = #L` is singular, `2^ω < cf λ`, and `2^ρ < 2^λ` for all `ρ < λ`. So `W` is outside the three cases of `pairs_three_cases`. -/
theorem shape_of_holds {K L : Type u} [LinearOrder L] (h : (PhiW K L).Holds) :
    Singular #L ∧ 2 ^ (ℵ₀ : Cardinal.{u}) < (#L).ord.cof ∧ ∀ ρ < #L, (2 : Cardinal.{u}) ^ ρ < 2 ^ #L := by
  obtain ⟨hinf, hwf, hsmall, hneg, hpos, hrows⟩ := h
  have := infinite_of_holds hinf
  have := wf_of_holds hwf
  have h1 := counterexample_shape (lam := #L) (aleph0_le_mk L) (J := ULift.{u} ℕ) (by simp) (arrow_mono_left (mk_le_of_holds hrows) (arrow_of_holds hpos))
    (not_arrow_of_holds hsmall hneg)
  rwa [show #(ULift.{u} ℕ) = ℵ₀ by simp] at h1

/-- Theorem 3 of Part II of the supplement: `□_κ` is assumed only for the singular `κ` whose cofinality is the successor of a singular cardinal. -/
theorem statement_of_gch_of_weak_square (hG : GCH.{u}) (hsq : ∀ κ τ : Cardinal.{u}, Singular κ → Singular τ → κ.ord.cof = Order.succ τ → Square κ) : Statement.{u} :=
  statement_of_facts hG k1big k1fin k1three k1two k2 k3 k3' k5 k6 k7
    fun κ τ hκ hτ hcf _ hJ => not_arrow_of_square hκ hτ hcf (hG τ hτ.1) (hsq κ τ hκ hτ hcf) hJ

end Erdos1167.KnownCases
