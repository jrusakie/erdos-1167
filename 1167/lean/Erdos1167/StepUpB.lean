import Erdos1167.StepUpA
import Erdos1167.StepSimple

/-!
# Negative stepping up, second part: (K1) for the exponents `≥ 4` and for finite targets, and (K6)

Source: EHMR84, Lemma 24.1, pp. 132–136. The exponent `r` of the book is `r + 1` here. The colouring of the finite subsets of `Λ → Bool`
is defined from the colouring `f` of the finite subsets of `Λ` by means of `δ`; see `Delta.lean`.

* `StepUpB.cond_b`, `StepUpB.cond_c`, `StepUpB.cond_d`: relation (2) under the conditions b), c), d).
* `StepUpB.rel_three`: relation (3), for every exponent `r + 1 ≥ 4`. The extra colours stand for the non-constant sequences `η(u)` and
  `ζ(δ(u))`.
* `k1fin` is condition e), p. 135. There are infinitely many colours by Ramsey's theorem (`StepUpB.infinite_colours`). For `r ≥ 3` they
  absorb the extra colours of relation (3) (`StepUpB.exists_absorb`). For `r = 2` one has `lam ≤ 2 ^ |Γ|` by the Erdős–Rado theorem
  (`StepUpB.le_two_pow`), and the fact (K3') is used in place of relation (5).
* `k1big` is d) and e), `k1three` is b) and c), and `k6` is relation (3) for the exponent `4`, with `6 + 2` extra colours.
-/

open Cardinal Set
universe u
namespace Erdos1167
open Delta StepUpA

namespace StepUpB

/-! ### Relation (2) under the conditions b), c), d): some target is infinite

Let `I*_c` be the set of all `u ∈ P₀` such that `δ(u)` has the colour `c`. In all three cases `u` gets the colour `c ≠ a, b` iff `u ∈ I*_c`,
the colour `b` iff `u ∈ B ∪ I*_b`, and otherwise the colour `a`. Here `B` is `K(0, 1, 0)` in b), `K(0, 1) ∪ P(0, 1)` in c), and
`K(0, 1, 0) ∪ P(0, 1, 0)` in d). -/

/-- EHMR84, Lemma 24.1, relation (2) under condition b) (the exponent `r` of the book is `r + 1`). -/
theorem cond_b (r : ℕ) (hr : 3 ≤ r) (lam : Cardinal.{u}) (hlam : ℵ₀ ≤ lam) (Γ : Type u) (κ : Γ → Cardinal.{u})
    (h2 : ∀ a, (r : Cardinal.{u}) < κ a) (a b : Γ) (hab : a ≠ b) (ha : (κ a).IsRegular) (hA : ¬ Arrow lam r κ) :
    ¬ Arrow (2 ^ lam) (r + 1) fun a => κ a + 1 := by
  classical
  have := nonempty_toType hlam
  have hn : ¬ Const [false, true, false] := not_const (by simp) (by simp)
  obtain ⟨f, hf⟩ := exists_coloring hA (mk_ord_toType lam)
  refine not_arrow_of_coloring (mk_pt_toType lam) (fun s => if K [false, true, false] s then b else
    if Mono (s : Set (Pt lam.ord.ToType)) ∧ Up (s : Set (Pt lam.ord.ToType)) then f (delta s) else a) fun c X hX h => ?_
  by_cases hca : c = a
  · subst hca
    have hc1 : κ c + 1 = κ c := add_one_eq ha.aleph0_le
    have hinf : X.Infinite := by
      rw [← infinite_coe_iff, infinite_iff, hX, hc1]; exact ha.aleph0_le
    obtain ⟨Y, hYX, hcY, hY⟩ := lemma_23_5 (r := r + 1) hinf (.inr (.inr ⟨by omega, fun s hs hsX hK => by
      have h1 := h s hs hsX
      simp only [hK, ite_true] at h1
      exact hab h1.symm⟩))
    obtain ⟨Z, hZY, hcZ, hZ⟩ := lemma_23_6 hY (by rw [hcY, hX, hc1]; exact ha)
    refine star_case (by omega) (h2 c).le (hf c) (hcZ.trans (hcY.trans hX)) fun s hs hsZ => ⟨hZ.subset hsZ, ?_⟩
    have hm := hY.subset (hsZ.trans hZY)
    have hu := hZ.subset hsZ
    have hK : ¬ K [false, true, false] s := fun hK => hn (hK.const hm)
    have h1 := h s hs (hsZ.trans (hZY.trans hYX))
    simpa only [hK, hm, hu, ite_false, and_self, ite_true] using h1
  by_cases hcb : c = b
  · subst hcb
    have hXr : ((r + 1 + 1 : ℕ) : Cardinal.{u}) ≤ #X := by
      have h3 : ((r + 1 : ℕ) : Cardinal.{u}) ≤ κ c := by push_cast; exact add_one_le_of_lt (h2 c)
      rw [hX, Nat.cast_succ]; gcongr
    have h3 : Hom (r + 1) X fun s => K [false, true, false] s ∨
        (Mono (s : Set (Pt lam.ord.ToType)) ∧ Up (s : Set (Pt lam.ord.ToType))) ∧ f (delta s) = c := fun s hs hsX => by
      have h1 := h s hs hsX
      dsimp only at h1
      split_ifs at h1 with h2 h3
      · exact .inl h2
      · exact .inr ⟨h3, h1⟩
      · exact absurd h1.symm hca
    have hm : Mono X := lemma_23_3b (r := r + 1) (by omega) hXr (h3.imp fun s _ _ hs =>
      hs.elim .inr fun hs => .inl hs.1.1)
    refine star_case (by omega) (h2 c).le (hf c) hX fun s hs hsX => ?_
    rcases h3 s hs hsX with hK | h4
    · exact absurd (hK.const (hm.subset hsX)) hn
    · exact ⟨h4.1.2, h4.2⟩
  · refine star_case (by omega) (h2 c).le (hf c) hX fun s hs hsX => ?_
    have h1 := h s hs hsX
    dsimp only at h1
    split_ifs at h1 with hK hu
    · exact absurd h1.symm hcb
    · exact ⟨hu.2, h1⟩
    · exact absurd h1.symm hca

/-- EHMR84, Lemma 24.1, relation (2) under condition c) (the exponent `r` of the book is `r + 1`). -/
theorem cond_c (r : ℕ) (hr : 3 ≤ r) (lam : Cardinal.{u}) (hlam : ℵ₀ ≤ lam) (Γ : Type u) (κ : Γ → Cardinal.{u})
    (h2 : ∀ a, (r : Cardinal.{u}) < κ a) (a b : Γ) (hab : a ≠ b) (ha : ℵ₀ ≤ κ a) (hb : ℵ₀ ≤ κ b)
    (hA : ¬ Arrow lam r κ) : ¬ Arrow (2 ^ lam) (r + 1) fun a => κ a + 1 := by
  classical
  have := nonempty_toType hlam
  obtain ⟨f, hf⟩ := exists_coloring hA (mk_ord_toType lam)
  refine not_arrow_of_coloring (mk_pt_toType lam) (fun s => if K [false, true] s ∨ P [false, true] s then b else
    if Mono (s : Set (Pt lam.ord.ToType)) ∧ Up (s : Set (Pt lam.ord.ToType)) then f (delta s) else a) fun c X hX h => ?_
  -- on a set `Z` of size `κ c + 1` with `[Z]^{r+1} ⊆ P₀` the colour is the colour of `δ(u)`
  have key : ∀ Z ⊆ X, #Z = #X → Mono Z → Up Z → False := fun Z hZX hcZ hm hu => by
    refine star_case (by omega) (h2 c).le (hf c) (hcZ.trans hX) fun s hs hsZ => ⟨hu.subset hsZ, ?_⟩
    have hK : ¬ K [false, true] s := fun hK => not_const_01 (hK.const (hm.subset hsZ))
    have hP : ¬ P [false, true] s := fun hP => not_const_01 (hP.const (.inl (hu.subset hsZ)))
    have h1 := h s hs (hsZ.trans hZX)
    simpa only [hK, hP, hm.subset hsZ, hu.subset hsZ, or_self, ite_false, and_self, ite_true] using h1
  by_cases hca : c = a
  · subst hca
    have hinf : X.Infinite := by
      rw [← infinite_coe_iff, infinite_iff, hX]; exact ha.trans (self_le_add_right _ _)
    obtain ⟨Y, hYX, hcY, hY⟩ := lemma_23_5 (r := r + 1) hinf (.inl ⟨by omega, fun s hs hsX hK => by
      have h1 := h s hs hsX
      simp only [hK, true_or, ite_true] at h1
      exact hab h1.symm⟩)
    have hinfY : Y.Infinite := by
      rw [← infinite_coe_iff, infinite_iff, hcY, ← infinite_iff, infinite_coe_iff]; exact hinf
    obtain ⟨Z, hZY, hcZ, hZ⟩ := lemma_23_9 (r := r + 1) hinfY hY (.inl ⟨by omega, fun s hs hsY hP => by
      have h1 := h s hs (hsY.trans hYX)
      simp only [hP, or_true, ite_true] at h1
      exact hab h1.symm⟩)
    exact key Z (hZY.trans hYX) (hcZ.trans hcY) (hY.subset hZY) hZ
  by_cases hcb : c = b
  · subst hcb
    have hinf : X.Infinite := by
      rw [← infinite_coe_iff, infinite_iff, hX]; exact hb.trans (self_le_add_right _ _)
    obtain ⟨Y, hYX, hcY, hY⟩ := lemma_23_5 (r := r + 1) hinf (.inr (.inl ⟨by omega, fun s hs hsX hK => by
      have h1 := h s hs hsX
      have hK' : ¬ K [false, true] s := fun hK' => absurd (hK'.eq hK rfl) (by simp)
      have hm : ¬ Mono (s : Set (Pt lam.ord.ToType)) := fun hm => not_const_10 (hK.const hm)
      have hP : ¬ P [false, true] s := fun hP => hm hP.1
      simp only [hK', hP, hm, or_self, ite_false, false_and] at h1
      exact hca h1.symm⟩))
    have hinfY : Y.Infinite := by
      rw [← infinite_coe_iff, infinite_iff, hcY, ← infinite_iff, infinite_coe_iff]; exact hinf
    obtain ⟨Z, hZY, hcZ, hZ⟩ := lemma_23_9 (r := r + 1) hinfY hY (.inr (.inl ⟨by omega, fun s hs hsY hP => by
      have h1 := h s hs (hsY.trans hYX)
      have hK : ¬ K [false, true] s := fun hK => not_const_01 (hK.const hP.1)
      have hP' : ¬ P [false, true] s := fun hP' => absurd (hP'.eq hP rfl) (by simp)
      have hu : ¬ Up (s : Set (Pt lam.ord.ToType)) := fun hu => not_const_10 (hP.const (.inl hu))
      simp only [hK, hP', hu, or_self, ite_false, and_false] at h1
      exact hca h1.symm⟩))
    exact key Z (hZY.trans hYX) (hcZ.trans hcY) (hY.subset hZY) hZ
  · refine star_case (by omega) (h2 c).le (hf c) hX fun s hs hsX => ?_
    have h1 := h s hs hsX
    dsimp only at h1
    split_ifs at h1 with hK hu
    · exact absurd h1.symm hcb
    · exact ⟨hu.2, h1⟩
    · exact absurd h1.symm hca

/-- EHMR84, Lemma 24.1, relation (2) under condition d) (the exponent `r` of the book is `r + 1`). -/
theorem cond_d (r : ℕ) (hr : 4 ≤ r) (lam : Cardinal.{u}) (hlam : ℵ₀ ≤ lam) (Γ : Type u) (κ : Γ → Cardinal.{u})
    (h2 : ∀ a, (r : Cardinal.{u}) < κ a) (a b : Γ) (hab : a ≠ b) (ha : ℵ₀ ≤ κ a) (hA : ¬ Arrow lam r κ) :
    ¬ Arrow (2 ^ lam) (r + 1) fun a => κ a + 1 := by
  classical
  have := nonempty_toType hlam
  have hn : ¬ Const [false, true, false] := not_const (by simp) (by simp)
  obtain ⟨f, hf⟩ := exists_coloring hA (mk_ord_toType lam)
  refine not_arrow_of_coloring (mk_pt_toType lam) (fun s =>
    if K [false, true, false] s ∨ P [false, true, false] s then b else
    if Mono (s : Set (Pt lam.ord.ToType)) ∧ Up (s : Set (Pt lam.ord.ToType)) then f (delta s) else a) fun c X hX h => ?_
  by_cases hca : c = a
  · subst hca
    have hinf : X.Infinite := by
      rw [← infinite_coe_iff, infinite_iff, hX]; exact ha.trans (self_le_add_right _ _)
    obtain ⟨Y, hYX, hcY, hY⟩ := lemma_23_5 (r := r + 1) hinf (.inr (.inr ⟨by omega, fun s hs hsX hK => by
      have h1 := h s hs hsX
      simp only [hK, true_or, ite_true] at h1
      exact hab h1.symm⟩))
    have hinfY : Y.Infinite := by
      rw [← infinite_coe_iff, infinite_iff, hcY, ← infinite_iff, infinite_coe_iff]; exact hinf
    obtain ⟨Z, hZY, hcZ, hZ⟩ := lemma_23_9 (r := r + 1) hinfY hY (.inr (.inr (.inl ⟨by omega, fun s hs hsY hP => by
      have h1 := h s hs (hsY.trans hYX)
      simp only [hP, or_true, ite_true] at h1
      exact hab h1.symm⟩)))
    refine star_case (by omega) (h2 c).le (hf c) (hcZ.trans (hcY.trans hX)) fun s hs hsZ => ⟨hZ.subset hsZ, ?_⟩
    have hm := hY.subset (hsZ.trans hZY)
    have hu := hZ.subset hsZ
    have h1 := h s hs (hsZ.trans (hZY.trans hYX))
    have hK : ¬ K [false, true, false] s := fun hK => hn (hK.const hm)
    have hP : ¬ P [false, true, false] s := fun hP => hn (hP.const (.inl hu))
    simpa only [hK, hP, hm, hu, or_self, ite_false, and_self, ite_true] using h1
  by_cases hcb : c = b
  · subst hcb
    have hXr : ((r + 1 + 1 : ℕ) : Cardinal.{u}) ≤ #X := by
      have h3 : ((r + 1 : ℕ) : Cardinal.{u}) ≤ κ c := by push_cast; exact add_one_le_of_lt (h2 c)
      rw [hX, Nat.cast_succ]; gcongr
    have h3 : Hom (r + 1) X fun s => (K [false, true, false] s ∨ P [false, true, false] s) ∨
        (Mono (s : Set (Pt lam.ord.ToType)) ∧ Up (s : Set (Pt lam.ord.ToType))) ∧ f (delta s) = c := fun s hs hsX => by
      have h1 := h s hs hsX
      dsimp only at h1
      split_ifs at h1 with h2 h3
      · exact .inl h2
      · exact .inr ⟨h3, h1⟩
      · exact absurd h1.symm hca
    have hm : Mono X := lemma_23_3b (r := r + 1) (by omega) hXr (h3.imp fun s _ _ hs => by
      rcases hs with (hs | hs) | hs
      · exact .inr hs
      · exact .inl hs.1
      · exact .inl hs.1.1)
    have hud : Up X ∨ Down X := lemma_23_10 (r := r + 1) (by omega) hXr hm (h3.imp fun s _ hsX hs => by
      rcases hs with (hs | hs) | hs
      · exact absurd (hs.const (hm.subset hsX)) hn
      · exact .inr (.inr hs)
      · exact .inl hs.1.2)
    refine not_hom_star (hf c) hX hud (h3.imp fun s _ hsX hs => ?_)
    rcases hs with (hs | hs) | hs
    · exact absurd (hs.const (hm.subset hsX)) hn
    · exact absurd (hs.const (hud.imp (·.subset hsX) (·.subset hsX))) hn
    · exact hs.2
  · refine star_case (by omega) (h2 c).le (hf c) hX fun s hs hsX => ?_
    have h1 := h s hs hsX
    dsimp only at h1
    split_ifs at h1 with hK hu
    · exact absurd h1.symm hcb
    · exact ⟨hu.2, h1⟩
    · exact absurd h1.symm hca

/-! ### Relation (3) -/

/-- The sequence that decides whether `u` is in `P = P₀ ∪ P₁`: this is `η(u)` (on the left) if `u ∉ K`, and `ζ(δ(u))` (on the right) if
`u ∈ K`. -/
noncomputable def label {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ] [Nonempty Λ] (s : Finset (Pt Λ)) :
    List Bool ⊕ List Bool :=
  open Classical in if Const (eta s) then .inr (zeta s) else .inl (eta s)

/-- The non-constant sequences of length `r` (on the left) and `r - 1` (on the right): the extra colours in relation (3). -/
def Extra (r : ℕ) (k : List Bool ⊕ List Bool) : Prop :=
  k.elim (fun k => k.length = r ∧ ¬ Const k) fun k => k.length + 1 = r ∧ ¬ Const k

/-- If the sequence of `u` is not one of the extra colours, then `u ∈ P = P₀ ∪ P₁`. -/
theorem mem_P_of_not_extra {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ] [Nonempty Λ] {r : ℕ} {s : Finset (Pt Λ)}
    (hs : s.card = r + 1) (h : ¬ Extra r (label s)) :
    Mono (s : Set (Pt Λ)) ∧ (Up (s : Set (Pt Λ)) ∨ Down (s : Set (Pt Λ))) := by
  by_cases h1 : Const (eta s)
  · have hm := (const_eta s).1 h1
    refine ⟨hm, (const_zeta hm).1 ?_⟩
    by_contra h2
    rw [label, ite_eq_left h1] at h
    exact h ⟨by have := const_of_length_le_one.mt h2; rw [length_zeta, hs] at *; omega, h2⟩
  · rw [label, ite_eq_right h1] at h
    exact absurd ⟨by rw [length_eta, hs]; rfl, h1⟩ h

/-- EHMR84, Lemma 24.1, relation (3) (the exponent `r` of the book is `r + 1`). The set `E` of extra colours is given with a map `d` whose
range contains all non-constant sequences of length `r` and of length `r - 1`. -/
theorem rel_three {r : ℕ} (hr : 3 ≤ r) {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {Γ : Type u} {κ : Γ → Cardinal.{u}}
    (h2 : ∀ a, (r : Cardinal.{u}) < κ a) (hA : ¬ Arrow lam r κ) {E : Type u} (d : E → List Bool ⊕ List Bool)
    (hd : ∀ k, Extra r k → ∃ e, d e = k) :
    ¬ Arrow (2 ^ lam) (r + 1) fun a : E ⊕ Γ => a.elim (fun _ => ((r + 1 + 1 : ℕ) : Cardinal.{u})) fun a => κ a + 1 := by
  classical
  have := nonempty_toType hlam
  obtain ⟨f, hf⟩ := exists_coloring hA (mk_ord_toType lam)
  refine not_arrow_of_coloring (mk_pt_toType lam)
    (fun s => if h : Extra r (label s) then .inl (hd _ h).choose else .inr (f (delta s))) ?_
  rintro (e | a) X hX h
  · -- all `u ∈ [X]^{r+1}` have the same sequence `d e`
    have hX' : ((r + 1 + 1 : ℕ) : Cardinal.{u}) = #X := hX.symm
    have h1 : Hom (r + 1) X fun s => Extra r (label s) ∧ label s = d e := fun s hs hsX => by
      have h1 := h s hs hsX
      dsimp only at h1
      split_ifs at h1 with h3
      exact ⟨h3, by rw [← Sum.inl.inj h1, (hd _ h3).choose_spec]⟩
    obtain ⟨s, -, hsX, hs⟩ := exists_superset (t := ∅) (X := X) (r := r + 1) (by simp) (Nat.zero_le _)
      (hX' ▸ by exact_mod_cast Nat.le_succ _)
    have hE := (h1 s hs hsX).2 ▸ (h1 s hs hsX).1
    rcases hk : d e with k | k
    · rw [hk] at hE h1
      refine hE.2 (lemma_23_2 hX'.le (h1.imp fun s _ _ hs => ?_))
      have h3 := hs.2
      unfold label at h3
      split_ifs at h3
      rw [K, Sum.inl.inj h3]
    · rw [hk] at hE h1
      refine hE.2 (lemma_23_7 hX'.le (h1.imp fun s _ _ hs => ?_))
      have h3 := hs.2
      unfold label at h3
      split_ifs at h3 with h4
      exact ⟨(const_eta s).1 h4, by rw [Sum.inr.inj h3]⟩
  · have hX' : #X = κ a + 1 := hX
    have h1 : Hom (r + 1) X fun s => ¬ Extra r (label s) ∧ f (delta s) = a := fun s hs hsX => by
      have h1 := h s hs hsX
      dsimp only at h1
      split_ifs at h1 with h3
      exact ⟨h3, Sum.inr.inj h1⟩
    have hud := (lemma_23_4 (by omega) (by rw [hX']; push_cast; gcongr; exact (h2 a).le)
      (h1.imp fun s hsc _ hs => mem_P_of_not_extra hsc hs.1)).2
    exact not_hom_star (hf a) hX' hud (h1.imp fun s _ _ hs => hs.2)

/-- The eight non-constant sequences of length `3` and `2`. -/
def seq8 : Fin 8 → List Bool ⊕ List Bool :=
  ![.inl [false, false, true], .inl [false, true, false], .inl [false, true, true], .inl [true, false, false],
    .inl [true, false, true], .inl [true, true, false], .inr [false, true], .inr [true, false]]

theorem exists_seq8 (k : List Bool ⊕ List Bool) (hk : Extra 3 k) : ∃ i, seq8 i = k := by
  rcases k with k | k
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hk.1
    exact (by decide : ∀ a b c : Bool, ¬ (∃ v, ∀ x ∈ [a, b, c], x = v) → ∃ i, seq8 i = .inl [a, b, c]) a b c hk.2
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (Nat.succ_injective hk.1)
    exact (by decide : ∀ a b : Bool, ¬ (∃ v, ∀ x ∈ [a, b], x = v) → ∃ i, seq8 i = .inr [a, b]) a b hk.2

/-! ### Condition e): all targets are finite -/

/-- Monotonicity in the cardinal on the left. -/
theorem arrow_mono_left {μ μ' : Cardinal.{u}} {r : ℕ} {Γ : Type u} {ν : Γ → Cardinal.{u}} (h : μ ≤ μ')
    (hA : Arrow μ r ν) : Arrow μ' r ν := by
  classical
  intro A hA' f
  obtain ⟨e⟩ : Nonempty (μ.out ↪ A) := by rwa [← le_def, mk_out, hA']
  obtain ⟨i, H, hH, h1⟩ := hA μ.out (mk_out μ) fun s => f (s.image e)
  refine ⟨i, e '' H, by rw [mk_image_eq e.injective, hH], fun s hs hsH => ?_⟩
  obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hsH
  exact h1 t (by rwa [Finset.card_image_of_injective _ e.injective] at hs) ht

/-- Among infinitely many colours there is room for countably many new ones: `E ⊕ Γ` can be mapped injectively into `Γ` such that the
targets of the colours in `Γ` do not decrease (the rearrangement in EHMR84, p. 135, *Ad* e)). -/
theorem exists_absorb {Γ E : Type u} [Infinite Γ] [Countable E] (κ : Γ → Cardinal.{u}) :
    ∃ e : E ⊕ Γ → Γ, Function.Injective e ∧ ∀ a, κ a ≤ κ (e (.inr a)) := by
  -- a sequence `ξ` of different colours whose targets do not decrease
  obtain ⟨φ, hφ⟩ := (wellQuasiOrdered_le (α := Cardinal.{u})).exists_monotone_subseq
    fun n => κ (Infinite.natEmbedding Γ n)
  obtain ⟨i, hi⟩ := exists_injective_nat E
  obtain ⟨ξ, hξ, hmon⟩ : ∃ ξ : ℕ → Γ, Function.Injective ξ ∧ ∀ m n, m ≤ n → κ (ξ m) ≤ κ (ξ n) :=
    ⟨fun n => Infinite.natEmbedding Γ (φ n), (Infinite.natEmbedding Γ).injective.comp φ.injective, hφ⟩
  -- the colour `ξ n` goes to `ξ (2 n)`, the new colours go to the `ξ (2 n + 1)`
  have h1 : ∀ n, Function.extend ξ (fun n => ξ (2 * n)) id (ξ n) = ξ (2 * n) := hξ.extend_apply _ _
  have h2 : ∀ a, (¬ ∃ n, ξ n = a) → Function.extend ξ (fun n => ξ (2 * n)) id a = a :=
    fun a ha => Function.extend_apply' _ _ _ ha
  refine ⟨Sum.elim (fun x => ξ (2 * i x + 1)) (Function.extend ξ (fun n => ξ (2 * n)) id),
    Function.Injective.sumElim (fun x y h => hi (by have := hξ h; omega)) (fun a b h => ?_) fun x a h => ?_, fun a => ?_⟩
  · by_cases ha : ∃ n, ξ n = a <;> by_cases hb : ∃ n, ξ n = b
    · obtain ⟨m, rfl⟩ := ha
      obtain ⟨n, rfl⟩ := hb
      rw [h1, h1] at h
      have := hξ h
      rw [show m = n by omega]
    · obtain ⟨m, rfl⟩ := ha
      rw [h1, h2 b hb] at h
      exact absurd ⟨_, h⟩ hb
    · obtain ⟨n, rfl⟩ := hb
      rw [h1, h2 a ha] at h
      exact absurd ⟨_, h.symm⟩ ha
    · rwa [h2 a ha, h2 b hb] at h
  · by_cases ha : ∃ n, ξ n = a
    · obtain ⟨m, rfl⟩ := ha
      rw [h1] at h
      have := hξ h
      omega
    · rw [h2 a ha] at h
      exact ha ⟨_, h⟩
  · rw [Sum.elim_inr]
    by_cases ha : ∃ n, ξ n = a
    · obtain ⟨m, rfl⟩ := ha
      rw [h1]
      exact hmon _ _ (by omega)
    · rw [h2 a ha]

/-- By Ramsey's theorem there are infinitely many colours if all targets are finite. -/
theorem infinite_colours {r : ℕ} {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {Γ : Type u} [Nonempty Γ] {κ : Γ → Cardinal.{u}}
    (hκ : ∀ a, κ a < ℵ₀) (hA : ¬ Arrow lam r κ) : ℵ₀ ≤ #Γ := by
  by_contra! h
  exact hA (arrow_mono_left hlam ((ramsey r h).mono fun a => (hκ a).le))

/-- `lam ↛ (κ_a)²` with finite targets implies `lam ≤ 2 ^ |Γ|`, by the Erdős–Rado theorem. -/
theorem le_two_pow {lam : Cardinal.{u}} {Γ : Type u} (hΓ : ℵ₀ ≤ #Γ) {κ : Γ → Cardinal.{u}} (hκ : ∀ a, κ a < ℵ₀)
    (hA : ¬ Arrow lam 2 κ) : lam ≤ 2 ^ #Γ := by
  by_contra! h
  refine hA (arrow_of_le (mk_ord_toType lam) fun f => ?_)
  obtain ⟨H, hH, c, hc⟩ := erdos_rado 1 hΓ (W := lam.ord.ToType)
    (by rw [mk_ord_toType]; exact Order.succ_le_of_lt h) le_rfl f
  exact ⟨c, H, by rw [hH]; exact (hκ c).le.trans (hΓ.trans (Order.le_succ _)), fun s hs hsH => hc s hsH hs⟩

end StepUpB

open StepUpB

/-- (K1), all targets finite: EHMR84 Lemma 24.1, condition e). -/
theorem k1fin : K1fin.{u} := by
  intro r hr lam hlam Γ κ hΓ2 h2 hfin hA
  have : Nonempty Γ := mk_ne_zero_iff.1 (two_pos.trans_le hΓ2).ne'
  have hΓ := infinite_colours hlam hfin hA
  have h3 : ∀ a, ((r + 1 + 1 : ℕ) : Cardinal.{u}) ≤ κ a + 1 := fun a => by
    rw [Nat.cast_succ]; gcongr; push_cast; exact add_one_le_of_lt (h2 a)
  rcases hr.eq_or_lt with rfl | hr
  · -- the exponent `3`
    refine fun hc => k3' Γ hΓ ((arrow_mono_left (power_le_power_left two_ne_zero (le_two_pow hΓ hfin hA)) hc).mono
      fun a => le_trans (by norm_num) (h3 a))
  · -- the exponent `r + 1 ≥ 4`: relation (3), where the extra colours are two copies of all finite 0-1-sequences
    have : Infinite Γ := infinite_iff.2 hΓ
    obtain ⟨e, he, hκ⟩ := exists_absorb (E := ULift.{u} (List Bool ⊕ List Bool)) κ
    refine not_arrow_of_injective e he ?_ (fun a => ?_) (rel_three hr hlam h2 hA ULift.down fun k _ => ⟨⟨k⟩, rfl⟩)
    · rintro (x | a)
      · exact h3 _
      · exact add_le_add_left (hκ a) 1
    · exact le_trans (by exact_mod_cast Nat.le_succ _) (h3 a)

/-- (K1), `r ≥ 4`: EHMR84 Lemma 24.1, conditions d) and e). -/
theorem k1big : K1big.{u} := by
  intro r hr lam hlam Γ κ hΓ h2 _ hA
  by_cases h : ∃ a, ℵ₀ ≤ κ a
  · obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := (two_le_iff' a).1 hΓ
    exact cond_d r hr lam hlam Γ κ h2 a b hb.symm ha hA
  · push Not at h
    exact k1fin r (by omega) lam hlam Γ κ hΓ h2 h hA

/-- (K1), `r = 3`, and two targets are infinite or some infinite target is regular: EHMR84 Lemma 24.1, conditions b) and c). -/
theorem k1three : K1three.{u} := by
  rintro lam hlam Γ κ hΓ h2 - (⟨a, b, hab, ha, hb⟩ | ⟨a, ha⟩) hA
  · exact cond_c 3 le_rfl lam hlam Γ κ (by exact_mod_cast h2) a b hab ha hb hA
  · obtain ⟨b, hb⟩ := (two_le_iff' a).1 hΓ
    exact cond_b 3 le_rfl lam hlam Γ κ (by exact_mod_cast h2) a b hb.symm ha hA

/-- (K6): EHMR84 Lemma 24.1, relation (3), for the exponent `4`. -/
theorem k6 : K6.{u} := by
  intro lam hlam Γ κ h2 _ hA hc
  refine rel_three (r := 3) le_rfl hlam (by exact_mod_cast h2) hA (E := ULift.{u} (Fin 8)) (fun i => seq8 i.down)
    (fun k hk => ?_) ?_
  · obtain ⟨i, hi⟩ := exists_seq8 k hk
    exact ⟨⟨i⟩, hi⟩
  · rw [show ((3 + 1 + 1 : ℕ) : Cardinal.{u}) = 5 by norm_num]
    exact hc

end Erdos1167
