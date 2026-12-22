import Erdos1167.Delta

/-!
# Negative stepping up, first part: (K1) for exponent `3`, (K2) and (K5)

Source: EHMR84, Lemma 24.1, pp. 132–136: condition a) for `r = 3`, relation (4) for `r = 3`, and relation (6). The colouring of the finite
subsets of `Λ → Bool` is defined from the colouring `f` of the finite subsets of `Λ` by means of `δ`; see `Delta.lean`.
-/

open Cardinal Set
universe u
namespace Erdos1167
open Delta

namespace StepUpA
variable {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ] [Nonempty Λ] {Γ : Type u} {f : Finset Λ → Γ} {i : Γ} {c : Cardinal.{u}}
  {r : ℕ} {X : Set (Pt Λ)}

/-- `[X]^{r+1} ⊆ I*_i` is impossible if `|X| = c + 1` and all homogeneous sets of `f` in the colour `i` are smaller than `c`. -/
theorem star_case (hr : 2 ≤ r) (hrc : (r : Cardinal.{u}) ≤ c) (hf : ∀ H : Set Λ, Hom r H (fun s => f s = i) → #H < c)
    (hX : #X = c + 1) (h : Hom (r + 1) X fun s => Up (s : Set (Pt Λ)) ∧ f (delta s) = i) : False :=
  not_hom_star hf hX (.inl (Hom.up (by omega) (by rw [hX]; push_cast; gcongr) (h.imp fun s _ _ hs => hs.1)))
    (h.imp fun s _ _ hs => hs.2)

/-- The case `ξ = 0` in the proofs of (2) under a) and of (4): `c` is regular and `[X]^{r+1} ∩ K(0, 1) = ∅`. -/
theorem regular_case (hr : 2 ≤ r) (hc : c.IsRegular) (hf : ∀ H : Set Λ, Hom r H (fun s => f s = i) → #H < c)
    (hX : #X = c + 1) (h01 : Hom (r + 1) X fun s => ¬ K [false, true] s)
    (h : Hom (r + 1) X fun s => Mono (s : Set (Pt Λ)) → Up (s : Set (Pt Λ)) → f (delta s) = i) : False := by
  have hc1 : c + 1 = c := add_one_eq hc.aleph0_le
  have hinf : X.Infinite := by
    rw [← infinite_coe_iff, infinite_iff, hX, hc1]; exact hc.aleph0_le
  obtain ⟨Y, hYX, hcY, hY⟩ := lemma_23_5 hinf (.inl ⟨by omega, h01⟩)
  obtain ⟨Z, hZY, hcZ, hZ⟩ := lemma_23_6 hY (by rw [hcY, hX, hc1]; exact hc)
  exact not_hom_star hf (hcZ.trans (hcY.trans hX)) (.inl hZ) fun s hs hsZ =>
    h s hs (hsZ.trans (hZY.trans hYX)) (hY.subset (hsZ.trans hZY)) (hZ.subset hsZ)

theorem not_const_01 : ¬ Const [false, true] := not_const (by simp) (by simp)
theorem not_const_10 : ¬ Const [true, false] := not_const (by simp) (by simp)

theorem nonempty_toType {lam : Cardinal.{u}} (h : ℵ₀ ≤ lam) : Nonempty lam.ord.ToType := by
  rw [← mk_ne_zero_iff, mk_ord_toType]
  exact (aleph0_pos.trans_le h).ne'

theorem mk_pt_toType (lam : Cardinal.{u}) : #(Pt lam.ord.ToType) = 2 ^ lam := by rw [mk_pt, mk_ord_toType]

end StepUpA

open StepUpA

/-- (K1) for `r = 2`: EHMR84, Lemma 24.1, relation (2) under condition a), for the exponent `3`. -/
theorem k1two : K1two.{u} := by
  classical
  rintro lam hlam Γ κ h2 - ⟨a, b, hab, ha, hb⟩ hA
  have := nonempty_toType hlam
  obtain ⟨f, hf⟩ := exists_coloring hA (mk_ord_toType lam)
  refine not_arrow_of_coloring (mk_pt_toType lam) (fun s => if K [false, true] s then b else
    if Mono (s : Set (Pt lam.ord.ToType)) ∧ Up (s : Set (Pt lam.ord.ToType)) then f (delta s) else a) fun c X hX h => ?_
  by_cases hca : c = a
  · subst hca
    refine regular_case le_rfl ha (hf c) hX (fun s hs hsX hK => ?_) fun s hs hsX hm hu => ?_
    · have h1 := h s hs hsX
      simp only [hK, ite_true] at h1
      exact hab h1.symm
    · have h1 := h s hs hsX
      have hK : ¬ K [false, true] s := fun hK => not_const_01 (hK.const hm)
      simpa only [hK, hm, hu, ite_false, and_self, ite_true] using h1
  by_cases hcb : c = b
  · subst hcb
    have hinf : X.Infinite := by
      rw [← infinite_coe_iff, infinite_iff, hX]; exact hb.trans (self_le_add_right _ _)
    have h10 : Hom 3 X fun s => ¬ K [true, false] s := fun s hs hsX hK => by
      have h1 := h s hs hsX
      have hK' : ¬ K [false, true] s := fun hK' => absurd (hK'.eq hK rfl) (by simp)
      have hm : ¬ Mono (s : Set (Pt lam.ord.ToType)) := fun hm => not_const_10 (hK.const hm)
      simp only [hK', hm, ite_false, false_and] at h1
      exact hca h1.symm
    obtain ⟨Y, hYX, hcY, hY⟩ := lemma_23_5 hinf (.inr (.inl ⟨le_rfl, h10⟩))
    refine star_case le_rfl (by exact_mod_cast (h2 c).le) (hf c) (hcY.trans hX) fun s hs hsY => ?_
    have hm := hY.subset hsY
    have h1 := h s hs (hsY.trans hYX)
    have hK : ¬ K [false, true] s := fun hK => not_const_01 (hK.const hm)
    simp only [hK, hm, ite_false, true_and] at h1
    split_ifs at h1 with hu
    · exact ⟨hu, h1⟩
    · exact absurd h1.symm hca
  · refine star_case le_rfl (by exact_mod_cast (h2 c).le) (hf c) hX fun s hs hsX => ?_
    have h1 := h s hs hsX
    dsimp only at h1
    split_ifs at h1 with hK hu
    · exact absurd h1.symm hcb
    · exact ⟨hu.2, h1⟩
    · exact absurd h1.symm hca

/-- (K2): EHMR84, Lemma 24.1, relation (4) for the exponent `3`. -/
theorem k2 : K2.{u} := by
  classical
  rintro lam hlam Γ κ h2 - ⟨a, ha⟩ hA
  have := nonempty_toType hlam
  obtain ⟨f, hf⟩ := exists_coloring hA (mk_ord_toType lam)
  refine not_arrow_of_coloring (mk_pt_toType lam) (fun s => if K [false, true] s then none else
    if Mono (s : Set (Pt lam.ord.ToType)) ∧ Up (s : Set (Pt lam.ord.ToType)) then some (f (delta s)) else some a) ?_
  rintro (_ | c) X hX h
  · have h1 : Hom 3 X (K [false, true]) := fun s hs hsX => by
      by_contra hK
      have h1 := h s hs hsX
      simp only [hK, ite_false] at h1
      split_ifs at h1
    exact not_const_01 (lemma_23_2 (by rw [hX]; norm_num) h1)
  · by_cases hca : c = a
    · subst hca
      refine regular_case le_rfl ha (hf c) hX (fun s hs hsX hK => ?_) fun s hs hsX hm hu => ?_
      · have h1 := h s hs hsX
        simp [hK] at h1
      · have h1 := h s hs hsX
        have hK : ¬ K [false, true] s := fun hK => not_const_01 (hK.const hm)
        simpa only [hK, hm, hu, ite_false, and_self, ite_true, Option.some.injEq] using h1
    · refine star_case le_rfl (by exact_mod_cast (h2 c).le) (hf c) hX fun s hs hsX => ?_
      have h1 := h s hs hsX
      dsimp only at h1
      split_ifs at h1 with hK hu
      · exact ⟨hu.2, Option.some.inj h1⟩
      · exact absurd (Option.some.inj h1).symm hca

/-- (K5): EHMR84, Lemma 24.1, relation (6). -/
theorem k5 : K5.{u} := by
  classical
  intro r hr lam hlam J hJ
  have := nonempty_toType hlam
  obtain ⟨j⟩ : Nonempty J := mk_ne_zero_iff.1 (by rw [hJ]; exact one_ne_zero)
  have hreg := isRegular_succ hlam
  refine not_arrow_of_coloring (mk_pt_toType lam) (fun s => if K [false, true] s then some j else none) ?_
  rintro (_ | i) X hX h
  · have hX' : #X = Order.succ lam := hX
    refine regular_case (f := fun _ : Finset lam.ord.ToType => PUnit.unit) (i := PUnit.unit) hr hreg (fun H _ => ?_)
      (by rw [hX', add_one_eq hreg.aleph0_le]) (fun s hs hsX hK => ?_) fun _ _ _ _ _ => rfl
    · exact Order.lt_succ_iff.2 ((mk_set_le H).trans (mk_ord_toType lam).le)
    · have h1 := h s hs hsX
      simp [hK] at h1
  · have hX' : #X = ((r + 2 : ℕ) : Cardinal.{u}) := hX
    refine not_const_01 (lemma_23_2 (r := r + 1) (by rw [hX']) fun s hs hsX => ?_)
    by_contra hK
    have h1 := h s hs hsX
    simp [hK] at h1

end Erdos1167
