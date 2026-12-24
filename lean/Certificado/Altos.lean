import Certificado.Zigzag
import Certificado.Estrella

/-!
EHMR Lemma 24.1, cases c and d. Adapted from StepUpB of #1167
(092f3818, Apache 2.0, see NOTICE). The whole witness is definable.
-/
namespace Puente.Partition
open StdTypes Dlt Set
noncomputable section
variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ]
  {l : Ic M} {k : Γ → Ic M} {r : ℕ}

theorem not_const_01 : ¬ Dlt.Const [false,true] := Dlt.not_const (by simp) (by simp)
theorem not_const_10 : ¬ Dlt.Const [true,false] := Dlt.not_const (by simp) (by simp)

theorem via_points (f : Finset (Pt M l.V) → Γ) (df : Df M f)
    (h : ∀ i (X : Set (Pt M l.V)), Df M (fun x => x ∈ X) → Next k i ≤ countIn M X →
      Hom (r+1) X (fun s => f s = i) → False) : Fails l.exp (r+1) (Next k) :=
  Bad.fails (f := f) ⟨df,h⟩ (by rw [mk_pt,Ic.mk_V])

theorem cond_c (hr : 3 ≤ r) (hi : Ic.omega M ≤ l)
    (low : ∀ i, Ic.nat M (r+1) ≤ k i) (a b : Γ) (hab : a ≠ b)
    (ha : Ic.omega M ≤ k a) (hb : Ic.omega M ≤ k b) (hA : Fails l r k) :
    Fails l.exp (r+1) (Next k) := by
  classical
  have := l.V_pos hi
  obtain ⟨f,hf⟩ := hA
  have df := hf.1
  refine via_points (fun s => if K [false, true] s ∨ P [false, true] s then b else
    if Mono (s : Set (Pt M l.V)) ∧ Up (s : Set (Pt M l.V)) then f (delta s) else a) (by fun_prop) fun c X dx hX h => ?_
  -- on a set `Z` of size `κ c + 1` with `[Z]^{r+1} ⊆ P₀` the colour is the colour of `δ(u)`
  have key : ∀ Z ⊆ X, Df M (fun x => x ∈ Z) → countIn M Z = countIn M X → Mono Z → Up Z → False := fun Z hZX dz hcZ hm hu => by
    refine star_up (by omega) hf (low c) dz (hX.trans_eq hcZ.symm) fun s hs hsZ => ⟨hu.subset hsZ, ?_⟩
    have hK : ¬ K [false, true] s := fun hK => not_const_01 (hK.const (hm.subset hsZ))
    have hP : ¬ P [false, true] s := fun hP => not_const_01 (hP.const (.inl (hu.subset hsZ)))
    have h1 := h s hs (hsZ.trans hZX)
    simpa only [hK, hP, hm.subset hsZ, hu.subset hsZ, or_self, ite_false, and_self, ite_true] using h1
  by_cases hca : c = a
  · subst hca
    have hinf : Ic.omega M ≤ countIn M X := ha.trans ((Ic.le_plus _).trans hX)
    obtain ⟨Y, hYX, dy, hcY, hY⟩ := lemma_23_5 (r := r + 1) dx hinf (.inl ⟨by omega, fun s hs hsX hK => by
      have h1 := h s hs hsX
      simp only [hK, true_or, ite_true] at h1
      exact hab h1.symm⟩)
    have hinfY := hinf.trans_eq hcY.symm
    obtain ⟨Z, hZY, dz, hcZ, hZ⟩ := lemma_23_9 (r := r + 1) dy hinfY hY (.inl ⟨by omega, fun s hs hsY hP => by
      have h1 := h s hs (hsY.trans hYX)
      simp only [hP, or_true, ite_true] at h1
      exact hab h1.symm⟩)
    exact key Z (hZY.trans hYX) dz (hcZ.trans hcY) (hY.subset hZY) hZ
  by_cases hcb : c = b
  · subst hcb
    have hinf : Ic.omega M ≤ countIn M X := hb.trans ((Ic.le_plus _).trans hX)
    obtain ⟨Y, hYX, dy, hcY, hY⟩ := lemma_23_5 (r := r + 1) dx hinf (.inr (.inl ⟨by omega, fun s hs hsX hK => by
      have h1 := h s hs hsX
      have hK' : ¬ K [false, true] s := fun hK' => absurd (hK'.eq hK rfl) (by simp)
      have hm : ¬ Mono (s : Set (Pt M l.V)) := fun hm => not_const_10 (hK.const hm)
      have hP : ¬ P [false, true] s := fun hP => hm hP.1
      simp only [hK', hP, hm, or_self, ite_false, false_and] at h1
      exact hca h1.symm⟩))
    have hinfY := hinf.trans_eq hcY.symm
    obtain ⟨Z, hZY, dz, hcZ, hZ⟩ := lemma_23_9 (r := r + 1) dy hinfY hY (.inr (.inl ⟨by omega, fun s hs hsY hP => by
      have h1 := h s hs (hsY.trans hYX)
      have hK : ¬ K [false, true] s := fun hK => not_const_01 (hK.const hP.1)
      have hP' : ¬ P [false, true] s := fun hP' => absurd (hP'.eq hP rfl) (by simp)
      have hu : ¬ Up (s : Set (Pt M l.V)) := fun hu => not_const_10 (hP.const (.inl hu))
      simp only [hK, hP', hu, or_self, ite_false, and_false] at h1
      exact hca h1.symm⟩))
    exact key Z (hZY.trans hYX) dz (hcZ.trans hcY) (hY.subset hZY) hZ
  · refine star_up (by omega) hf (low c) dx hX fun s hs hsX => ?_
    have h1 := h s hs hsX
    dsimp only at h1
    split_ifs at h1 with hK hu
    · exact absurd h1.symm hcb
    · exact ⟨hu.2, h1⟩
    · exact absurd h1.symm hca

theorem cond_d (hr : 4 ≤ r) (hi : Ic.omega M ≤ l)
    (low : ∀ i, Ic.nat M (r+1) ≤ k i) (a b : Γ) (hab : a ≠ b)
    (ha : Ic.omega M ≤ k a) (hA : Fails l r k) :
    Fails l.exp (r+1) (Next k) := by
  classical
  have := l.V_pos hi
  have hn : ¬ Const [false, true, false] := not_const (by simp) (by simp)
  obtain ⟨f,hf⟩ := hA
  have df := hf.1
  refine via_points (fun s =>
    if K [false, true, false] s ∨ P [false, true, false] s then b else
    if Mono (s : Set (Pt M l.V)) ∧ Up (s : Set (Pt M l.V)) then f (delta s) else a) (by fun_prop) fun c X dx hX h => ?_
  by_cases hca : c = a
  · subst hca
    have hinf : Ic.omega M ≤ countIn M X := ha.trans ((Ic.le_plus _).trans hX)
    obtain ⟨Y, hYX, dy, hcY, hY⟩ := lemma_23_5 (r := r + 1) dx hinf (.inr (.inr ⟨by omega, fun s hs hsX hK => by
      have h1 := h s hs hsX
      simp only [hK, true_or, ite_true] at h1
      exact hab h1.symm⟩))
    have hinfY := hinf.trans_eq hcY.symm
    obtain ⟨Z, hZY, dz, hcZ, hZ⟩ := lemma_23_9 (r := r + 1) dy hinfY hY (.inr (.inr (.inl ⟨by omega, fun s hs hsY hP => by
      have h1 := h s hs (hsY.trans hYX)
      simp only [hP, or_true, ite_true] at h1
      exact hab h1.symm⟩)))
    refine star_up (by omega) hf (low c) dz (hX.trans_eq (hcZ.trans hcY).symm) fun s hs hsZ => ⟨hZ.subset hsZ, ?_⟩
    have hm := hY.subset (hsZ.trans hZY)
    have hu := hZ.subset hsZ
    have h1 := h s hs (hsZ.trans (hZY.trans hYX))
    have hK : ¬ K [false, true, false] s := fun hK => hn (hK.const hm)
    have hP : ¬ P [false, true, false] s := fun hP => hn (hP.const (.inl hu))
    simpa only [hK, hP, hm, hu, or_self, ite_false, and_self, ite_true] using h1
  by_cases hcb : c = b
  · subst hcb
    have hXr := ext_size dx (low c) hX
    have h3 : Hom (r + 1) X fun s => (K [false, true, false] s ∨ P [false, true, false] s) ∨
        (Mono (s : Set (Pt M l.V)) ∧ Up (s : Set (Pt M l.V))) ∧ f (delta s) = c := fun s hs hsX => by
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
    refine Dlt.star hf (low c) dx hX hud (h3.imp fun s _ hsX hs => ?_)
    rcases hs with (hs | hs) | hs
    · exact absurd (hs.const (hm.subset hsX)) hn
    · exact absurd (hs.const (hud.imp (·.subset hsX) (·.subset hsX))) hn
    · exact hs.2
  · refine star_up (by omega) hf (low c) dx hX fun s hs hsX => ?_
    have h1 := h s hs hsX
    dsimp only at h1
    split_ifs at h1 with hK hu
    · exact absurd h1.symm hcb
    · exact ⟨hu.2, h1⟩
    · exact absurd h1.symm hca

end
end Puente.Partition
