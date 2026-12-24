import Certificado.Iniciales
import Certificado.Patrones

/-!
Adapted from #1167 Delta.lean, revision 092f3818 (Apache 2.0, see NOTICE).
The initial and final segments must be coded, with full internal size.
The finite pattern contradictions are the original ones.
-/
open Set
namespace Puente.Dlt
open StdTypes
variable {M Λ : Type} [SetModel M] [StableOmega M] [Cod M Λ] [Small M Λ]
  [LinearOrder Λ] [WellFoundedLT Λ] [Nonempty Λ] {X : Set (Pt M Λ)} {r : ℕ}

omit [Nonempty Λ] in
/-- The Claim in the proof of Lemma 23.5. -/
theorem zigzag (dx : Df M (fun x => x ∈ X)) (hX : Ic.omega M ≤ countIn M X) : (∃ Y ⊆ X, Df M (fun y => y ∈ Y) ∧ countIn M Y = countIn M X ∧ Mono Y) ∨
    ∃ Y ⊆ X, NoLast Y ∧ ∃ x₀ ∈ Y, ∃ x₁ ∈ Y, ∃ x₂ ∈ Y, ∃ x₃ ∈ Y,
      x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ lx x₀ x₁ ∧ lx x₂ x₁ ∧ lx x₂ x₃ := by
  obtain ⟨Y, hYX, dy, hc, hi⟩ := Thin.extract dx hX
  have hY : Ic.omega M ≤ countIn M Y := hX.trans_eq hc.symm
  by_cases h : ∃ z ∈ Y, Mono {y | y ∈ Y ∧ z < y}
  · obtain ⟨z, hz, h⟩ := h
    exact .inl ⟨{y | y ∈ Y ∧ z < y}, fun y hy => hYX hy.1, (by simp; fun_prop), (hi.tail dy hY hz).trans hc, h⟩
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
    refine ⟨Y, hYX, hi.noLast dy hY, ?_⟩
    obtain ⟨z, hz⟩ := count_some dy hY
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

/-- The Claim in the proof of Lemma 23.9. -/
theorem Mono.zigzag_dl (hm : Mono X) (dx : Df M (fun x => x ∈ X)) (hX : Ic.omega M ≤ countIn M X) : (∃ Y ⊆ X, Df M (fun y => y ∈ Y) ∧ countIn M Y = countIn M X ∧ Up Y) ∨
    ∃ Y ⊆ X, NoLast Y ∧ ∃ x₀ ∈ Y, ∃ x₁ ∈ Y, ∃ x₂ ∈ Y, ∃ x₃ ∈ Y, ∃ x₄ ∈ Y, ∃ x₅ ∈ Y,
      x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄ ∧ x₄ < x₅ ∧
      dl x₀ x₁ < dl x₁ x₂ ∧ dl x₂ x₃ < dl x₁ x₂ ∧ dl x₂ x₃ < dl x₃ x₄ ∧ dl x₄ x₅ < dl x₃ x₄ := by
  obtain ⟨Y, hYX, dy, hc, hi⟩ := Thin.extract dx hX
  have hY : Ic.omega M ≤ countIn M Y := hX.trans_eq hc.symm
  have hn := hi.noLast dy hY
  have hmY := hm.subset hYX
  by_cases h : ∃ z ∈ Y, Up {y | y ∈ Y ∧ z < y}
  · obtain ⟨z, hz, h⟩ := h
    exact .inl ⟨{y | y ∈ Y ∧ z < y}, fun y hy => hYX hy.1, (by simp; fun_prop), (hi.tail dy hY hz).trans hc, h⟩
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
    obtain ⟨x₀, h0⟩ := count_some dy hY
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

omit [Nonempty Λ] in
/-- Lemma 23.5. -/
theorem lemma_23_5 (dx : Df M (fun x => x ∈ X)) (hX : Ic.omega M ≤ countIn M X) (h : (3 ≤ r ∧ Hom r X fun s => ¬ K [false, true] s) ∨
    (3 ≤ r ∧ Hom r X fun s => ¬ K [true, false] s) ∨ (4 ≤ r ∧ Hom r X fun s => ¬ K [false, true, false] s)) :
    ∃ Y ⊆ X, Df M (fun y => y ∈ Y) ∧ countIn M Y = countIn M X ∧ Mono Y := by
  rcases zigzag dx hX with h1 | ⟨Y, hYX, hn, x₀, h0, x₁, h1, x₂, h2, x₃, h3, h01, h12, h23, hl0, hl1, hl2⟩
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

/-- Lemma 23.9. -/
theorem lemma_23_9 (dx : Df M (fun x => x ∈ X)) (hX : Ic.omega M ≤ countIn M X) (hm : Mono X) (h : (4 ≤ r ∧ Hom r X fun s => ¬ P [false, true] s) ∨
    (4 ≤ r ∧ Hom r X fun s => ¬ P [true, false] s) ∨ (5 ≤ r ∧ Hom r X fun s => ¬ P [false, true, false] s) ∨
    (5 ≤ r ∧ Hom r X fun s => ¬ P [true, false, true] s)) : ∃ Y ⊆ X, Df M (fun y => y ∈ Y) ∧ countIn M Y = countIn M X ∧ Up Y := by
  rcases hm.zigzag_dl dx hX with h1 | ⟨Y, hYX, hn, x₀, h0, x₁, h1, x₂, h2, x₃, h3, x₄, h4, x₅, h5, h01, h12, h23, h34,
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

end Puente.Dlt
