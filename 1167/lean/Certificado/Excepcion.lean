import Certificado.Obstruccion

/-! Under GCH the sole infinite target reduces to the exceptional
triple colouring. The other targets keep their individual sizes. -/
namespace Puente.Partition
open StdTypes Set
noncomputable section

/-- The outstanding singular colouring, with the colour names
transported into any sufficiently large palette. -/
def Exceptional (M : Type) [SetModel M] [StableOmega M] :=
  ∀ (l z : Ic M), l.Singular → z.Singular → l.cf = z.succ →
    ∀ (Γ : Type) [Cod M Γ] [Small M Γ], z.cf ≤ Ic.mk M Γ →
      ∀ (a : Γ) (u : Γ → Ic M), l ≤ u a → (∀ i, Ic.nat M 4 ≤ u i) → Fails l.succ 3 u

variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ] [Small M Γ]
  {l z v : Ic M} {k : Γ → Ic M}

omit [Founded M] in
theorem scarce {p : Γ → Prop} (d : Df M p) (a : Γ) (h : ∀ i, p i → i = a) :
    num M p < Ic.omega M :=
  (bound_num d (f := fun _ => (0 : Fin 1)) (by fun_prop)
    (fun x hx y hy _ => (h x hx).trans (h y hy).symm)).trans_lt (Ic.nat_lt_omega _ 1)

theorem one_target (ch : CHolds M) (H : Exceptional M) (hi : Ic.omega M ≤ l)
    (low : ∀ i, Ic.nat M 3 ≤ k i) (dk : Df M k) (a : Γ) (ha : Ic.omega M ≤ k a) (al : k a ≤ l)
    (small : ∀ i, i ≠ a → k i < Ic.omega M) (bad : Fails l 2 k) :
    Fails l.exp 3 (Next k) := by
  have ig : Infinite Γ := not_finite_iff_infinite.mp fun _ => edm ch hi a al small bad
  have gi := (Ic.inf_iff (M := M)).mpr ig
  rcases Ic.dichotomy ha with r|sing
  · exact regular_many hi low dk a r bad
  rcases le_or_gt l (Ic.mk M Γ).exp with sm|large
  · exact double_power hi gi sm (next_low low)
  rw [ch _ gi] at large
  have gap : (Ic.mk M Γ).succ < k a := by
    refine lt_of_not_ge fun h => no_bound ch gi le_rfl large (fun i => ?_) bad
    by_cases e : i = a
    · exact e.symm ▸ h
    · exact (small i e).le.trans (gi.trans (Ic.lt_succ _).le)
  have ga := (Ic.lt_succ _).trans gap
  have top (i : Γ) : k i ≤ k a := by
    by_cases h : i = a
    · rw [h]
    · exact (small i h).le.trans ha
  have la : l = k a := by
    refine le_antisymm (le_of_not_gt fun lt => ?_) al
    have many := many_targets ch gi ga le_rfl lt dk top bad
    exact (not_le.mpr (scarce (p := fun i => Ic.mk M Γ < k i) (by fun_prop) a
      (fun i h => by_contra fun n => (not_lt.mpr ((small i n).le.trans gi)) h)))
        ((Ic.cf_inf ha).trans many)
  subst l
  rcases le_or_gt (k a).cf (Ic.mk M Γ).succ with sm|huge
  · exact k3 ch sing gi ((ch _ gi).symm ▸ sm) a (Ic.le_plus _) (next_low low)
  have down := transfer_down ch sing ga a le_rfl sing.gt (fun i ne => (small i ne).le) bad
  obtain ⟨z,e,hz,s⟩ := exception ch (Ic.regular_cf ha) gi ((Ic.lt_succ _).trans huge)
    le_rfl a (by simp [retarget]) (by
      intro i ne
      simp [retarget,ne]
      exact (small i ne).le.trans (gi.trans (Ic.lt_succ _).le)) down
  have gz : Ic.mk M Γ < z := lt_of_not_ge fun h => (not_le.mpr huge) (e.trans_le (Ic.succ_mono h))
  rw [ch _ ha]
  exact H _ z sing ⟨gi.trans hz,s.trans_lt gz⟩ e Γ s a _ (Ic.le_plus _) (next_low low)

end
end Puente.Partition
