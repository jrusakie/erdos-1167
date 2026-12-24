import Certificado.Minimo

/-!
The internal reduction of the entire non-uniform stepping-up statement
under GCH to one exceptional triple colouring. No finite-palette or
regular-target assumption remains in the output.
-/
namespace Puente.Partition
open StdTypes Set
noncomputable section
variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ] [Small M Γ] [Nontrivial Γ]
  {l : Ic M} {k : Γ → Ic M}

omit [Nontrivial Γ] [Founded M] in
theorem large_ambient (hi : Ic.omega M ≤ l)
    (n : ¬ (Ic.omega M ≤ Ic.mk M Γ ∧ l ≤ (Ic.mk M Γ).exp)) :
    Ic.mk M Γ < l := by
  by_contra! h
  exact n ⟨hi.trans h,h.trans (Ic.lt_exp _).le⟩

theorem bounded_successor (ch : CHolds M) (dk : Df M k) (low : ∀ i, Ic.nat M 3 ≤ k i)
    (large : ¬ (Ic.omega M ≤ Ic.mk M Γ ∧ l ≤ (Ic.mk M Γ).exp))
    {v : Ic M} (vl : v < l) (top : ∀ i, k i ≤ v) (a : Γ) (ha : Ic.omega M < k a)
    (bad : Fails l 2 k) : Fails l.exp 3 (Next k) := by
  have high := ha.trans_le (top a)
  have gl := large_ambient (high.trans vl).le large
  let t := max v (Ic.mk M Γ)
  have ti := (high.trans_le (show v ≤ t from le_max_left _ _)).le
  have lt : t < l := max_lt vl gl
  have bound (i : Γ) : k i ≤ t := (top _).trans (le_max_left _ _)
  have eq : l = t.succ := le_antisymm (le_of_not_gt fun h =>
    no_bound ch ti (le_max_right _ _) h (fun i => (bound i).trans t.lt_succ.le) bad)
    (Ic.succ_le.mpr lt)
  have gt : Ic.mk M Γ < t := by
    refine lt_of_not_ge fun h => ?_
    have ig := ti.trans h
    exact large ⟨ig,eq.trans_le ((Ic.succ_mono h).trans_eq (ch _ ig).symm)⟩
  have hi := high.trans_le (show v ≤ t from le_max_left _ _)
  have many (b : Ic M) (bi : Ic.omega M ≤ b) (bt : b < t) :
      t.cf ≤ num M (fun i => b < k i) := by
    refine (many_targets ch (bi.trans (le_max_left _ _)) (max_lt bt gt)
      (le_max_right _ _) lt dk bound bad).trans ?_
    exact num_mono (by fun_prop) (by fun_prop) (fun _ h => (le_max_left _ _).trans_lt h)
  have small := (many _ le_rfl hi).trans (num_le (by fun_prop))
  rw [eq]
  exact successor_many ⟨ti,small.trans_lt gt⟩ low dk many

theorem singular_targets (ch : CHolds M) (H : Exceptional M) (hi : Ic.omega M ≤ l)
    (dk : Df M k) (low : ∀ i, Ic.nat M 3 ≤ k i) (top : ∀ i, k i ≤ l)
    (nr : ∀ i, ¬ (k i).Regular) (a b : Γ) (ne : b ≠ a)
    (ha : Ic.omega M ≤ k a) (hb : Ic.omega M ≤ k b) (bad : Fails l 2 k) :
    Fails l.exp 3 (Next k) := by
  by_cases bit : Ic.omega M ≤ Ic.mk M Γ ∧ l ≤ (Ic.mk M Γ).exp
  · exact double_power hi bit.1 bit.2 (next_low low)
  by_cases max : ∃ c, k c = l
  · obtain ⟨c,e⟩ := max
    have sing : l.Singular := (Ic.dichotomy hi).resolve_left (fun r => nr c (e.symm ▸ r))
    by_cases h : ∃ j, j ≠ c ∧ l.cf < k j
    · obtain ⟨j,hj,big⟩ := h
      exact above_cf sing low c j hj.symm e.ge big
    push Not at h
    by_cases eq : a = c
    · subst c
      exact below_cf ch H sing dk low nr a b e ne hb h bad
    · exact below_cf ch H sing dk low nr c a e eq ha h bad
  push Not at max
  have lt (i : Γ) := (top i).lt_of_ne (max i)
  by_cases co : ∀ t < l, ∃ i, t < k i
  · rcases Ic.dichotomy hi with reg|sing
    · have h := large_ambient hi bit
      obtain ⟨v,vl,hv⟩ := Ic.cf_bound hi (p := fun _ => True) (by fun_prop)
        (num_all.trans_lt (h.trans_eq reg.eq.symm)) dk (fun i _ => lt i)
      obtain ⟨i,g⟩ := co v vl
      exact (not_le.mpr g (hv i trivial)).elim
    · exact unbounded sing low dk lt co
  push Not at co
  obtain ⟨v,vl,hv⟩ := co
  exact bounded_successor ch dk low bit vl hv a (ha.lt_of_ne
    (fun e => nr a (e ▸ Ic.regular_omega M))) bad

theorem step_two (ch : CHolds M) (H : Exceptional M) : Step M 2 := by
  intro l hi Γ _ _ _ k dk low bad
  by_cases oversized' : ∃ i, l < k i
  · obtain ⟨i,h⟩ := oversized'
    exact oversized le_rfl hi low i h
  push Not at oversized'
  by_cases inf : ∃ a, Ic.omega M ≤ k a
  · obtain ⟨a,ha⟩ := inf
    by_cases two : ∃ b, b ≠ a ∧ Ic.omega M ≤ k b
    · obtain ⟨b,ne,hb⟩ := two
      by_cases reg : ∃ i, (k i).Regular
      · obtain ⟨i,hr⟩ := reg
        by_cases e : i = a
        · subst i
          exact cond_a hi low a b ne.symm hr hb bad
        · exact cond_a hi low i a e hr ha bad
      push Not at reg
      exact singular_targets ch H hi dk low oversized' reg a b ne ha hb bad
    push Not at two
    exact one_target ch H hi low dk a ha (oversized' a) two bad
  push Not at inf
  have big := (Ic.inf_iff (M := M)).mpr (finite_targets hi inf bad)
  by_cases h : l ≤ (Ic.mk M Γ).exp
  · exact double_power hi big h (next_low low)
  rw [ch _ big] at h
  exact (no_bound ch big le_rfl (lt_of_not_ge h)
    (fun i => (inf i).le.trans (big.trans (Ic.lt_succ _).le)) bad).elim

theorem from_exceptional (ch : CHolds M) (H : Exceptional M) : Reading.NSU M := by
  apply of_step
  intro r hr
  rcases hr.eq_or_lt with rfl|h
  · exact step_two ch H
  · exact step_above_pairs ch r h

end
end Puente.Partition
