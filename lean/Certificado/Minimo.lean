import Certificado.Division

/-!
The obstruction with several infinite targets below the cofinality.
Instead of choosing the least common bound, apply the same regular
bound argument twice, using uniqueness of the predecessor.
-/
namespace Puente.Partition
open StdTypes Set
noncomputable section
variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ] [Small M Γ]
  {l t v z : Ic M} {k : Γ → Ic M}

omit [Founded M] in
theorem bound_other (reg : t.Regular) (gt : Ic.omega M < t)
    (sm : Ic.mk M Γ < t) (dk : Df M k) (a : Γ) (top : ∀ i, i ≠ a → k i < t) :
    ∃ v, Ic.omega M ≤ v ∧ Ic.mk M Γ ≤ v ∧ v < t ∧ ∀ i, i ≠ a → k i ≤ v := by
  obtain ⟨b,bt,h⟩ := Ic.cf_bound reg.inf (p := fun i => i ≠ a) (by simp only [ne_eq]; fun_prop)
    (((num_le (by simp only [ne_eq]; fun_prop)).trans_lt sm).trans_eq reg.eq.symm) dk top
  exact ⟨max (max (Ic.omega M) (Ic.mk M Γ)) b,(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),max_lt (max_lt gt sm) bt,
    fun i ne => (h i ne).trans (le_max_right _ _)⟩

omit [Founded M] [Small M Γ] [Cod M Γ] in
theorem strictly_below (nr : ∀ i, ¬ (k i).Regular) (reg : t.Regular) (i : Γ)
    (h : k i ≤ t) : k i < t := h.lt_of_ne (fun e => nr _ (e.symm ▸ reg))

theorem below_obstruction (ch : CHolds M) (reg : t.Regular) (small : Ic.mk M Γ < t)
    (dk : Df M k) (nr : ∀ i, ¬ (k i).Regular) (a b : Γ) (ne : b ≠ a)
    (hb : Ic.omega M ≤ k b) (top : ∀ i, i ≠ a → k i ≤ t)
    (bad : Fails t 2 (retarget k a t)) :
    ∃ z, t = z.succ ∧ (∀ i, i ≠ a → k i ≤ z) ∧ Ic.omega M < z ∧
      (z.cf ≤ Ic.mk M Γ ∨ ∃ i, i ≠ a ∧ z.cf < k i) := by
  have far : Ic.omega M < k b :=
    hb.lt_of_ne (fun h => nr b (h ▸ Ic.regular_omega M))
  have bt : k b < t := strictly_below nr reg b (top b ne)
  have ex (v : Ic M) (hi : Ic.omega M ≤ v) (sm : Ic.mk M Γ ≤ v) (vt : v < t)
      (h : ∀ i, i ≠ a → k i ≤ v) : ∃ z, t = z.succ ∧ v ≤ z ∧ z.cf ≤ v := by
    refine exception ch reg hi vt sm a (by simp [retarget]) ?_ bad
    intro i n
    simpa [retarget,n] using (h i n).trans v.lt_succ.le
  obtain ⟨v,vi,gv,vt,hv⟩ := bound_other reg (far.trans bt) small dk a
    (fun i n => strictly_below nr reg i (top i n))
  obtain ⟨z,e,vz,_⟩ := ex v vi gv vt hv
  have high := far.trans_le ((hv b ne).trans vz)
  refine ⟨z,e,fun i n => (hv i n).trans vz,high,?_⟩
  by_contra! contra
  have cr := Ic.regular_cf high.le
  have big := far.trans_le (contra.2 b ne)
  obtain ⟨w,wi,gw,wt,hw⟩ := bound_other cr big contra.1 dk a
    (fun i n => strictly_below nr cr i (contra.2 i n))
  obtain ⟨z',e',_,h'⟩ := ex w wi gw
    (wt.trans (z.cf_le.trans_lt (z.lt_succ.trans_eq e.symm))) hw
  have eq := Ic.succ_inj (e.symm.trans e')
  subst z'
  exact (not_le.mpr wt) h'

omit [Small M Γ] in
theorem lift_lex (ch : CHolds M) (sing : l.Singular) (zs : z.Singular) (e : l.cf = z.succ)
    (low : ∀ i, Ic.nat M 3 ≤ k i) (a : Γ) (ha : l ≤ k a) (b : Γ) (ne : b ≠ a)
    (hb : z.cf < k b) : Fails l.exp 3 (Next k) := by
  have reg := Ic.regular_succ (Ic.cf_inf zs.inf)
  refine lowered sing.inf low b a ne (sing.inf.trans ha) reg (Ic.succ_le.mpr hb)
    (transfer_up sing a (by simpa [retarget,ne.symm] using ha) ?_)
  rw [e]
  refine Lex.two ch zs a b ne.symm (by simp [retarget]) (by simp [retarget,ne]) ?_
  intro i
  exact (Ic.nat_mono.mpr (show 2 ≤ 3 by decide)).trans
    (lower_low (lower_low low b reg.inf) a (zs.inf.trans z.lt_succ.le) i)

theorem below_cf (ch : CHolds M) (H : Exceptional M) (sing : l.Singular)
    (dk : Df M k) (low : ∀ i, Ic.nat M 3 ≤ k i) (nr : ∀ i, ¬ (k i).Regular)
    (a b : Γ) (ha : k a = l) (ne : b ≠ a) (hb : Ic.omega M ≤ k b)
    (top : ∀ i, i ≠ a → k i ≤ l.cf) (bad : Fails l 2 k) :
    Fails l.exp 3 (Next k) := by
  by_cases bit : Ic.omega M ≤ Ic.mk M Γ ∧ l.cf ≤ (Ic.mk M Γ).exp
  · exact k3 ch sing bit.1 bit.2 a (ha.ge.trans (Ic.le_plus _)) (next_low low)
  have small : Ic.mk M Γ < l.cf := by
    by_contra! h
    exact bit ⟨(Ic.cf_inf sing.inf).trans h,h.trans (Ic.lt_exp _).le⟩
  have down := transfer_down ch sing (small.trans sing.lt) a ha.le sing.lt top bad
  obtain ⟨z,e,le,gt,case⟩ := below_obstruction ch (Ic.regular_cf sing.inf)
    small dk nr a b ne hb top down
  have gz : Ic.mk M Γ < z := by
    by_contra! h
    have big := gt.le.trans h
    exact bit ⟨big,e.trans_le ((Ic.succ_mono h).trans_eq (ch _ big).symm)⟩
  rcases case with base|⟨i,n,g⟩
  · rw [ch _ sing.inf]
    exact H l z sing ⟨gt.le,base.trans_lt gz⟩ e Γ base a _ (ha.ge.trans (Ic.le_plus _)) (next_low low)
  · exact lift_lex ch sing ⟨gt.le,g.trans_le (le _ n)⟩ e low a ha.ge i n g

end
end Puente.Partition
