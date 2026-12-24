import Certificado.Abundancia

/-! Block colourings for a singular domain, with one colour for
pairs in different blocks. Both cases 3b and 3c use this construction. -/
namespace Puente.Partition
open StdTypes Set
noncomputable section
variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ] [Small M Γ]
  {l : Ic M} {k : Γ → Ic M}

omit [Small M Γ] in
theorem split_blocks (sing : l.Singular) (low : ∀ i, Ic.nat M 3 ≤ k i)
    (a b : Γ) (ne : a ≠ b) (hb : Ic.omega M ≤ k b) (ha : l.cf < k a)
    {q : l.V → l.cf.V} (dq : Df M q) {u : l.cf.V → Γ} (du : Df M u)
    (diff : ∀ i, u i ≠ a) (small : ∀ i, num M (fun x => q x = i) < k (u i)) :
    Fails l.exp 3 (Next k) := by
  let c (x y : l.V) := if q x = q y then u (q x) else a
  have := l.V_pos sing.inf
  obtain ⟨f,df,hf⟩ := col2 (M := M) (g := c) (by unfold c; fun_prop)
  have reg := Ic.regular_succ (Ic.cf_inf sing.inf)
  refine lowered sing.inf low a b ne hb reg (Ic.succ_le.mpr ha) ⟨f,df,?_⟩
  intro i X dx big hom
  have val (x : l.V) (hx : x ∈ X) (y : l.V) (hy : y ∈ X) (xy : x ≠ y) : c x y = i := by
    rcases lt_or_gt_of_ne xy with lt|lt
    · exact (hf x y lt).symm.trans (hom2_iff.mp hom x hx y hy lt)
    · have h := (hf y x lt).symm.trans (hom2_iff.mp hom y hy x hx lt)
      suffices c x y = c y x from this.trans h
      by_cases e : q x = q y
      · simp [c,e]
      · simp [c,e,Ne.symm e]
  by_cases ia : i = a
  · subst i
    simp [retarget] at big
    have le := bound_num dx dq (by
      intro x hx y hy e
      by_contra n
      exact diff _ (by simpa [c,e] using val _ hx _ hy n))
    exact (not_le.mpr l.cf.lt_succ) (big.trans (le.trans_eq (Ic.mk_V _)))
  · simp [retarget,ia] at big
    obtain ⟨x,m,hx⟩ := few dx ((low i).trans big)
    have inside (y : l.V) (hy : y ∈ X) : q y = q (x 0) := by
      by_contra n
      have ne : y ≠ x 0 := fun e => n (congrArg q e)
      exact ia (by simpa [c,n] using (val y hy _ (hx 0) ne).symm)
    have e : u (q (x 0)) = i := by
      simpa [c,inside _ (hx 1)] using val _ (hx 0) _ (hx 1) (m (show (0 : Fin 3) < 1 by decide)).ne
    exact (not_le.mpr ((small _).trans_eq (congrArg k e))) (big.trans
      (num_mono dx (by fun_prop) inside))

omit [Small M Γ] in
theorem unbounded (sing : l.Singular) (low : ∀ i, Ic.nat M 3 ≤ k i) (dk : Df M k)
    (top : ∀ i, k i < l) (co : ∀ t < l, ∃ i, t < k i) : Fails l.exp 3 (Next k) := by
  obtain ⟨q,dq,hq⟩ := projection sing.inf
  obtain ⟨a,ha⟩ := co _ sing.lt
  obtain ⟨u,du,hu⟩ := choice (M := M) (R := fun i b => max (k a) (num M (fun x => q x = i)) < k b)
    (by fun_prop) (fun i => co _ (max_lt (top a) (hq i)))
  have diff (i : l.cf.V) : u i ≠ a :=
    fun e => ((le_max_left _ _).trans_lt (hu i)).ne (congrArg k e.symm)
  obtain ⟨j⟩ := l.cf.V_pos (Ic.cf_inf sing.inf)
  exact split_blocks sing low a (u j) (diff _).symm
    ((Ic.cf_inf sing.inf).trans (ha.le.trans ((le_max_left _ _).trans (hu j).le)))
    ha dq du diff (fun i => (le_max_right _ _).trans_lt (hu i))

omit [Small M Γ] in
theorem above_cf (sing : l.Singular) (low : ∀ i, Ic.nat M 3 ≤ k i)
    (a b : Γ) (ne : a ≠ b) (ha : l ≤ k a) (hb : l.cf < k b) : Fails l.exp 3 (Next k) := by
  obtain ⟨q,dq,hq⟩ := projection sing.inf
  exact split_blocks sing low b a ne.symm (sing.inf.trans ha) hb dq
    (u := fun _ => a) (by fun_prop) (fun _ => ne) (fun i => (hq i).trans_le ha)

end
end Puente.Partition
