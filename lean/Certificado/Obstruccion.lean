import Certificado.Codificacion

/-! Locating the arithmetic obstruction to the regular-domain partition. -/
namespace Puente
open StdTypes Set
noncomputable section
variable {M Γ : Type} [SetModel M] [Founded M] [Cod M Γ] [Small M Γ]
  {v t z : Ic M} {k : Γ → Ic M}

namespace Ic
omit [Founded M] in
theorem succ_inj {x y : Ic M} (e : x.succ = y.succ) : x = y := by
  apply le_antisymm
  · exact lt_succ_iff.mp (e ▸ x.lt_succ)
  · exact lt_succ_iff.mp (e.symm ▸ y.lt_succ)

omit [Founded M] in
theorem short_bound (ch : CHolds M) (hi : omega M ≤ v) (gap : v < z.cf) (inf : omega M ≤ z) :
    mk M (Fn M v.V z.V) ≤ z := by
  have vz := gap.trans_le z.cf_le
  have d : mk M v.V < z.cf := (mk_V _).trans_lt gap
  rw [← num_all]
  refine num_cover inf (p := fun _ : z.V => True) (by fun_prop) (by fun_prop)
    (R := fun x f => ∀ i, f i < x) (by fun_prop)
    (num_all.trans (mk_V _)).le ?_ (fun f _ => (cf_bdd_map d f.df).imp fun _ h => ⟨trivial,h⟩)
  intro x _
  have s : mk M {y : z.V // y < x} < z := by
    have e := V_lt x
    rw [num_sub] at e
    exact e
  let G (g : Fn M v.V {y : z.V // y < x}) : Fn M v.V z.V := ⟨fun i => (g i).val,by fun_prop⟩
  have dg : Df M G := by unfold G; apply Df.lam; fun_prop
  refine (num_range (p := fun _ => True) (by fun_prop) (by fun_prop) dg ?_).trans
    (num_all.trans_le (ch_bound ch (hi.trans_lt vz) ((mk_V _).trans_lt vz) s))
  intro f h
  exact ⟨⟨fun i => ⟨f i,h i⟩,by fun_prop⟩,trivial,rfl⟩

omit [Founded M] in
theorem succ_powers (ch : CHolds M) (hi : omega M ≤ v) (gap : v < z.cf) :
    ShortPowers z.succ v := by
  intro X _ _ s
  have emb := mk_le.mp ((lt_succ_iff.mp s).trans_eq (mk_V z).symm)
  exact lt_succ_iff.mpr ((mk_le.mpr emb.post).trans
    (short_bound ch hi gap (hi.trans (gap.le.trans z.cf_le))))

omit [Founded M] in
theorem obstruction (ch : CHolds M) (hi : omega M ≤ v) (vt : v < t)
    (fail : ¬ShortPowers t v) : ∃ z, t = z.succ ∧ v ≤ z ∧ z.cf ≤ v := by
  by_contra! h
  apply fail
  intro X _ _ s
  let z := max v (mk M X)
  have zt : z < t := max_lt vt s
  have vz : v ≤ z := le_max_left _ _
  have zi := hi.trans vz
  rcases (succ_le.mpr zt).eq_or_lt with e|l
  · exact (e.symm ▸ (succ_powers ch hi (h _ e.symm vz)) : ShortPowers t v) X s
  · have u := fn_le zi ((mk_V _).trans_le vz)
      ((show mk M X ≤ z from le_max_right _ _).trans z.lt_exp.le)
    exact u.trans_lt ((ch _ zi).trans_lt l)

end Ic

theorem Partition.exception (ch : CHolds M) (reg : t.Regular) (hi : Ic.omega M ≤ v)
    (vt : v < t) (hc : Ic.mk M Γ ≤ v) (a : Γ) (ha : k a ≤ t)
    (top : ∀ i, i ≠ a → k i ≤ v.succ) (bad : Partition.Fails t 2 k) :
    ∃ z, t = z.succ ∧ v ≤ z ∧ z.cf ≤ v := by
  rcases (Ic.succ_le.mpr vt).eq_or_lt with e|gap
  · exact ⟨v,e.symm,le_rfl,v.cf_le⟩
  · exact Ic.obstruction ch hi vt fun h => Partition.regular_partition reg hi gap h hc a ha top bad

end
end Puente
