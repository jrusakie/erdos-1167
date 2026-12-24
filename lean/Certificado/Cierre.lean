import Certificado.Codigos

/-!
A closure argument replacing the two stationary-set thinnings of
Lemma 1.2. It builds only one limit, of cofinality above the support
size, using a definable sequence of length the next cardinal.
-/
namespace Puente
open StdTypes Set
noncomputable section
variable {M A Γ : Type} [SetModel M] [Founded M] [Cod M A] [Small M A]
  [Cod M Γ] [Small M Γ] {v t : Ic M}

theorem close_codes (reg : t.Regular) (hi : Ic.omega M ≤ v) (gap : v.succ < t)
    (pow : ShortPowers t v) {r : A → t.V} (dr : Df M r)
    (thin : ∀ z, num M (fun x => r x < z) < t) {F : t.V → Fn M A Prop}
    (df : Df M F) (small : ∀ i, num M (F i) ≤ v) (sub : ∀ i x, F i x → r x < i) :
    ∃ c, t ≤ num M (fun i => F i = c) := by
  by_contra! rare
  obtain ⟨b,db,hb⟩ := choice (M := M)
    (R := fun z y => ∀ i, (∀ x, F i x → r x < z) → i < y) (by fun_prop)
    (fun z => reg.bdd (by fun_prop) (repetitions reg hi pow df small rare (by fun_prop) (thin z)))
  obtain ⟨e,de,m,_,sep⟩ := Ic.spaced (A := v.succ.V) reg.inf
    (fun a => (Ic.V_lt a).trans (gap.trans_eq reg.eq.symm))
    (t := fun _ => (t.V_pos reg.inf).some) (by fun_prop) db
  obtain ⟨d,h,least⟩ := IWO.min (M := M) (p := fun y => ∀ i, e i < y) (by fun_prop)
    (reg.bdd_map ((Ic.mk_V _).trans_lt gap) de)
  have := v.succ.V_pos (hi.trans v.lt_succ.le)
  obtain ⟨a,da,ha⟩ := choose_part (F d).df (R := fun x i => r x ≤ e i)
    (by fun_prop) (fun x hx => by
      by_contra! h'
      exact (not_le.mpr (sub d x hx)) (least _ h'))
  obtain ⟨i,bi⟩ := (Ic.regular_succ hi).bdd_on (F d).df ((small d).trans_lt v.lt_succ) da
  have bound : d < b (e i) := hb _ _ fun x hx => (ha _ hx).trans_lt (m (bi _ hx))
  obtain ⟨j,ij⟩ := Ic.V_gt (hi.trans v.lt_succ.le) i
  exact (not_lt.mpr (h j).le) (bound.trans (sep i j ij))

theorem close_labels (reg : t.Regular) (hi : Ic.omega M ≤ v) (gap : v.succ < t)
    (pow : ShortPowers t v) (hc : Ic.mk M Γ ≤ v)
    {F : t.V → Fn M (t.V × Γ) Prop} (df : Df M F) (small : ∀ i, num M (F i) ≤ v)
    (sub : ∀ i x, F i x → x.1 < i) : ∃ c, t ≤ num M (fun i => F i = c) := by
  refine close_codes reg hi gap pow (r := Prod.fst) (by fun_prop) ?_ df small sub
  intro z
  refine num_cover_reg reg (p := fun _ : Γ => True) (by fun_prop) (by fun_prop)
    (R := fun i x => x.1 < z ∧ x.2 = i) (by fun_prop)
    (num_all.trans_lt (hc.trans_lt (v.lt_succ.trans gap))) ?_ (fun x h => ⟨x.2,trivial,h,rfl⟩)
  intro i _
  exact (num_inj (by fun_prop) (by fun_prop) (f := Prod.fst) (by fun_prop) (fun _ e => e.1)
    (fun _ p _ q e => Prod.ext e (p.2.trans q.2.symm))).trans_lt (Ic.V_lt z)

end
end Puente
