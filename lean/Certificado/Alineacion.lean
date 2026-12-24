import Certificado.Seleccion

/-!
For each column the constant term in the coherence maximum drops out
after the first strict increase on the tail. Only the starting index,
not the constant term, has to be made uniform.
-/
namespace Puente.Walk
open StdTypes Set
noncomputable section
variable {M : Type} [SetModel M] [Founded M] {k t : Ic M}
  {q : Values k} {x : t.V → k.succ.V} {J : k.cf.V → k.succ.V}

theorem supremum (hi : Ic.omega M ≤ k) (ti : Ic.omega M ≤ t) (lt : t < k.cf)
    (dx : Df M x) (mx : StrictMono x) :
    ∃ d, Limit d ∧ (∀ i, x i < d) ∧ (∀ a, (∀ i, x i < a) → d ≤ a) ∧
      ∀ a, a < d → ∃ i, a < x i := by
  obtain ⟨d,h,least⟩ := IWO.min (M := M) (p := fun d => ∀ i, x i < d)
    (by fun_prop) ((Ic.regular_succ hi).bdd_map
      ((Ic.mk_V _).trans_lt ((lt.trans_le k.cf_le).trans k.lt_succ)) dx)
  have co (a : k.succ.V) (l : a < d) : ∃ i, a < x i := by
    by_contra! h
    exact (not_le.mpr l) (least a fun i => by
      obtain ⟨j,ij⟩ := Ic.V_gt ti i
      exact (mx ij).trans_le (h j))
  obtain ⟨i⟩ := t.V_pos ti
  exact ⟨d,⟨⟨x i,h i⟩,fun a l => (co _ l).elim fun j hj => ⟨x j,trivial,hj,h j⟩⟩,h,least,co⟩

theorem align (g : Guide k q) (hi : Ic.omega M ≤ k) (ti : Ic.omega M ≤ t) (lt : t < k.cf)
    (dx : Df M x) (mx : StrictMono x) (dJ : Df M J)
    (inc : ∀ i j, i < j → ∀ u, x j < J u → q (x i) (J u) < q (x j) (J u)) :
    ∃ d a, ∃ p : k.cf.V → Prop, (∀ i, x i < d) ∧ (∀ b, (∀ i, x i < b) → d ≤ b) ∧
      Cof p ∧ ∀ u, p u → d < J u → ∀ i, a < i → q (x i) (J u) = q (x i) d := by
  obtain ⟨d,ld,below,least,co⟩ := supremum hi ti lt dx mx
  have dq := g.df
  have := t.V_pos ti
  obtain ⟨a,da,ha⟩ := choose_part (M := M) (p := fun u => d < J u)
    (R := fun u a => ∀ i, a < i → q (x i) (J u) = q (x i) d) (by fun_prop) (by fun_prop) (by
      intro u du
      obtain ⟨b,s,bd,tr⟩ := g.trace d (J u) ld du
      obtain ⟨i,bi⟩ := co b bd
      refine ⟨i,fun j ij => ?_⟩
      have l := inc i j ij u ((below j).trans du)
      have ge : s ≤ q (x i) (J u) := by rw [tr _ bi (below i)]; exact le_max_left _ _
      have e := tr _ (bi.trans (mx ij)) (below j)
      have sl := ge.trans_lt l
      rw [e] at sl
      exact e.trans (max_eq_right (lt_of_not_ge (fun n => (not_le.mpr sl) (max_le le_rfl n))).le))
  obtain ⟨i,big⟩ := fibre (Ic.regular_cf hi) (p := fun _ => True) (by fun_prop) da
    ((Ic.mk_V _).trans_lt lt) (num_all.trans (Ic.mk_V _)).ge
  exact ⟨d,i,fun u => True ∧ a u = i,below,least,Ic.full_cof (by fun_prop) big,
    fun u p l => by rw [← p.2]; exact ha _ l⟩

end
end Puente.Walk
