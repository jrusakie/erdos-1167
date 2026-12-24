import Certificado.PuntosTipicos

/-! Uniform coding of the colour fibres. Older coordinate systems
embed into the combined system by an index map independent of the triple. -/
namespace Puente
open StdTypes Tuples Cohen
noncomputable section
variable {M X W B : Type} [SetModel M] [Cod M X] [Cod M W] [Small M W]
  [Cod M B] [Small M B] {k : Ic M}

theorem Points.Narrow.encode (a : k.Inacc) {F : Points.Family k W B} (d : Points.Narrow F) :
    ∃ H : Points.Family k W k.V, ∀ t u i, H (t,i) = H (u,i) → F (t,i) = F (u,i) := by
  obtain ⟨f,df,h⟩ := choice (M := M)
    (R := fun i (g : Fn M B k.V) => ∀ x, (∃ t, F (t,i) = x) → ∀ y, (∃ t, F (t,i) = y) →
      g x = g y → x = y) (by fun_prop)
    (fun i => num_bound_V (by fun_prop) a.inf (d i).le)
  exact ⟨⟨fun z => f z.2 (F z),by fun_prop⟩,fun t u i =>
    h i _ ⟨t,rfl⟩ _ ⟨u,rfl⟩⟩

namespace Cohen

theorem combine (hi : Ic.omega M ≤ k) (D E : Axes k X W) :
    ∃ H : Axes k X W, Extends H D ∧ Extends H E := by
  classical
  have v := Ic.pair_le hi (Prepare.props.trans hi) (Ic.mk_V k).le
  obtain ⟨g,dg,j⟩ := Ic.mk_le.mp (v.trans_eq (Ic.mk_V k).symm)
  let A (t : Triple W) (u : Prop × k.V) := if u.1 then D t u.2 else E t u.2
  obtain ⟨f,df,h⟩ := choice (M := M)
    (R := fun (t : Triple W) (r : Fn M k.V X) => ∀ u, r (g u) = A t u)
    (by unfold A; fun_prop) (by
      intro t
      obtain ⟨e,de,m⟩ := choice (M := M)
        (R := fun i x => ∀ u, g u = i → x = A t u) (by unfold A; fun_prop) (by
          intro i
          by_cases b : ∃ u, g u = i
          · obtain ⟨u,rfl⟩ := b
            exact ⟨A t u,fun y l => congrArg (A t) (j l.symm)⟩
          exact ⟨D t i,fun u e => (b ⟨u,e⟩).elim⟩)
      exact ⟨⟨e,de⟩,fun u => m _ u rfl⟩)
  refine ⟨⟨f,df⟩,⟨⟨fun i => g (True,i),by fun_prop⟩,?_⟩,
    ⟨⟨fun i => g (False,i),by fun_prop⟩,?_⟩⟩
  · intro t i; simpa only [A,ite_true] using h t (True,i)
  intro t i; simpa only [A,ite_false] using h t (False,i)

end Cohen
end
end Puente
