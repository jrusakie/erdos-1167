import Certificado.Regiones

/-! A ground configuration for the evaluated names. -/
namespace Puente.Mag.Levels
open StdTypes Tuples Cohen Points Sequence
noncomputable section
variable {M W : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W]
  {k χ : Ic M} {c : Sequence k χ} (d : Data c W)

theorem basic_iff (y : W) (Z : W → Prop) (i : k.V) (w : W) :
    Basic d.lo Z y w i ↔ (∀ z, Z z → triples d.H (![z,w,y],i) = d.lo.L (y,z,i)) ∧
      ∀ x, Z x → ∀ z, Z z → triples d.H (![x,z,w],i) = triples d.H (![x,z,y],i) :=
  ⟨fun h => ⟨h.near,h.same⟩,fun h => ⟨h.1,h.2⟩⟩

theorem middle_iff (y : W) (Z : W → Prop) (i : k.V) (w : W) :
    Middle d.mid Z y w i ↔ Basic d.lo Z y w i ∧
      (∀ z, Z z → pairs d.E (z,w,i) = pairs d.E (z,y,i)) ∧
      (∀ z, Z z → pairs d.E (w,z,i) = pairs d.E (y,z,i)) ∧
      (pairs d.E (y,w,i),pairs d.E (w,y,i),d.lo.L (y,w,i)) = d.mid.T (y,y,i) :=
  ⟨fun h => ⟨h.toBasic,h.left,h.right,h.pair⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩

structure Layout (d : Data c W) where
  y : W
  top : d.hi.p.Y y
  F : Columns k W
  H : Columns k W
  J : Columns k W
  first : Works d.lo.p (fun y Z i w => Basic d.lo Z y w i) F
  second : Works d.mid.p (fun y Z i w => Middle d.mid Z y w i) H
  third : Works d.hi.p (fun y Z i w => Middle d.mid Z y w i ∧
    singles d.A (w,i) = singles d.A (y,i)) J
  P : Pool y ![F,H,J]

theorem layout [IWO M W] : Nonempty (Layout d) := by
  obtain ⟨y,h⟩ := d.hi.p.ne
  obtain ⟨F,u⟩ := make_columns c.a d.lo.p (R := fun y Z i w => Basic d.lo Z y w i)
    (by simp_rw [basic_iff]; fun_prop) (fun _ _ g r => d.lo.hit g r)
  obtain ⟨H,v⟩ := make_columns c.a d.mid.p (R := fun y Z i w => Middle d.mid Z y w i)
    (by simp_rw [middle_iff,basic_iff]; fun_prop) (fun _ _ g r => d.mid.hit g r)
  obtain ⟨J,w⟩ := make_columns c.a d.hi.p (R := fun y Z i w => Middle d.mid Z y w i ∧
    singles d.A (w,i) = singles d.A (y,i))
    (by simp_rw [middle_iff,basic_iff]; fun_prop) (fun _ _ g r => d.hi.hit g r)
  obtain ⟨P⟩ := pool y ![F,H,J] c.a
  exact ⟨⟨y,h,F,H,J,u,v,w,P⟩⟩

end
end Puente.Mag.Levels
