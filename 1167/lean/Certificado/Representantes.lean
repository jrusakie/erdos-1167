import Certificado.Demandas

/-! A bound chosen before the old candidate is known. For every
new request, anticipate one old representation if one exists. Equality
of coordinates transports all the remaining representations. -/
namespace Puente.Cohen
open StdTypes Tuples OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M X W : Type} [SetModel M] [Cod M X] [Cod M W] [Small M W]
  {k : Ic M} {D E : Axes k X W} {Z U V R : W → Prop}

theorem representatives (a : k.Inacc) (D E : Axes k X W)
    (du : Df M U) (l : num M U < k) (dv : Df M V) (b : k.V) :
    ∃ d : k.V, ∀ t i, Within U t → i < b → ∀ u j, Within V u → E t i = D u j →
      ∃ r h, Within V r ∧ h < d ∧ E t i = D r h := by
  let P (x : Task k W) (h : k.V) := ∃ r, Within V r ∧ E x.1 x.2 = D r h
  have dp : Df M (fun z : Task k W × k.V => P z.1 z.2) := by unfold P; fun_prop
  have := k.V_pos a.inf
  obtain ⟨f,df,u⟩ := choose_part (M := M) (p := fun x => ∃ j, P x j) (R := P)
    (by fun_prop) dp (fun _ h => h)
  obtain ⟨d,w⟩ := Ic.cf_bdd_on (by unfold Demand; fun_prop)
    ((num_demand a du l b).trans_eq a.eq.symm) df
  refine ⟨d,fun t i v r y j c e => ?_⟩
  obtain ⟨s,h,q⟩ := u (t,i) ⟨j,y,c,e⟩
  exact ⟨s,_,h,w _ ⟨v,r⟩,q⟩

variable [LinearOrder W] [Small M X] {y v : W}
  {G : GenericFilter (Cohen k X)}

def Shadow (G : GenericFilter (Cohen k X)) (D : Axes k X W)
    (y v : W) (Z : W → Prop) (b : k.V) :=
  ∀ t i, Within (add Z y) t → i < b → bit G (D (move y v t) i) = bit G (D t i)

theorem anticipate (G : GenericFilter (Cohen k X)) (a : k.Inacc) (p : Pattern R D)
    (E : Axes k X W) (du : Df M U) (l : num M U < k)
    (dz : Df M Z) (s : ∀ x, Z x → R x) (m : R y) (b : k.V) :
    ∃ d : k.V, ∀ v, Gap R y Z v → ¬Z y → Shadow G D y v Z d →
      ∀ t i, Within U t → i < b → ∀ u j, Within (add Z y) u → E t i = D u j →
        bit G (E t i) = bit G (D (move y v u) j) := by
  obtain ⟨d,w⟩ := representatives a D E du l (by fun_prop : Df M (add Z y)) b
  refine ⟨d,?_⟩
  intro v g n f t i c e u j r h
  obtain ⟨t',i',c',e',h'⟩ := w _ _ c e _ _ r h
  have eq := (p.shift s m g.1 (g.slot n) c' r).mp (h'.symm.trans h)
  rw [← eq,f _ _ c' e',h']

end
end Puente.Cohen
