import Certificado.MatrizNueva

/-! A single refinement of the coded vertex set. The size calculation
here takes place entirely before forcing. -/
namespace Puente.Cohen
open StdTypes Tuples Checked Points Tables OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M X W : Type} [SetModel M] [Countable M] [Cod M X] [Small M X] [Nonempty X]
  [Cod M W] [Small M W] [LinearOrder W] [IWO M W]
  {k v : Ic M} {G : GenericFilter (Cohen k X)} [Fact (Gen M G)]
  {B : Type} [Cod (Ext M G) B] [Small (Ext M G) B] (u : Indexing G k)

omit [Countable M] [Small M X] [Nonempty X] [IWO M W] in
theorem Pattern.restrict {R S : W → Prop} {D : Axes k X W} (p : Pattern R D)
    (s : ∀ x, S x → R x) : Pattern S D := by
  intro Z f m
  exact p (S := Z) (f := f) ⟨fun _ h => s _ (m.src _ h),fun _ h => s _ (m.dst _ h),m.mono⟩

omit [Countable M] [IWO M W] in
theorem Uniform.restrict {R S : W → Prop} {L : Labels k W} (p : Uniform R L)
    (s : ∀ x, S x → R x) : Uniform S L := by
  intro Z f m
  exact p (S := Z) (f := f) ⟨fun _ h => s _ (m.src _ h),fun _ h => s _ (m.dst _ h),m.mono⟩

theorem refine_set (a : k.Inacc) (j : (target G k).Inacc)
    (D : Axes k X W) (R : Fn M W Prop) (s : k.exp.exp ≤ v) (l : v.tower 5 < num M R)
    {F : Family (target G k) (Ck M G W) B} (d : Narrow F) :
    ∃ q : Scene k X W, num M q.Y = v.succ ∧ (q.view u).Captures F ∧ Extends q.D D ∧
      ∃ P, (∀ x, P x → R x) ∧ Pattern P q.D ∧ Reserve P q.R := by
  obtain ⟨T,h⟩ := has_table u j d
  obtain ⟨E,e⟩ := supports a T.data
  obtain ⟨H,d0,d1⟩ := combine a.inf D E
  obtain ⟨f,df,m,hf,c,b⟩ := thin H (labels T E) a.inf s R.df l
  have kv := (((Ic.lt_exp k).le.trans (Ic.lt_exp _).le).trans s).trans_lt (Ic.lt_succ _)
  have r := Ic.regular_next (a.inf.trans (((Ic.lt_exp k).le.trans (Ic.lt_exp _).le).trans s))
  obtain ⟨g,dg,n,p⟩ := reserve r (a.uncountable.trans kv) df m
  obtain ⟨t,dt,o,ht⟩ := enough a r kv dg n
  let V : Fn M W Prop := ⟨fun x => x ∈ Set.range g,df_range dg⟩
  let Y : Fn M W Prop := ⟨fun x => x ∈ Set.range t,df_range dt⟩
  obtain ⟨i⟩ := v.succ.V_pos r.inf
  let q : Scene k X W := {
    R := V
    Y := Y
    D := H
    sub := by rintro _ ⟨x,rfl⟩; exact (ht x).1
    ne := ⟨t i,i,rfl⟩
    rich := by rintro _ ⟨x,rfl⟩; exact (ht x).2
    eqs := c.restrict p.sub }
  refine ⟨q,(count_range dt o.injective).trans (Ic.mk_V _),
    h.captures u a e q d1 (b.restrict p.sub),d0,_,?_,c,p⟩
  rintro _ ⟨x,rfl⟩
  exact hf x

end
end Puente.Cohen
