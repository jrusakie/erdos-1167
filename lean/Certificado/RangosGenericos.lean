import Certificado.OrdenSubido

/-! The increasing cofinal sequence of records in the same extension. -/
namespace Puente.Mag.Sequence
open OAI.PartitionConsistency.ForcingQuotient Checked
noncomputable section
variable {M : Type} [SetModel M] {k χ : Ic M} {c : Sequence k χ}
  {i j : χ.V} {a b : k.V} (G : GenericFilter c.Forcing) [g : Fact (Gen M G)]

def Here (i : χ.V) (a : k.V) := ∃ p : c.Forcing, Gm G p ∧ c.Mark p.val i (inc a)

theorem df_here : Df (Ext M G) (fun z : Ck M G χ.V × Ck M G k.V => Here G (dn z.1) (dn z.2)) :=
  Df.gen₂ (S := fun i a (p : c.Forcing) => c.Mark p.val i (inc a)) (by fun_prop)

theorem here (i : χ.V) : ∃ a, Here G i a := by
  obtain ⟨p,hp,x,w⟩ := g.out.meet (fun p => ∃ a : Point k, c.Mark p.val i a)
    (by fun_prop) (by
      intro q
      obtain ⟨p,hp,r,e⟩ := q.property.mark i
      exact ⟨⟨p,hp⟩,r,e⟩)
  obtain ⟨a,rfl⟩ := as_inc (p.property.below w.1)
  exact ⟨a,p,hp,w⟩

theorem here_later (a : k.V) : ∃ b i, Here G i b ∧ a < b := by
  obtain ⟨p,hp,x,i,w,l⟩ := g.out.meet (fun p => ∃ b i, c.Mark p.val i b ∧ inc a < b)
    (by fun_prop) (by
      intro q
      obtain ⟨p,hp,r,e⟩ := q.property.high_mark (inc_lt a)
      exact ⟨⟨p,hp⟩,r,e⟩)
  obtain ⟨b,rfl⟩ := as_inc (p.property.below w.1)
  exact ⟨b,i,⟨p,hp,w⟩,l⟩

variable {G}

omit g in
theorem Here.lt (x : Here G i a) (y : Here G j b) : a < b ↔ i < j := by
  obtain ⟨p,hp,u⟩ := x
  obtain ⟨q,hq,v⟩ := y
  obtain ⟨r,_,l,m⟩ := hp.dir hq
  exact (u.mono l).lt_iff r.property (v.mono m)

omit g in
theorem Here.unique (x : Here G i a) (y : Here G i b) : a = b :=
  le_antisymm (le_of_not_gt fun l => ((y.lt x).mp l).false)
    (le_of_not_gt fun l => ((x.lt y).mp l).false)

variable (G)

theorem climbs :
    ∃ f : Ck M G χ.V → Ck M G k.V, Df (Ext M G) f ∧ StrictMono f ∧
      (∀ a, ∃ i, a < f i) ∧ ∀ i, Here G (dn i) (dn (f i)) := by
  obtain ⟨f,df,h⟩ := choice (R := fun i : Ck M G χ.V => fun a : Ck M G k.V =>
    Here G (dn i) (dn a)) (df_here G) (fun i => by obtain ⟨a,h⟩ := here G (dn i); exact ⟨up a,h⟩)
  refine ⟨f,df,fun x y l => ((h x).lt (h y)).mpr l,?_,h⟩
  intro a
  obtain ⟨b,i,u,l⟩ := here_later G (dn a)
  exact ⟨up i,show dn a < dn (f (up i)) from l.trans_eq (u.unique (h _))⟩

end
end Puente.Mag.Sequence
