import Certificado.Despliegue

/-! A condition above the lower generic evaluates to a Cohen condition
of the intermediate model. This evaluation is jointly definable. -/
namespace Puente.Prepare.Schedule
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M : Type} [SetModel M] {c : Schedule M} {F : GenericFilter c.Low}
  [hF : Fact (Gen M F)] {p q : c.Cond}

theorem graph_short (e : NoFold F c.k) (g : Gm F (cut p)) :
    num (Ext M F) (graph F p) < target F c.k := by
  let R := row p.val c.k
  have d : Df (Ext M F) (graph F p) := Df.sec (f := fun z : Ck M F c.Cond => graph F (dn z)) (graph_df F) (up p)
  have : Fact (Df (Ext M F) (graph F p)) := ⟨d⟩
  obtain ⟨f,df,j⟩ := choice (M := Ext M F)
    (R := fun (z : {z // graph F p z}) (t : Ck M F (El R)) => reports F (dn t).val z.val)
    ((reports_df F R).comp (f := fun z : {z // graph F p z} × Ck M F (El R) => (z.2,z.1.val)) (by fun_prop))
    fun z => by
      obtain ⟨t,l,w⟩ := z.property
      exact ⟨up ⟨t,l⟩,w⟩
  rw [num_sub]
  refine lt_of_le_of_lt (Ic.mk_le.mpr ⟨f,df,?_⟩) (e _ ((Ic.mk_el R).trans_lt
    (p.property.width c.last)))
  intro z y h
  exact Subtype.ext ((consistent g (dn (f z)).property (dn (f y)).property (j z) (j y)).1
    (congrArg (fun t : Ck M F (El R) => (dn t).val) h))

variable (F) in
abbrev Legal := {z : Ck M F c.Cond // Gm F (cut (dn z))}

instance : Fact (Df (Ext M F) (fun z : Ck M F c.Cond => Gm F (cut (dn z)))) := ⟨assigned_df F⟩

def eval (e : NoFold F c.k) (p : c.Cond) (g : Gm F (cut p)) : Upper F :=
  ⟨⟨graph F p,Df.sec (f := fun z : Ck M F c.Cond => graph F (dn z)) (graph_df F) (up p)⟩,graph_short e g,by
    rintro x b d ⟨t,l,a⟩ ⟨u,m,w⟩
    exact (consistent g l m a w).2 rfl⟩

theorem eval_df (e : NoFold F c.k) :
    Df (Ext M F) (fun z : Legal F => eval e (dn z.val) z.property) := by
  unfold eval
  apply Df.subMk
  apply Df.lam (h := fun (z : Legal F) => graph F (dn z.val))
  exact (graph_df F).comp (f := fun z : Legal F × Bits F => (z.1.val,z.2)) (by fun_prop)

theorem eval_mono (e : NoFold F c.k) (g : Gm F (cut p)) (v : Gm F (cut q)) (l : q ≤ p) :
    eval e q v ≤ eval e p g := fun z => graph_mono (p := q) (q := p) (F := F) (z := z) l

end
end Puente.Prepare.Schedule
