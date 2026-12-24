import Certificado.CofMag

/-! No new subsets up to 2^χ, and the strict gap at the cofinality. -/
namespace Puente.Mag.Sequence
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M I : Type} [SetModel M] [Countable M] [Cod M I] [Small M I]
  {k χ : Ic M} {c : Sequence k χ} (G : GenericFilter c.Forcing) [g : Fact (Gen M G)]

theorem no_subsets (l : Ic.mk M I ≤ χ.exp) :
    (Ic.mk (Ext M G) (Ck M G I)).exp ≤ Ic.mk (Ext M G) (Ck M G (Fn M I Prop)) := by
  let F (X : Ck M G (Fn M I Prop)) : Fn (Ext M G) (Ck M G I) Prop :=
    ⟨fun a => dn X (dn a),Df.pred (dn X).df⟩
  have d : Df (Ext M G) F := Df.lam (Df.rel₂ (S := fun (X : Fn M I Prop) a => X a)
    (by fun_prop)) (fun X => (F X).df)
  rw [Ic.exp_mk,Ic.mk_le]
  exact Emb.of_surj d fun X => ⟨up ⟨_,old_pred G l X.df⟩,Fn.ext' fun _ => rfl⟩

theorem continuum (r : χ.Regular) (l : (Ic.omega M).exp < χ) :
    (Ic.omega (Ext M G)).exp < (target G k).cf := by
  rw [cof G r,← om_eq G]
  have s : Ic.mk M (Fn M (Om M) Prop) < χ := by
    rw [← Ic.exp_mk,Ic.mk_el]; exact l
  exact (no_subsets G ((Ic.mk_el _).trans_le (c.high.le.trans (Ic.lt_exp _).le))).trans_lt
    (no_fold_chi G _ s)

theorem cardinals (r : χ.Regular) (l : (Ic.omega M).exp < χ) :
    NoFold G χ ∧ NoFold G k ∧ (target G k).cf = target G χ ∧
    (target G k).Singular ∧ (Ic.omega (Ext M G)).exp < (target G k).cf ∧
    ∀ i, i < target G k → i.exp < target G k :=
  ⟨no_fold_chi G,no_fold G,cof G r,⟨((gap G).1.trans (gap G).2).le,
    (cof G r).trans_lt (gap G).2⟩,continuum G r l,limit G⟩

end
end Puente.Mag.Sequence
