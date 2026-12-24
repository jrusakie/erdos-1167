import Certificado.LimiteMag

/-! Initial ordinals remain initial provided that all ground
bounded segments remain strictly smaller than the lifted type. -/
namespace Puente
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
namespace Checked

variable {M A P : Type} [SetModel M] [Cod M A] [Small M A] [LinearOrder A] [IWO M A]
  [Cod M P] [Small M P] [Preorder P] [DfOrder M P] {G : GenericFilter P} [Fact (Gen M G)]
  {k : Ic M}

scoped instance order (G : GenericFilter P) [Fact (Gen M G)] : LinearOrder (Ck M G A) :=
  LinearOrder.lift' dn (fun _ _ h => Ck.ext h)

scoped instance iwo : IWO (Ext M G) (Ck M G A) where
  le' := Df.rel₂ (S := fun x y : A => x ≤ y) (by fun_prop)
  min d h := by
    obtain ⟨x,g,w⟩ := ((IWO.wo (M := M) (α := A)).lift (G := G)).min d h
    exact ⟨x,g,fun y l => le_of_not_gt (w _ l)⟩

theorem standard (l : Ic.mk M A = k) (s : ∀ a : A, num M (fun x => x < a) < k) :
    ∃ f : A → k.V, Df M f ∧ StrictMono f ∧ Function.Surjective f := by
  obtain ⟨o,g,dg,hg,u,v⟩ := (IWO.wo (M := M) (α := A)).collapse
  have sm (a : A) : g a ε k.set := by
    apply (Ic.mem_iff (o.property.mem ((u _).mpr ⟨a,rfl⟩)) k).mpr
    have d : Df M (fun x : A => x < a) := by fun_prop
    have m : Ic.card (g a) ≤ num M (fun x => x < a) := by
      rw [← Ic.mk_el]
      have r : Df M (fun x : El (g a) => True) := by fun_prop
      rw [← num_all]
      have : Fact (Df M (fun x => x < a)) := ⟨d⟩
      obtain ⟨q,dq,hq⟩ := choice (M := M) (R := fun (x : El (g a)) y => y < a ∧ x.val = g y)
        (by fun_prop) (fun x => (v _ _).mp x.property)
      exact num_inj r d dq (fun x _ => (hq x).1) (fun x _ y _ f =>
        Subtype.ext ((hq x).2.trans ((congrArg g f).trans (hq y).2.symm)))
    exact m.trans_lt (s a)
  have ho : Ic.mk M A ≤ Ic.card o.val := by
    rw [← Ic.mk_el]
    exact Ic.mk_le.mpr ⟨fun x => ⟨g x,(u _).mpr ⟨x,rfl⟩⟩,by fun_prop,
      fun _ _ he => hg (congrArg Subtype.val he)⟩
  have hl : k.val ≤ o :=
    le_of_not_gt fun w => not_lt_of_ge (l.ge.trans ho) ((Ic.mem_iff o.property k).mp w)
  let f (x : A) : k.V := ⟨⟨g x,k.on.mem (sm x)⟩,sm x⟩
  refine ⟨f,by unfold f; fun_prop,fun x y l => (v _ _).mpr ⟨x,l,rfl⟩,?_⟩
  intro b
  obtain ⟨a,e⟩ := (u _).mp (b.property.trans_le hl)
  exact ⟨a,Subtype.ext (Subtype.ext e.symm)⟩

theorem ord_iso (n : NoFold G k) :
    ∃ f : Ck M G k.V → (target G k).V, Df (Ext M G) f ∧ StrictMono f ∧ Function.Surjective f := by
  apply standard rfl
  intro x
  exact (num_lift G (p := fun y => y < dn x) (by fun_prop)).trans_lt
    (n _ (by rw [Ic.mk_el]; exact Ic.V_lt _))

end Checked
end
end Puente
