import Certificado.UnionMag

/-! The positive triple relation for arbitrary new colourings.
All evaluated names refer to the very same generic filter. -/
namespace Puente
open StdTypes Tuples Cohen Points Tables OAI.PartitionConsistency.ForcingQuotient Checked
noncomputable section

def Triples {M : Type} [SetModel M] (l : Ic M) (X : Type) [Cod M X] [Small M X] [LinearOrder X]
    {S : Type} [Cod M S] (o : S) :=
  ∀ F : X → X → X → S, Df M (fun z : X × X × X => F z.1 z.2.1 z.2.2) →
    Symmetric3 F → NoFour F o → ∃ p : X → Prop, Df M p ∧ l ≤ num M p ∧
      ∀ x y z, p x → p y → p z → x < y → y < z → F x y z = o

namespace Mag.Levels
open Sequence
variable {M W : Type} [SetModel M] [Countable M] [Cod M W] [Small M W] [LinearOrder W]
  [IWO M W] {k χ : Ic M} {c : Sequence k χ} (G : GenericFilter c.Forcing) [g : Fact (Gen M G)]

theorem data_for (plan : Scheme k W)
    {F : Ck M G W → Ck M G W → Ck M G W → Ck M G (Om M)}
    (d : Df (Ext M G) (fun z : Ck M G W × Ck M G W × Ck M G W => F z.1 z.2.1 z.2.2)) :
    ∃ B : Data c W, ∀ x y z, B.col G x y z = dn (F (up x) (up y) (up z)) := by
  let L (t : Ck M G (Triple W)) := F (up (dn t 0)) (up (dn t 1)) (up (dn t 2))
  have p (i : Fin 3) : Df (Ext M G) (fun t : Ck M G (Triple W) => (up (dn t i) : Ck M G W)) :=
    Df.lift (f := fun t => Tuples.read t i) (by fun_prop)
  have f : Df (Ext M G) L := d.comp ((p 0).pair ((p 1).pair (p 2)))
  obtain ⟨_,_,T,_,_,_,v⟩ := onto (G := G) (X := Triple W) (S := Om M) ⟨L,f⟩
  obtain ⟨N,e⟩ := collect ((om_le c.high).trans_lt c.small) (df_tableCode T) (table_name T)
  obtain ⟨B,h⟩ := build plan N
  refine ⟨B,?_⟩
  intro x y z
  let t : Triple W := ![x,y,z]
  change B.H.val G t = dn (L (up t))
  rw [h]
  obtain ⟨p,hp,u⟩ := N.has G t
  rw [e] at u
  obtain ⟨q,hq,w⟩ := (v t (dn (L (up t)))).mpr rfl
  obtain ⟨r,_,b,j⟩ := hp.dir hq
  exact ((Sequence.read T t p.property _).mp u r b _ ((T.row t).mono j w)).symm

theorem triples_magidor (plan : Scheme k W) (reg : χ.Regular) (gap : (Ic.omega M).exp < χ) :
    Triples (target G k) (Ck M G W) (up Om.zero : Ck M G (Om M)) := by
  intro F d s n
  obtain ⟨D,e⟩ := data_for G plan (F := F) d
  have swap : Symmetric3 (D.col G) := by
    constructor
    · intro x y z; rw [e,e,s.swap]
    intro x y z; rw [e,e,s.turn]
  have no : NoFour (D.col G) Om.zero := by
    intro x y z w a b c u t1 t2 t3 t4
    rw [e] at t1 t2 t3 t4
    exact congrArg dn (n (up x) (up y) (up z) (up w) a b c (up u)
      (Ck.ext t1) (Ck.ext t2) (Ck.ext t3) (Ck.ext t4))
  obtain ⟨r⟩ := layout D
  obtain ⟨T⟩ := tree r G swap no reg gap
  refine ⟨T.union,T.df_union,T.large,?_⟩
  intro x y z a b c u v
  exact Ck.ext ((e (dn x) (dn y) (dn z)).symm.trans (T.homogeneous_union swap no a b c u v))

end Mag.Levels
end
end Puente
