import Certificado.ControlMagidor
import Certificado.TransportarColores

/-! The two relations in one and the same model. The universal
quantifiers on the colourings are internal to that model. -/
namespace Puente
open OAI.PartitionConsistency.ForcingQuotient Checked OAI.PartitionConsistency Erdos1167.Certificate
noncomputable section

def Counterexample (M : Type) [SetModel M] :=
  ∃ (L : Type) (_ : Cod M L) (_ : Small M L) (_ : LinearOrder L) (_ : IWO M L),
    (Ic.mk M L).Singular ∧ (Ic.omega M).exp < (Ic.mk M L).cf ∧
    (∀ i, i < Ic.mk M L → i.exp < Ic.mk M L) ∧ NoPairs M L (Om.zero (M := M)) ∧
    ∃ (X : Type) (_ : Cod M X) (_ : Small M X) (_ : LinearOrder X) (_ : IWO M X),
      Ic.mk M X ≤ (Ic.mk M L).exp ∧ Triples (Ic.mk M L) X (Om.zero (M := M))

theorem counterexample {M : Type} [SetModel M] [Countable M]
    (hs : Formula.Realize SetModel.E (Fin.elim0 : Fin 0 → M) SC) :
    ∃ (N : Type) (_ : SetModel N) (_ : Countable N), Counterexample N := by
  obtain ⟨N,z,f,k,a,X,b,d,e,H,g,r,m,h,μ,w,c,G,gG,_,_,_,sing,lg,lim,pairs⟩ :=
    Control1167.after_magidor hs 18
  have count : Countable (Ext N H) :=
    Function.Surjective.countable (f := vl H) (fun x => (vl_surj x).imp fun _ g => g.symm)
  obtain ⟨tri,size⟩ := Cohen.vertices a m r e.ge
  have u : PartialSC (target H k) (target H k).exp := by
    have j : PartialSC (target H k) (target H k).beth := by simpa only [Ic.tower_zero] using h 0
    exact ⟨j.1,fun Y _ _ l => j.2 Y (l.trans (Ic.beth_limit m.inf _ (Ic.lt_beth _)).le)⟩
  obtain ⟨scheme⟩ := tri.scheme m u size
  have rel := Mag.Levels.triples_magidor G scheme w.regular (w.large.trans (Ic.lt_succ _))
  have count' : Countable (Ext (Ext N H) G) :=
    Function.Surjective.countable (f := vl G) (fun x => (vl_surj x).imp fun _ g => g.symm)
  exact ⟨Ext (Ext N H) G,inferInstance,count',
    Ck (Ext N H) G (target H k).V,inferInstance,inferInstance,inferInstance,inferInstance,
    sing,lg,lim,pairs.colours ck_om Om.zero,
    Ck (Ext N H) G (Ck N H (Cohen.Vertices k)),inferInstance,inferInstance,inferInstance,inferInstance,
    lift_into_power G size,rel.colours (om_up G) Om.zero⟩

end
end Puente
