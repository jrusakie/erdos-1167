import Fragmento.Etapas

/-! One common partial-supercompactness bound (exactly 2^k) after Cohen
suffices for constructing the Magidor sequence and for the triples. -/
namespace Puente.Bounded
open Checked OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M : Type} [SetModel M] [Countable M] {k b : Ic M}

theorem counter (u : Bound k b) :
    ∃ (N : Type) (_ : SetModel N) (_ : Countable N), Counterexample N := by
  obtain ⟨N,z,f,l,a,X,v,d,e,H,g,r,m,h,μ,w⟩ := cohen u 18
  have count : Countable (Ext N H) :=
    Function.Surjective.countable (f := vl H) (fun x => (vl_surj x).imp fun _ g => g.symm)
  have high := m.limit _ (w.room m)
  obtain ⟨c⟩ := Mag.coherent_sequence h le_rfl (w.uncountable.trans μ.lt_succ) high
  obtain ⟨G,_,gG⟩ := exists_gen (Ext N H) (Classical.arbitrary c.Forcing)
  have gen : Fact (Gen (Ext N H) G) := ⟨gG⟩
  obtain ⟨_,_,_,sing,lg,lim⟩ := Mag.Sequence.cardinals G w.regular (w.large.trans μ.lt_succ)
  obtain ⟨_,o⟩ := w.obstacle
  have pairs := Mag.Sequence.obstruction G o
  obtain ⟨tri,size⟩ := Cohen.vertices a m r e.ge
  obtain ⟨scheme⟩ := tri.scheme m h size
  have rel := Mag.Levels.triples_magidor G scheme w.regular (w.large.trans (Ic.lt_succ _))
  have count' : Countable (Ext (Ext N H) G) :=
    Function.Surjective.countable (f := vl G) (fun x => (vl_surj x).imp fun _ g => g.symm)
  exact ⟨Ext (Ext N H) G,inferInstance,count',
    Ck (Ext N H) G (target H l).V,inferInstance,inferInstance,inferInstance,inferInstance,
    sing,lg,lim,pairs.colours ck_om Om.zero,
    Ck (Ext N H) G (Ck N H (Cohen.Vertices l)),inferInstance,inferInstance,inferInstance,inferInstance,
    lift_into_power G size,rel.colours (om_up G) Om.zero⟩

end
end Puente.Bounded
