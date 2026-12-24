import Fragmento.Reserva

/-!
The stronger profile, all at the *same* lambda. In particular the
triple relation already holds on a set of size exactly 2^lambda.
-/
namespace Puente.Bounded.Finite
open Checked OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M : Type} [SetModel M] {b : Prop} {d : ℕ}

def Profile (b : Prop) (d : ℕ) (M : Type) [SetModel M] :=
  ∃ (L : Type) (_ : Cod M L) (_ : Small M L) (_ : LinearOrder L) (_ : IWO M L)
    (μ : Ic M), Witness (Ic.mk M L) μ ∧ (Ic.mk M L).cf = μ.succ ∧
    Above b (Ic.mk M L) ∧ next (Ic.mk M L) d ≤ (Ic.mk M L).exp ∧
    (Ic.mk M L).Singular ∧ (Ic.omega M).exp < (Ic.mk M L).cf ∧
    (∀ i, i < Ic.mk M L → i.exp < Ic.mk M L) ∧ NoPairs M L (Om.zero (M := M)) ∧
    ∃ (X : Type) (_ : Cod M X) (_ : Small M X) (_ : LinearOrder X) (_ : IWO M X),
      Ic.mk M X = (Ic.mk M L).exp ∧ Triples (Ic.mk M L) X (Om.zero (M := M))

theorem Profile.basic (p : Profile b d M) : Counterexample M := by
  obtain ⟨L,_,_,_,_,_,_,_,_,_,s,h,l,w,X,_,_,_,_,e,t⟩ := p
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,s,h,l,w,
    X,inferInstance,inferInstance,inferInstance,inferInstance,e.le,t⟩

theorem Profile.gap (p : Profile b d M) (i : 2 ≤ d) : ¬ CHolds M := by
  obtain ⟨L,_,_,_,_,_,_,_,_,v,s,_⟩ := p
  exact fun h => (large_gap _ i).not_ge (v.trans_eq (h _ s.inf))

theorem counter [Countable M] (s : Stock b d M) (i : 17 ≤ d) :
    ∃ (N : Type) (_ : SetModel N) (_ : Countable N), Profile b d N := by
  obtain ⟨k,μ,u,w,t⟩ := s
  have j : 1 ≤ d := by omega
  obtain ⟨N,z,f,l,a,t',X,v,oX,e,H,g,r,m,h,μ,w⟩ := cohen d j u w t
  have count : Countable (Ext N H) :=
    Function.Surjective.countable (f := vl H) (fun x => (vl_surj x).imp fun _ g => g.symm)
  have high := m.limit _ (w.room m)
  obtain ⟨c⟩ := Mag.coherent_sequence h le_rfl (w.uncountable.trans μ.lt_succ) high
  obtain ⟨G,_,gG⟩ := exists_gen (Ext N H) (Classical.arbitrary c.Forcing)
  have gen : Fact (Gen (Ext N H) G) := ⟨gG⟩
  obtain ⟨_,_,_,sing,lg,lim⟩ := Mag.Sequence.cardinals G w.regular (w.large.trans μ.lt_succ)
  obtain ⟨_,o⟩ := w.obstacle
  have pairs := Mag.Sequence.obstruction G o
  obtain ⟨tri,size⟩ := Cohen.on_checked a m r i e.ge
  obtain ⟨scheme⟩ := tri.scheme m h size
  have rel := Mag.Levels.triples_magidor G scheme w.regular (w.large.trans (Ic.lt_succ _))
  have count' : Countable (Ext (Ext N H) G) :=
    Function.Surjective.countable (f := vl G) (fun x => (vl_surj x).imp fun _ g => g.symm)
  have t'' := (keep H a j e t').lift G (n := 1) (by
    rw [Ic.tower_succ _ 0,Ic.tower_zero]; exact mag_size c)
  obtain ⟨x,y⟩ := finish G w
  obtain ⟨gap,power⟩ := interval H c G a j e
  exact ⟨Ext (Ext N H) G,inferInstance,count',
    Ck (Ext N H) G (target H l).V,inferInstance,inferInstance,inferInstance,inferInstance,
    _,x,y,t'',gap,sing,lg,lim,pairs.colours ck_om Om.zero,
    Ck (Ext N H) G (Ck N H (Cohen.SiteSet l d)),inferInstance,inferInstance,inferInstance,inferInstance,
    power.symm,rel.colours (om_up G) Om.zero⟩


end
end Puente.Bounded.Finite
