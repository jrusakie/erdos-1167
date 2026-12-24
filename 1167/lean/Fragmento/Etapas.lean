import Fragmento.Una
import Fragmento.Protege

/-! No appeal to a global supercompact cardinal in the descent to the
intermediate model or in the transfer through the Cohen quotient. -/
namespace Puente.Bounded
open Prepare Prepare.Schedule OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M : Type} [SetModel M] {c : Schedule M} {b k : Ic M}
  {F : GenericFilter c.Low} [hF : Fact (Gen M F)] {U : GenericFilter c.Cond}
  [hU : Fact (Gen M U)] {H : GenericFilter (Upper F)} [hH : Fact (Gen (Ext M F) H)]

theorem descent {r : Ic M} (p : Projects U F) (z : Carried U r) (s : c.k ≤ r) : (target F c.k).Inacc := by
  have e := z.1
  have a := z.high s
  refine ⟨p.regular e a,(p.noFold e).upper c.high.uncountable,fun i l => ?_⟩
  obtain ⟨d,g⟩ := cover_any c.high.inf ((Ic.mk_V i).trans_lt l)
  exact (Ic.exp_mono ((Ic.mk_V i).symm.trans_le (Ic.mk_le.mpr g))).trans_lt
    (p.limit' e a (Ic.below_lt d))

theorem transfer (h : Factor U F H) (z : Carried U (topSize c)) :
    PartialSC (Factor.finalK H) (Factor.finalK H).exp := by
  have a := h.nf.upper c.high.uncountable
  have l : (Factor.finalK H).exp ≤ Ic.mk (Second H) (Twice H (Test c)) := by
    have r := tower_up H _ a.le (upper_size a.le) 1
    change (target H (target F c.k)).tower (0+1) ≤ _ at r
    rw [Ic.tower_succ, Ic.tower_zero] at r
    refine r.trans (lift_le H ?_)
    rw [Ic.mk_V]
    refine (tower_up F c.k c.high.inf (n := 0) (by rw [Ic.tower_zero]; exact c.low_size)
      (c.depth+1+(0+1))).trans (lift_le F ?_)
    rw [Ic.mk_V,Ic.mk_V]
    exact c.k.tower_mono (by omega)
  obtain ⟨e,_,v⟩ := z
  exact ⟨(h.noFold e).upper a,fun _ _ _ a => (h.normal e v).supports.mono (a.trans l)⟩

theorem prepared [Countable M] (c : Schedule M)
    (u : Bound c.k b) :
    ∃ (F : GenericFilter c.Low) (_ : Fact (Gen M F)), NoFold F c.k ∧ (target F c.k).Inacc ∧
    ∃ (H : GenericFilter (Upper F)) (_ : Fact (Gen (Ext M F) H)),
    NoFold H (target F c.k) ∧ (Factor.finalK H).Inacc ∧
    PartialSC (Factor.finalK H) (Factor.finalK H).exp := by
  obtain ⟨V,_,g⟩ := exists_gen M (default : c.Cond)
  have : Fact (Gen M V) := ⟨g⟩
  let E := lowerFilter V
  have f : Fact (Gen M E) := ⟨lower_gen g⟩
  have p : Projects V E := fun _ => Iff.rfl
  have z : Carried V (topSize c) := carry u
  have d := p.noFold z.1
  let J := p.upperFilter d
  have j : Fact (Gen (Ext M E) J) := ⟨p.upper_gen d⟩
  have r : Factor V E J := p.factor d
  have a := transfer r z
  exact ⟨E,f,d,descent p z (top_ge c),J,j,r.noFold z.1,a.inacc (Ic.lt_exp _).le,a⟩

theorem cohen [Countable M] (u : Bound k b) (n : ℕ) :
    ∃ (N : Type) (_ : SetModel N) (_ : Countable N) (j : Ic N), j.Inacc ∧
    ∃ (X : Type) (_ : Cod N X) (_ : Small N X), Ic.mk N X = j.tower n ∧
    ∃ (H : GenericFilter (Cohen j X)) (_ : Fact (Gen N H)),
    NoFold H j ∧ (target H j).Inacc ∧
    PartialSC (target H j) (target H j).exp ∧
    ∃ μ : Ic (Ext N H), Witness (target H j) μ := by
  have p : Supports k k.beth.V := by
    obtain ⟨D,h⟩ := u.measure b.set (Ic.card_set _).le
    apply h.supports.mono
    rw [Ic.mk_V,Ic.mk_el,Ic.card_set]
    exact u.limit.beth (u.uncountable.le.trans u.strict.le) u.strict
  obtain ⟨μ,w⟩ := Reflection.witness u.inacc p
  let c : Schedule M := ⟨k,u.inacc,μ,w.lt,n⟩
  obtain ⟨G,g,f,a,J,z,r,d,v⟩ := Puente.Bounded.prepared c u
  have count : Countable (Ext M G) :=
    Function.Surjective.countable (f := vl G) (fun x => (vl_surj x).imp fun _ h => h.symm)
  have w' := (lowOld G).retains.witness f w
  have w'' := (cohenOld J a w'.lt).retains.witness r w'
  exact ⟨_,inferInstance,count,_,a,_,inferInstance,inferInstance,site_size G,J,z,r,d,v,_,w''⟩

end
end Puente.Bounded
