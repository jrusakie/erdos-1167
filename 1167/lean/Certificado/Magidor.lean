import Certificado.ParesMag

/-! Magidor stage for the exact singular witness. No external
well-foundedness is assumed at this point or in the resulting model. -/
namespace Puente.Mag
open OAI.PartitionConsistency.ForcingQuotient Checked
noncomputable section
variable {M : Type} [SetModel M] [Countable M] {k μ : Ic M}

theorem stage (a : k.Inacc) (p : PartialSC k k.beth) (w : Witness k μ) :
    ∃ (c : Sequence k μ.succ) (G : GenericFilter c.Forcing) (_ : Fact (Gen M G)),
      NoFold G μ.succ ∧ NoFold G k ∧ (target G k).cf = target G μ.succ ∧
      (target G k).Singular ∧ (Ic.omega (Ext M G)).exp < (target G k).cf ∧
      (∀ i, i < target G k → i.exp < target G k) ∧
      NoPairs (Ext M G) (Ck M G k.V) (up Om.zero : Ck M G (Om M)) := by
  have l := a.limit _ (w.room a)
  have v : k.exp ≤ k.beth := by
    have e := k.tower_lt 1
    rw [show 1 = 0+1 from rfl,Ic.tower_succ,Ic.tower_zero] at e
    exact e.le
  obtain ⟨c⟩ := coherent_sequence p v (w.uncountable.trans μ.lt_succ) l
  obtain ⟨G,_,g⟩ := exists_gen M (Classical.arbitrary c.Forcing)
  have fact : Fact (Gen M G) := ⟨g⟩
  obtain ⟨u,b,e,r,d,f⟩ := Sequence.cardinals G w.regular (w.large.trans μ.lt_succ)
  obtain ⟨_,h⟩ := w.obstacle
  exact ⟨c,G,fact,u,b,e,r,d,f,Sequence.obstruction G h⟩

end
end Puente.Mag
