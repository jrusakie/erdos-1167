import Certificado.Limite

/-!
For every prescribed finite depth the lower extension has a genuine
inaccessible, and an extension by the full Cohen poset at that cardinal
has the local supercompactness past internal beth-omega needed by the last forcing.
-/
namespace Puente.Prepare.Schedule
open Filter OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {c : Schedule M} {F : GenericFilter c.Low} [hF : Fact (Gen M F)] {U : GenericFilter c.Cond}
  [hU : Fact (Gen M U)] {H : GenericFilter (Upper F)} [hH : Fact (Gen (Ext M F) H)]

namespace Factor
variable [Countable M] (h : Factor U F H)
include h

theorem sufficient (u : Super c.k) (j : ℕ) :
    PartialSC (finalK H) ((finalK H).beth.tower j) := by
  have a := h.nf.upper c.high.uncountable
  have l : (finalK H).beth.tower j ≤ Ic.mk (Second H) (Twice H (c.k.beth.tower j).V) := by
    refine (target_long H a.le (upper_size a.le) j).trans (lift_le H ?_)
    rw [Ic.mk_V]
    exact target_long F c.high.inf (m := 0) (by rw [Ic.tower_zero]; exact c.low_size) j
  refine ⟨(h.noFold (protected_full U u)).upper a,fun _ _ _ e => ?_⟩
  exact (h.supported u ((c.k.lt_beth.le.trans (c.k.beth.tower_ge j)).trans_eq (Ic.mk_V _).symm)
    (Ic.mk_V (c.k.beth.tower j)).le).mono (e.trans l)

theorem final_high (u : Super c.k) : (finalK H).Inacc :=
  (h.sufficient u 0).inacc (Ic.lt_beth _ |>.le.trans (Ic.tower_ge _ _))

end Factor

theorem prepared [Countable M] (u : Super c.k) :
    ∃ (F : GenericFilter c.Low) (_ : Fact (Gen M F)), NoFold F c.k ∧ (target F c.k).Inacc ∧
    ∃ (H : GenericFilter (Upper F)) (_ : Fact (Gen (Ext M F) H)),
    NoFold H (target F c.k) ∧ (target H (target F c.k)).Inacc ∧
    ∀ j : ℕ, PartialSC (target H (target F c.k)) ((target H (target F c.k)).beth.tower j) := by
  obtain ⟨V,_,g⟩ := exists_gen M (default : c.Cond)
  have : Fact (Gen M V) := ⟨g⟩
  let E := lowerFilter V
  have f : Fact (Gen M E) := ⟨lower_gen g⟩
  have p : Projects V E := fun _ => Iff.rfl
  have a := protected_full V u
  have b := p.noFold a
  let J := p.upperFilter b
  have j : Fact (Gen (Ext M E) J) := ⟨p.upper_gen b⟩
  have r : Factor V E J := p.factor b
  exact ⟨E,f,b,p.high u,J,j,r.noFold a,r.final_high u,r.sufficient u⟩

end
end Puente.Prepare.Schedule
