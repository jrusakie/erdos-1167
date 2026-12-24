import Certificado.Contraejemplo
import Certificado.FlechaTernas

/-!
The negative relative consistency theorem. Completeness is used with
arbitrary countable models. Only the *specific* standard arities 2 and 3
are used in the instance of the sentence that fails.
-/
open OAI.PartitionConsistency Erdos1167.Certificate

namespace Puente.Reading
open StdTypes Erdos1167.FO.Controls
noncomputable section

variable {M : Type} [SetModel M]
local notation "E" => (SetModel.E (M := M))

theorem target_sizes (d : M) (hi : Ic.omega M ≤ Ic.card d) :
    ∀ i t, Edge E (cd (targets d)) i t → Erdos1167.FO.Controls.Le E (numeral M 3).val t := by
  intro i t h
  obtain ⟨j,_,hj⟩ := (in_graph (targets d) i t).mp h
  change t = targets d j at hj
  rw [hj,le,← Ic.card_le]
  by_cases z : j = Om.zero
  · rw [z,targets_zero,Ic.numeral_card]
    exact (Ic.nat_lt_omega M 3).le.trans hi
  · rw [targets_other z]

theorem fails (h : Counterexample M) : ¬ Internal.Partition E := by
  obtain ⟨L,_,_,_,_,sg,_,_,pairs,X,_,_,_,_,bound,tr⟩ := h
  have two : Two E (omega M) := two_iff.mpr
    ⟨Om.succ Om.zero,Om.zero,Om.succ_ne_zero _⟩
  intro q
  exact reject_pairs pairs (q (omega M) (omega_iff.mpr rfl) _ (numeral M 2).property
    (numeral_two.mpr le_rfl) _ (succ_iff.mpr rfl) (all M L) (le.mpr (Ic.card_le.mp sg.inf))
    (omega M) two _ (funOn (targets (all M L))) (target_sizes _ sg.inf)
    (pow (all M L)) (pow_iff.mpr rfl) (accept_triples sg.inf bound tr))

theorem failure (h : Counterexample M) : Formula.Realize E Fin.elim0 Erdos1167.FO.Q.neg :=
  fun q => fails h ((Internal.q_iff E).mp q)

end
end Puente.Reading

namespace Erdos1167.Certificate
open Puente

theorem negative_relative_consistency :
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {SC}) →
      Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {Erdos1167.FO.Q.neg}) := by
  intro h
  obtain ⟨M,_,E,hz,hs⟩ := Internal.supercompact_world.mp h
  let _ : SetModel M := ⟨E,(Internal.zfc_iff E).mpr hz⟩
  obtain ⟨N,m,c,w⟩ := counterexample (M := M) ((Internal.sc_iff E).mpr hs)
  exact Internal.negative_world.mpr ⟨N,c,m.E,(Internal.zfc_iff m.E).mp m.ax,Reading.fails w⟩

end Erdos1167.Certificate
