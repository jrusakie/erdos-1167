import Enlace.Tamanos

/-!
The power set is internal, and so is the type of characteristic maps.
The second theorem can be used without importing any Jensen notation.
-/
namespace Puente.Enlace
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open InfinitaryCombinatorics.Jensen.Square
open OAI.PartitionConsistency.Formula
noncomputable section

variable {M : Type} [SetModel M]
local notation "E" => (SetModel.E (M := M))

theorem continuum (h : Realize E Fin.elim0 CHall) (k : Ic M) (hinf : Ic.omega M ≤ k) :
    k.exp = k.succ := by
  have hh := (power_read (input M)).mp h (omega M) k.set (pow k.set) k.succ.set
    (omega_read M) (infinite_read k hinf) (fun _ => mem_pow) (hartogs_read k)
  exact (equi_card hh).trans (Ic.card_set k.succ)

theorem gch (h : Realize E Fin.elim0 CHall) : Gch M := by
  intro α β _ _ _ _ ha _ _
  rcases le_or_gt (Ic.mk M β) (Ic.mk M α) with l | g
  · exact .inl (Ic.mk_le.mp l)
  · apply Or.inr
    apply Ic.mk_le.mp
    rw [← Ic.exp_mk,continuum h _ (Ic.infinite.mpr ha)]
    exact Ic.succ_le.mpr g

theorem square (h : Realize E Fin.elim0 BoxAll) (k : Ic M) (hinf : Ic.omega M ≤ k) :
    @Holds (S M) k.set k.succ.set :=
  (box_read (input M)).mp h _ _ _ (omega_read M) (infinite_read k hinf) (hartogs_read k)

end
end Puente.Enlace
