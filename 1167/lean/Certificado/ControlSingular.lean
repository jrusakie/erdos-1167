import Certificado.ControlCohen
import Certificado.Solovay
open Puente OAI.PartitionConsistency.ForcingQuotient
open Erdos1167.Certificate OAI.PartitionConsistency
namespace Control1167

theorem after_cohen {M : Type} [SetModel M] [Countable M]
    (hs : Formula.Realize SetModel.E (Fin.elim0 : Fin 0 → M) SC) (n : ℕ) :
    ∃ (N : Type) (_ : SetModel N) (_ : Countable N) (k : Ic N), k.Inacc ∧
    ∃ (X : Type) (_ : Cod N X) (_ : Small N X), Ic.mk N X = k.tower n ∧
    ∃ (H : GenericFilter (Cohen k X)) (_ : Fact (Gen N H)),
    NoFold H k ∧ (target H k).Inacc ∧
    (∀ j : ℕ, PartialSC (target H k) ((target H k).beth.tower j)) ∧
    ∃ μ : Ic (Ext N H), Witness (target H k) μ := by
  obtain ⟨_,hk,h⟩ := prepared_cohen hs
  obtain ⟨c,_,_,_,F,hF,_,a,v,H,hH,b,l,j⟩ := h _ hk n
  have w : Countable (Ext M F) :=
    Function.Surjective.countable (f := vl F) (fun x => (vl_surj x).imp fun _ g => g.symm)
  exact ⟨_,inferInstance,w,_,a,_,inferInstance,inferInstance,v,H,hH,b,l,j,(j 3).witness⟩

#check @after_cohen
#print axioms after_cohen
#print axioms Puente.PartialSC.witness
#print axioms Puente.Solovay.sch
#print axioms Puente.Solovay.seq_le
#print axioms Puente.Sky.reflected
end Control1167
