import Certificado.ControlSingular
import Certificado.Magidor

namespace Control1167
open Puente Checked OAI.PartitionConsistency.ForcingQuotient
open Erdos1167.Certificate OAI.PartitionConsistency

theorem after_magidor {M : Type} [SetModel M] [Countable M]
    (hs : Formula.Realize SetModel.E (Fin.elim0 : Fin 0 → M) SC) (n : ℕ) :
    ∃ (N : Type) (_ : SetModel N) (_ : Countable N) (k : Ic N), k.Inacc ∧
    ∃ (X : Type) (_ : Cod N X) (_ : Small N X), Ic.mk N X = k.tower n ∧
    ∃ (H : GenericFilter (Cohen k X)) (_ : Fact (Gen N H)),
    NoFold H k ∧ (target H k).Inacc ∧
    (∀ j : ℕ, PartialSC (target H k) ((target H k).beth.tower j)) ∧
    ∃ μ : Ic (Ext N H), Witness (target H k) μ ∧
    ∃ (c : Mag.Sequence (target H k) μ.succ) (G : GenericFilter c.Forcing)
      (_ : Fact (Gen (Ext N H) G)),
      NoFold G μ.succ ∧ NoFold G (target H k) ∧
      (target G (target H k)).cf = target G μ.succ ∧
      (target G (target H k)).Singular ∧
      (Ic.omega (Ext (Ext N H) G)).exp < (target G (target H k)).cf ∧
      (∀ i, i < target G (target H k) → i.exp < target G (target H k)) ∧
      NoPairs (Ext (Ext N H) G) (Ck (Ext N H) G (target H k).V)
        (up Om.zero : Ck (Ext N H) G (Om (Ext N H))) := by
  obtain ⟨N,z,f,k,a,X,b,d,e,H,g,r,m,h,μ,w⟩ := after_cohen hs n
  have count : Countable (Ext N H) :=
    Function.Surjective.countable (f := vl H) (fun x => (vl_surj x).imp fun _ g => g.symm)
  exact ⟨N,z,f,k,a,X,b,d,e,H,g,r,m,h,μ,w,Mag.stage m (by simpa only [Ic.tower_zero] using h 0) w⟩

#check @after_magidor
#print axioms after_magidor
#print axioms Mag.coherent_sequence
#print axioms Mag.Sequence.Name.pure
#print axioms Mag.Sequence.old
#print axioms Mag.Sequence.no_fold
#print axioms Mag.Sequence.limit
#print axioms Mag.Sequence.cof
#print axioms Mag.Sequence.obstruction
end Control1167
