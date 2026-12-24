import Certificado.Contraejemplo

namespace Control1167
open Puente Erdos1167.Certificate OAI.PartitionConsistency

theorem same_world {M : Type} [SetModel M] [Countable M]
    (hs : Formula.Realize SetModel.E (Fin.elim0 : Fin 0 → M) SC) :
    ∃ (N : Type) (_ : SetModel N) (_ : Countable N), Counterexample N :=
  counterexample hs

#check @same_world
#print Counterexample
#print NoPairs
#print Triples
#print axioms same_world
#print axioms Mag.Levels.triples_magidor
#print axioms Cohen.three
#print axioms Cohen.Layer.transfer
#print axioms Points.Window.Ready.extend

end Control1167
