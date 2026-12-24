import Certificado.Logica
import Fragmento.Pequena
import Fragmento.Sucesiones
import Fragmento.Potencias

/-!
Reusable consequences in other statements. No assumption here is an
axiom of Lean. These consumers have no dependency on the answer to 1167.
They are outside the certified library and are checked separately.
-/
namespace Applications
open OAI.PartitionConsistency OAI.PartitionConsistency.ForcingQuotient
open Erdos1167.Certificate Puente Puente.Bounded

/-- Replace Q by any sentence over an extension of ZF. -/
theorem two_sides {T : Theory} (base : SetLanguage.ZF ⊆ T) (φ : Sentence) :
    (Consistent (T ∪ {φ}) ∧ Consistent (T ∪ {φ.neg})) ↔
      (¬ Derives T φ ∧ ¬ Derives T φ.neg) := by
  constructor
  · intro h
    exact assemble h.1 h.2
  · intro h
    exact ⟨(consistent_add_iff base φ).mpr h.2,
      (consistent_add_neg_iff base φ).mpr h.1⟩

section
variable {M I J X : Type} [SetModel M] [Cod M I] [Small M I]
  [Cod M J] [Small M J] [Cod M X] [Small M X] {k : Ic M}

/-- A measure supporting X also covers matrices of short dimensions. -/
theorem matrix_support (a : k.Inacc) (i : Ic.mk M I < k) (j : Ic.mk M J < k)
    (u : Supports k X) : Supports k (Fn M I (Fn M J X)) :=
  amplify a i (amplify a j u)

/-- Combine the local arithmetic and the transfer of support. -/
theorem first_limit (a : k.Inacc) (h : Supports k k.beth.V) :
    k.beth.exp = k.beth.succ ∧ PartialSC k k.beth.succ := by
  have e := localSch a h
  exact ⟨e, e ▸ expandBeth a h⟩
end

section
variable {M P : Type} [SetModel M] [Countable M]
  [Cod M P] [Small M P] [Preorder P] [DfOrder M P] {k : Ic M}

/-- The degree is computed at the new power, including new subsets. -/
theorem small_at_power (a : PartialSC k k.exp) (small : Ic.mk M P < k)
    (G : GenericFilter P) [Fact (Gen M G)] :
    NoFold G k ∧ PartialSC (target G k) (target G k).exp := by
  have h : PartialSC k (k.tower (0+1)) := by
    rw [Ic.tower_succ, Ic.tower_zero]
    exact a
  have v := small_preserves h small G
  rw [Ic.tower_succ, Ic.tower_zero] at v
  exact v

/-- For a forcing with the bounded chain condition, commute two successors. -/
theorem second_successor (a : Ic.omega M ≤ k) (c : Chain k P)
    (G : GenericFilter P) [Fact (Gen M G)] :
    (target G k).succ.succ = target G k.succ.succ :=
  c.successors G a 2
end

#print axioms two_sides
#print axioms matrix_support
#print axioms first_limit
#print axioms small_at_power
#print axioms second_successor
end Applications
