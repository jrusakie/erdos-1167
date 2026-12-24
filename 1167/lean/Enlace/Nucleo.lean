import Enlace.Clubes
import Enlace.BienFundado
import Certificado.Fundacion

/-!
The internal combinatorial implication is isolated here. The other
premises, including standard omega and well-foundedness, are supplied
by proved theorems. None is added to the target first-order theory.
-/
namespace Puente.Enlace
open OAI.PartitionConsistency
open Erdos1167.Certificate

def Arithmetic (M : Type) [SetModel M] : Prop :=
  ∀ k : Ic M, Ic.omega M ≤ k → k.exp = k.succ

def ClubSystems (M : Type) [SetModel M] : Prop :=
  ∀ k : Ic M, Ic.omega M ≤ k → Walk.Square k

theorem witness :
    ∃ (M : Type) (_ : Countable M) (_ : SetModel M) (_ : Founded M),
      Arithmetic M ∧ Gch M ∧ ClubSystems M := by
  obtain ⟨M,hm,E,hw,h⟩ := jensen_wf
  let m : SetModel M := ⟨E,fun φ hφ => h φ (.inl hφ)⟩
  have hc := h CHall (.inr (.inr (.inl rfl)))
  have hb := h BoxAll (.inr (.inr (.inr rfl)))
  exact ⟨M,hm,m,⟨hw⟩,continuum hc,gch hc,walks hb⟩

theorem positive_of_nsu
    (p : ∀ (M : Type) [SetModel M] [Founded M], Arithmetic M → ClubSystems M → Reading.NSU M) :
    Consistent (T ∪ {Erdos1167.FO.Q}) := by
  obtain ⟨M,_,m,w,hc,_,hb⟩ := witness
  have : Nonempty M := ⟨emp⟩
  refine consistent_of_model m.E ?_
  rintro φ (h|rfl)
  · exact m.ax φ h
  · exact Reading.faithful.mpr (p M hc hb)

end Puente.Enlace
