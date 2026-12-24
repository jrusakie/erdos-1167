import Enlace.Relectura
import Certificado.Interna
import SquareConstructible

/-!
The internal Jensen theorem. The external dependency is read as-is from
the pinned Jensen package. Its L, GCH and square are translated to the
membership language used by #1167. The source theory has no hypothesis
on cardinal arithmetic. In particular we do not specialize an ambient
V = L hypothesis or take the external powerset of this countable L.
-/
namespace Puente.Enlace
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula
open InfinitaryCombinatorics.Jensen.Square
open Erdos1167.Certificate
noncomputable section

abbrev T : OAI.PartitionConsistency.Theory := SetLanguage.ZF ∪ {SetLanguage.AC}

def VL : Sentence := internalize Axioms.vl_axiom
def CHall : Sentence := internalize (gch_sentence_l kpair_convention_l)
def BoxAll : Sentence := internalize InfinitaryCombinatorics.Jensen.Square.statement

def strengthened : OAI.PartitionConsistency.Theory := T ∪ {VL,CHall,BoxAll}

variable {N : Structure.{0}}

theorem box_read (z : N.Models ZF) :
    Realize N.mem Fin.elim0 BoxAll ↔
      ∀ ω κ θ, N.IsOmega ω → N.IsInfiniteCardinal (pairs z) ω κ →
        N.IsHartogsNumber (pairs z) θ κ → Holds κ θ :=
  (internalize_iff z.1 _).trans (statement_iff z)

theorem power_read (z : N.Models ZF) :
    Realize N.mem Fin.elim0 CHall ↔ GCH_d (pairs z) := by
  refine (internalize_iff z.1 _).trans ?_
  rw [Structure.satisfiesSentence_iff]
  constructor
  · intro h
    exact (gch_sat_l (pairs z) z.1 (⟨Fin.elim0,fun _ => Classical.choice N.nonempty⟩ :
      Env N 0)).mp (h _)
  · exact fun h f => (gch_sat_l (pairs z) z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr h

/-- All four assertions hold in the same internal structure. -/
theorem of_vl (z : N.Models ZF) (vl : N.SatisfiesSentence Axioms.vl_axiom) :
    Models N.mem strengthened := by
  rintro φ (h | rfl | rfl | rfl)
  · exact output (js_zfc_l z vl) φ h
  · exact (internalize_iff z.1 _).mpr vl
  · exact (power_read z).mpr (js_gch_l z vl)
  · exact (box_read z).mpr (fun _ _ _ => constructible z vl)

def inner (M : Type) [SetModel M] : Structure.{0} :=
  l_model_l (ZF.models_kpi_l (input M))

theorem inner_models (M : Type) [SetModel M] : Models (inner M).mem strengthened :=
  of_vl (l_model_zf_l (input M)) (l_model_vl_l _)

/-- Membership-calculus relative consistency of ZFC + V=L + GCH + □.
No use is made of the desired assertion Q. -/
theorem jensen_consistency (hc : Consistent (SetLanguage.ZF ∪ {SetLanguage.AC})) :
    Consistent ((SetLanguage.ZF ∪ {SetLanguage.AC}) ∪ {VL,CHall,BoxAll}) := by
  obtain ⟨M,_,_,E,he⟩ := Completeness.exists_countable_model hc
  let _ : SetModel M := ⟨E,he⟩
  have := (inner M).nonempty
  exact consistent_of_model (inner M).mem (inner_models M)

/-- The only remaining premise here is combinatorial and internal.
It ranges over arbitrary countable structures with GCH and square. -/
theorem positive_of_combinatorics
    (p : ∀ (M : Type) [m : SetModel M] [Countable M],
      Realize m.E Fin.elim0 CHall → Realize m.E Fin.elim0 BoxAll → Internal.Partition m.E)
    (hc : Consistent T) : Consistent (T ∪ {Erdos1167.FO.Q}) := by
  obtain ⟨M,hn,hm,E,he⟩ := Completeness.exists_countable_model (jensen_consistency hc)
  let m : SetModel M := ⟨E,fun φ hφ => he φ (.inl hφ)⟩
  have q := p M (he CHall (.inr (.inr (.inl rfl)))) (he BoxAll (.inr (.inr (.inr rfl))))
  refine consistent_of_model E ?_
  rintro φ (h|rfl)
  · exact m.ax φ h
  · exact (Internal.q_iff E).mpr q

end
end Puente.Enlace
