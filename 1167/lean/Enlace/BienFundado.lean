import Enlace.Constructible

/-!
For the positive direction alone one can use a stronger starting theorem
*proved* by Lean, and thus work with standard finite sets. No countable
transitive model follows here from a formal consistency assertion. The
separate theorem jensen_consistency does not need this construction.
-/
namespace Puente.Enlace
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula
open Erdos1167.Certificate

/-- An external well-founded ground structure exists in Lean's metatheory.
This starts from the small transitive substructure already obtained using
downward Löwenheim-Skolem and the Mostowski collapse in GroundModels. -/
theorem ground_wf :
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop), WellFounded E ∧ Models E T := by
  obtain ⟨A,_,ha,_,hm⟩ := ZFUniverse.exists_countable_transitive_ZFC
  have : Countable A := ha.to_subtype
  let e : Shrink.{0} A ≃ A := (equivShrink.{0} A).symm
  let E : Shrink.{0} A → Shrink.{0} A → Prop := fun x y => (e x).val ∈ (e y).val
  exact ⟨_,e.injective.countable,E,
    InvImage.wf (fun x => (e x).val) ZFSet.mem_wf,
    (models_equiv E (fun x y : A => x.val ∈ y.val) e (fun _ _ => Iff.rfl) T).mpr hm⟩

theorem inner_wf (M : Type) [m : SetModel M] (h : WellFounded m.E) :
    WellFounded (inner M).mem :=
  InvImage.wf (fun x : (inner M).Domain => x.val) h

/-- Existence of a well-founded countable ZFC + GCH + square model.
Both its functions and subsets are still internal to this model. -/
theorem jensen_wf :
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop),
      WellFounded E ∧ Models E strengthened := by
  obtain ⟨M,hm,E,hw,hT⟩ := ground_wf
  let _ : SetModel M := ⟨E,hT⟩
  have h : Countable (inner M).Domain := by
    exact (show Function.Injective (fun x : (inner M).Domain => (x.val : M)) from
      Subtype.val_injective).countable
  exact ⟨_,h,_,inner_wf M hw,inner_models M⟩

theorem unconditional_jensen : Consistent strengthened := by
  obtain ⟨M,_,E,_,h⟩ := jensen_wf
  have : Nonempty M := Internal.zfc_inhabited E ((Internal.zfc_iff E).mp
    (fun φ hφ => h φ (.inl hφ)))
  exact consistent_of_model E h

/-- This variant allows *ordinary* induction on finite exponents after
proving standardness. It does not import an external powerset. -/
theorem positive_of_wf
    (p : ∀ (M : Type) [m : SetModel M] [Countable M], WellFounded m.E →
      Realize m.E Fin.elim0 CHall → Realize m.E Fin.elim0 BoxAll → Internal.Partition m.E) :
    Consistent (T ∪ {Erdos1167.FO.Q}) := by
  obtain ⟨M,hm,E,hw,h⟩ := jensen_wf
  let m : SetModel M := ⟨E,fun φ hφ => h φ (.inl hφ)⟩
  have : Nonempty M := ⟨emp⟩
  have q := p M hw (h CHall (.inr (.inr (.inl rfl)))) (h BoxAll (.inr (.inr (.inr rfl))))
  refine consistent_of_model E ?_
  rintro φ (h|rfl)
  · exact m.ax φ h
  · exact (Internal.q_iff E).mpr q

end Puente.Enlace
