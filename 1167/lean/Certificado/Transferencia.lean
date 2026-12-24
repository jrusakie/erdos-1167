import Certificado.Interna
import Puente.Godel

/-!
A relative-consistency reduction in the SAME proof calculus. We use
the internal constructible structure and internal forcing over arbitrary
countable models from #1176, without importing that problem's sentence.
Below, the two open premises are derivability of *specific translations*.
They are not asserted as axioms and are not part of the target signatures.
-/
open OAI.PartitionConsistency OAI.PartitionConsistency.Formula
open Puente
namespace Erdos1167.Certificate.Transfer
open Internal

/-- Notation only. The independent specification uses the displayed union. -/
abbrev T : Theory := SetLanguage.ZF ∪ {SetLanguage.AC}

theorem shared_theory : Erdos1176.Sent.ZFC = SetLanguage.ZF ∪ {SetLanguage.AC} := rfl

theorem constructible_interpretation (M : Type) [SetModel M] :
    Models (EE (M := M)) (SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {Puente.GCH}) ∧
    @Cst (Od M) (modelL M) ∧ @Gch (Od M) (modelL M) :=
  ⟨models_L_GCH,cst_L,gch_L⟩

theorem positive_interface :
    Derives T (itp FO.Q) ↔
      ∀ (M : Type) [SetModel M] [Countable M], Internal.Partition (EE (M := M)) := by
  constructor
  · intro d M m _
    exact (q_iff _).mp ((rd_itp_sentence (M := M) _).mp (d.sound _ _ m.ax))
  · intro h
    refine derives_of_models emptySet_mem fun M _ _ E hE => ?_
    let _ : SetModel M := ⟨E,hE⟩
    exact (rd_itp_sentence (M := M) _).mpr ((q_iff _).mpr (h M))

/-- The order, the relation, and every name are model objects. -/
theorem negative_interface :
    Derives (T ∪ {SC}) (forceable FO.Q.neg) ↔
      ∀ (M : Type) [m : SetModel M] [Countable M],
        (∃ k, Supercompact m.E k) → ∃ (P R : M) (ho : IsOrd P R), Forced ho FO.Q.neg := by
  constructor
  · intro d M m _ h
    refine (rd_forceable (M := M) _).mp (d.sound m.E Fin.elim0 ?_)
    rintro φ (hφ|hφ)
    · exact m.ax φ hφ
    · rw [Set.mem_singleton_iff.mp hφ]
      exact (sc_iff _).mpr h
  · intro h
    refine derives_of_models (Or.inl emptySet_mem) fun M _ _ E hE => ?_
    let _ : SetModel M := ⟨E,fun φ hφ => hE φ (.inl hφ)⟩
    exact (rd_forceable (M := M) _).mpr (h M ((sc_iff E).mp (hE SC (.inr rfl))))

/-- A proof of the constructible translation suffices. The input proof of
consistency is used on the translated *closed* contradiction. -/
theorem by_constructibility {φ : Sentence} (d : Derives T (itp φ)) (hc : Consistent T) :
    Consistent (T ∪ {φ}) := by
  apply (consistent_add_iff Set.subset_union_left _).mpr
  intro dn
  have negL : Derives T (itp φ).neg :=
    derives_itp (dn.weaken Set.subset_union_left)
  exact closed_consistency hc (negL.impE d)

/-- The construction of L and its GCH theorem need not be supplied by a
caller. All powersets here are predicates definable in that same structure. -/
theorem positive_of_internal
    (p : ∀ (M : Type) [m : SetModel M] [Countable M],
      Cst M → Gch M → Internal.Partition m.E) (hc : Consistent T) :
    Consistent (T ∪ {FO.Q}) := by
  refine by_constructibility (positive_interface.mpr ?_) hc
  intro M _ _
  let _ := modelL M
  exact p (Od M) cst_L gch_L

theorem negative_of_internal
    (h : ∀ (M : Type) [m : SetModel M] [Countable M],
      (∃ k, Supercompact m.E k) → ∃ (P R : M) (ho : IsOrd P R), Forced ho FO.Q.neg)
    (hc : Consistent (T ∪ {SC})) : Consistent (T ∪ {FO.Q.neg}) :=
  consistent_of_forceable_over (negative_interface.mpr h) hc

/-- Local translations compose without an assertion of indestructibility,
or a proof that a large cardinal exists in the ambient universe. -/
theorem two_steps {A B C : Sentence}
    (d₁ : Derives (T ∪ {A}) (forceable B)) (d₂ : Derives (T ∪ {B}) (forceable C)) :
    Consistent (T ∪ {A}) → Consistent (T ∪ {C}) :=
  fun hc => consistent_of_forceable_over d₂ (consistent_of_forceable_over d₁ hc)

/-- A finite tower of internal forcings can also be presented by one
nested sentence, without claiming their product has any closure property. -/
theorem tower {A C : Sentence} (n : ℕ)
    (hc : Consistent (T ∪ {A})) (d : Derives (T ∪ {A}) (forceable^[n+1] C)) :
    Consistent (T ∪ {C}) := by
  have H : Consistent (T ∪ {forceable^[n] C}) :=
    consistent_of_forceable_over (by rw [Function.iterate_succ_apply'] at d; exact d) hc
  clear d hc
  induction n with
  | zero => exact H
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at H
    exact ih (consistent_of_forceable_over (.hyp (.inr rfl)) H)

/-- Conditional package. Both premises specify actual obligations in the
calculus. This is intentionally not named as any of the five targets. -/
theorem conditional_package (p : Derives T (itp FO.Q))
    (n : Derives (T ∪ {SC}) (forceable FO.Q.neg)) :
    (Consistent T → Consistent (T ∪ {FO.Q})) ∧
    (Consistent (T ∪ {SC}) → Consistent (T ∪ {FO.Q.neg})) ∧
    (Consistent (T ∪ {SC}) → Consistent (T ∪ {FO.Q}) ∧ Consistent (T ∪ {FO.Q.neg})) ∧
    (Consistent (T ∪ {SC}) → ¬ Derives T FO.Q ∧ ¬ Derives T FO.Q.neg) ∧
    (Consistent T → ¬ Derives T FO.Q.neg) := by
  have pos := by_constructibility p
  have neg := consistent_of_forceable_over n
  exact ⟨pos,neg,fun h => ⟨pos (h.mono Set.subset_union_left),neg h⟩,
    fun h => assemble (pos (h.mono Set.subset_union_left)) (neg h),
    fun h => (consistent_add_iff Set.subset_union_left _).mp (pos h)⟩

end Erdos1167.Certificate.Transfer
