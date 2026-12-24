import Fragmento.Sentencia
import Certificado.Soporte

/-!
Second reading of the local sentence. In the actual universe of sets
the cardinal predicate is the one on ultras on the subtype of small
subsets. No restriction to internal maps in this reading.
-/
open Set Filter Cardinal OAI.PartitionConsistency OAI.PartitionConsistency.Formula
open Erdos1176.Sent
namespace Erdos1167.Certificate.Local
open FO Erdos1167.Certificate.Measure
universe u

variable {n : ℕ} (v : Fin n → ZFSet.{u})

theorem read_limit (i : Fin n) :
    Realize ZFUniverse.E v (limitAt i) ↔
      ∀ X : ZFSet.{u}, ¬ Nonempty (v i ↪ X) → ¬ Nonempty (v i ↪ X.powerset) := by
  simp only [limitAt, Formula.neg, realize_rename, Realize, realize_injects, FO.realize_isPow]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]

theorem read_measure (j i : Fin n) :
    Realize ZFUniverse.E v (oneMeasure j i) ↔ ∃ U, OnSet (v j) (v i) U := by
  simp only [oneMeasure, OnSet, onSet, realize_rename, Realize, FO.realize_isPow,
    read_ultra, read_complete, read_small, read_fine, read_normal]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]

theorem concrete :
    Realize ZFUniverse.E.{u} Fin.elim0 Hyp ↔
      ∃ K B : ZFSet.{u}, ¬ Nonempty (K ↪ om.{u}) ∧ ¬ Nonempty (B ↪ K) ∧
        (∀ X : ZFSet.{u}, ¬ Nonempty (B ↪ X) → ¬ Nonempty (B ↪ X.powerset)) ∧
        ∃ U, OnSet K B U := by
  simp only [Hyp, Formula.neg, Realize, realize_isOmega, realize_injects, read_limit, read_measure]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]

theorem copies {A B : ZFSet.{u}} {X Y : Type u} (a : X ≃ A) (b : Y ≃ B) :
    (¬ Nonempty (B ↪ A)) ↔ #X < #Y := by
  rw [← R0,R0_iff b a,not_le]

theorem closed {B : ZFSet.{u}} {Y : Type u} (b : Y ≃ B) :
    (∀ X : ZFSet.{u}, ¬ Nonempty (B ↪ X) → ¬ Nonempty (B ↪ X.powerset)) ↔
      IsStrongPrelimit #Y := by
  constructor
  · intro h α hα
    obtain ⟨X,⟨x⟩⟩ := exists_set α.ord.ToType
    have d := (copies (powEquiv x) b).mp (h X ((copies x b).mpr (by simpa using hα)))
    simpa using d
  · intro h X hx
    obtain ⟨A,⟨a⟩⟩ := exists_type X
    exact (copies (powEquiv a) b).mpr (by simpa using h ((copies a b).mp hx))

theorem faithful :
    Realize ZFUniverse.E.{u} Fin.elim0 Hyp ↔
      ∃ κ δ : Cardinal.{u}, ℵ₀ < κ ∧ κ < δ ∧ δ.IsStrongLimit ∧
        Cardinal.IsLambdaSupercompact κ δ := by
  rw [concrete]
  constructor
  · rintro ⟨K,B,hK,hB,hp,h⟩
    obtain ⟨L,⟨k⟩⟩ := exists_type K
    obtain ⟨Y,⟨b⟩⟩ := exists_type B
    have t := (uncountable_iff k).mp hK
    have m := (copies k b).mp hB
    refine ⟨_,_,t,m,⟨((bot_le : (⊥ : Cardinal) ≤ _).trans_lt m).ne', (closed b).mp hp⟩,?_⟩
    exact (local_iff t m.le).mp (Textbook.supercompactUpTo_of_one le_rfl ((onSet_iff b k).mp h))
  · rintro ⟨κ,δ,t,m,hp,h⟩
    obtain ⟨K,⟨k⟩⟩ := exists_set κ.ord.ToType
    obtain ⟨B,⟨b⟩⟩ := exists_set δ.ord.ToType
    refine ⟨K,B,(uncountable_iff k).mpr (by simpa using t),(copies k b).mpr (by simpa using m),
      (closed b).mpr (by simpa using hp.isStrongPrelimit),(onSet_iff b k).mpr ?_⟩
    apply supports.mpr
    rw [show #κ.ord.ToType = κ by simp]
    exact h.2.2

end Erdos1167.Certificate.Local

namespace Puente.Bounded
variable {M : Type} [SetModel M] {k b : Ic M}

theorem Bound.least (u : Bound k b) : Bound k k.beth := by
  have v := u.limit.beth (u.uncountable.le.trans u.strict.le) u.strict
  exact ⟨u.uncountable,k.lt_beth,Ic.beth_limit u.uncountable.le,
    fun X t => u.measure X (t.trans v)⟩

theorem least_iff :
    (∃ b : Ic M, Bound k b) ↔ PartialSC k k.beth := by
  constructor
  · rintro ⟨b,u⟩
    refine ⟨u.uncountable,fun A _ _ ha => ?_⟩
    obtain ⟨D,s⟩ := u.least.measure k.beth.set (Ic.card_set _).le
    apply s.supports.mono
    rw [Ic.mk_el,Ic.card_set]
    exact ha
  · intro h
    exact ⟨_,Bound.ofSupport h.1 k.lt_beth (Ic.beth_limit h.1.le) (Ic.card_set _)
      (h.2 _ (by rw [Ic.mk_el,Ic.card_set]))⟩

end Puente.Bounded

