import Fragmento.Grado

/-! Independent spelling of the finite degree in the ambient set
universe, in terms of actual cardinals and ultrafilters on the
subtype of sets of size strictly below κ. -/
open Set Filter Cardinal OAI.PartitionConsistency OAI.PartitionConsistency.Formula
open Erdos1176.Sent
namespace Erdos1167.Certificate.Finite
open FO Erdos1167.Certificate.Measure
universe u

noncomputable def height (κ : Cardinal.{u}) (n : ℕ) :=
  (fun δ : Cardinal.{u} => 2 ^ δ)^[n] κ

theorem ge (κ : Cardinal.{u}) (n : ℕ) : κ ≤ height κ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [height,Function.iterate_succ_apply']
    exact ih.trans (Cardinal.cantor _).le

theorem powers {K : ZFSet.{u}} {L : Type u} (k : L ≃ K) (n : ℕ) :
    ∃ B : Type u, Nonempty (B ≃ ZFSet.powerset^[n] K) ∧ #B = height #L n := by
  induction n with
  | zero => exact ⟨_,⟨k⟩,rfl⟩
  | succ n ih =>
    obtain ⟨A,⟨a⟩,e⟩ := ih
    rw [Function.iterate_succ_apply',height,Function.iterate_succ_apply']
    refine ⟨Set A,⟨powEquiv a⟩,?_⟩
    rw [mk_set,e]; rfl

theorem concreteLayers (n : ℕ) (v : Fin 2 → ZFSet.{u}) :
    Realize ZFUniverse.E v (layers n) ↔
      ∃ U, OnSet (v 0) (ZFSet.powerset^[n] (v 1)) U :=
  layers_iff ZFUniverse.E ZFSet.powerset (fun K B => ∃ U, OnSet K B U)
    (fun w => FO.realize_isPow w 2 1) (fun w => Local.read_measure w 0 1) n v

theorem faithful (n : ℕ) :
    Realize ZFUniverse.E.{u} Fin.elim0 (Degree n) ↔
      ∃ κ : Cardinal.{u}, ℵ₀ < κ ∧ Cardinal.IsLambdaSupercompact κ (height κ n) := by
  have eq : Realize ZFUniverse.E.{u} Fin.elim0 (Degree n) ↔
      ∃ K : ZFSet.{u}, ¬ Nonempty (K ↪ om.{u}) ∧ ∃ U, OnSet K (ZFSet.powerset^[n] K) U := by
    simp only [Degree, Formula.neg, Realize, realize_isOmega, realize_injects,
      realize_rename, concreteLayers]
    simp [Fin.snoc,Fin.castLT]
  rw [eq]
  constructor
  · rintro ⟨K,hK,h⟩
    obtain ⟨L,⟨k⟩⟩ := exists_type K
    obtain ⟨B,⟨b⟩,e⟩ := powers k n
    have t := (uncountable_iff k).mp hK
    exact ⟨_,t,(local_iff t (ge _ _)).mp (Textbook.supercompactUpTo_of_one
      e.ge ((onSet_iff b k).mp h))⟩
  · rintro ⟨κ,t,h⟩
    obtain ⟨K,⟨k⟩⟩ := exists_set κ.ord.ToType
    obtain ⟨B,⟨b⟩,e⟩ := powers k n
    have m : ℵ₀ < #κ.ord.ToType := by simpa using t
    refine ⟨K,(uncountable_iff k).mpr m,(onSet_iff b k).mpr ?_⟩
    exact (local_iff m (ge _ n)).mpr (by simpa using h) _ e.le

end Erdos1167.Certificate.Finite

