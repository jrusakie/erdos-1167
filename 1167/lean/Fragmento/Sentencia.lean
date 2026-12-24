import Fragmento.Cotas

/-!
One normal fine measure up to a strong limit above k.
All objects below belong to the same membership structure. The
first-order sentence does not name a preparation, a forcing, a
consistency statement, a partition relation or any preservation claim.
-/
open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage Formula
open Erdos1176.Sent
namespace Erdos1167.Certificate.Local
open FO.Controls
variable {n : ℕ}

def limitAt (j : Fin n) : Formula n := rename ![j]
  (.all ((injects 0 1).neg.imp (.ex ((FO.isPow 2 1).conj (injects 0 2).neg))) : Formula 1)

def oneMeasure (k d : Fin n) : Formula n := rename ![k,d]
  (.ex ((FO.isPow 2 1).conj (.ex (Measure.onSet 0 1 2 3))) : Formula 2)

/-- The three variables in order are K, omega, and a strong limit B.
The only large cardinal input is one measure at |B|. -/
def Hyp : Sentence := .ex (.ex (.ex
  ((isOmega 1).conj ((injects 0 1).neg.conj
    ((injects 2 0).neg.conj ((limitAt 2).conj (oneMeasure 0 2)))))))

variable {M : Type*} (e : M → M → Prop)

def Strong (a : M) : Prop :=
  ∀ x, ¬ Le e a x → ∃ p, IsPow e p x ∧ ¬ Le e a p

def Holds : Prop :=
  ∃ K w B, IsOmega e w ∧ ¬ Le e K w ∧ ¬ Le e B K ∧
    Strong e B ∧ ∃ P, IsPow e P B ∧ ∃ U, Internal.NormalFine e K B P U

theorem limit_iff (v : Fin n → M) (i : Fin n) :
    Realize e v (limitAt i) ↔ Strong e (v i) := by
  simp only [limitAt, Strong, Formula.neg, realize_rename, Realize, FO.Controls.realize_injects, realize_isPow]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]

theorem one_iff (v : Fin n → M) (i j : Fin n) :
    Realize e v (oneMeasure i j) ↔
      ∃ P, IsPow e P (v j) ∧ ∃ U, Internal.NormalFine e (v i) (v j) P U := by
  simp only [oneMeasure, realize_rename, Realize, realize_isPow, Internal.measure_iff]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]

theorem read : Realize e Fin.elim0 Hyp ↔ Holds e := by
  simp only [Hyp, Holds, Formula.neg, Realize, FO.Controls.realize_isOmega, FO.Controls.realize_injects,
    limit_iff, one_iff]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]

theorem models :
    Consistent (SetLanguage.ZF ∪ {AC} ∪ {Hyp}) ↔ Internal.World (@Holds) :=
  Internal.world_iff Hyp (@Holds) read

end Erdos1167.Certificate.Local

namespace Puente.Bounded
open Erdos1167.Certificate Erdos1167.Certificate.Local Erdos1167.FO.Controls
noncomputable section
variable {M : Type} [SetModel M] {x y : M}
local notation "E" => (SetModel.E (M := M))

theorem below : (¬ Erdos1167.FO.Controls.Le E x y) ↔ Ic.card y < Ic.card x := by
  rw [← not_le,Ic.card_le,Reading.le]

theorem strong_iff : Strong E x ↔ StrongLimit (Ic.card x) := by
  constructor
  · intro h j hj
    obtain ⟨p,hp,e⟩ := h j.set (below.mpr ((Ic.card_set j).trans_lt hj))
    rw [Reading.pow_iff] at hp
    subst p
    exact below.mp e
  · intro h y hy
    refine ⟨pow y,Reading.pow_iff.mpr rfl,below.mpr ?_⟩
    exact h.pow (below.mp hy)

theorem toBound (h : Holds E) : ∃ k b : Ic M, Bound k b := by
  obtain ⟨K,w,B,hw,hk,hb,sb,P,hp,U,hu⟩ := h
  rw [Reading.omega_iff] at hw
  rw [Reading.pow_iff] at hp
  subst w P
  have g : Ic.omega M < Ic.card K := below.mp hk
  have kb := below.mp hb
  have b := strong_iff.mp sb
  have m : Supports (Ic.card K) (El B) := (Extract.normal hu).supports
  exact ⟨_,_,Bound.ofSupport g kb b rfl m⟩

theorem ofSuper {K : M} (h : Internal.Supercompact E K) : Holds E := by
  have g := internal_super h
  obtain ⟨w,hw,v⟩ := h.1
  let k := Ic.card K
  let b := k.beth
  refine ⟨K,w,b.set,hw,v,below.mpr ?_,strong_iff.mpr ?_,h.2 _⟩
  · rw [Ic.card_set]; exact k.lt_beth
  · rw [Ic.card_set]
    exact Ic.beth_limit g.uncountable.le

end
end Puente.Bounded
