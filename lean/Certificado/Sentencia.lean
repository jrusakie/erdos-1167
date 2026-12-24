import FirstOrder.Reading

/-!
The large-cardinal hypothesis, in precisely the membership calculus of Q.
K is any representative of the cardinal. Its cardinality is uncountable.
All powersets, candidate measures, small subfamilies, and diagonal families
are sets *in the structure*. No forcing or preservation occurs here.
-/
open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage Formula
open Erdos1176.Sent
namespace Erdos1167.Certificate
namespace Measure
variable {n : ℕ}

/-- A proper ultrafilter on P. Directedness is phrased using a lower bound. -/
def ultra (P U : Fin n) : Formula n := rename ![P,U]
  ((Formula.mem 0 1).conj
    ((bAll 1 ((subset 2 0).conj (nonempty 2))).conj
    ((bAll 1 (.all ((subset 2 3).imp ((subset 3 0).imp (.mem 3 1))))).conj
    ((bAll 1 (bAll 1 (bEx 1 ((subset 4 2).conj (subset 4 3))))).conj
     (.all ((subset 2 0).imp ((Formula.mem 2 1).disj
       (bEx 1 (bAll 3 (Formula.mem 4 2).neg)))))))) : Formula 2)

/-- Every subfamily A of U with |A| < |K| has a lower bound in U. -/
def complete (K U : Fin n) : Formula n := rename ![K,U]
  (.all ((subset 2 1).imp ((injects 0 2).neg.imp
    (bEx 1 (bAll 2 (subset 3 4))))) : Formula 2)

/-- Concentration on the subsets of size less than |K|. -/
def small (K U : Fin n) : Formula n := rename ![K,U]
  (bEx 1 (bAll 2 (injects 0 3).neg) : Formula 2)

/-- For each point, measure one many sets contain it. -/
def fine (X U : Fin n) : Formula n := rename ![X,U]
  (bAll 0 (bEx 1 (bAll 3 (.mem 2 4))) : Formula 2)

/-- The diagonal intersection of every internal family of measure one sets
contains a member of U. -/
def normal (X U : Fin n) : Formula n := rename ![X,U]
  (.all ((mapsTo 2 0 1).imp (bEx 1 (bAll 3 (bAll 4
    (.all ((edge 2 5 6).imp (.mem 4 6))))))) : Formula 2)

def onSet (K X P U : Fin n) : Formula n :=
  (ultra P U).conj ((complete K U).conj ((small K U).conj
    ((fine X U).conj (normal X U))))

/-- For every set X, a measure on P(X) concentrated on the small subsets. -/
def global (K : Fin n) : Formula n := rename ![K]
  (.all (.ex ((FO.isPow 2 1).conj (.ex (onSet 0 1 2 3)))) : Formula 1)
end Measure

/-- There is a supercompact cardinal, using sets up to equinumerosity.
The second witness is the least inductive set. -/
def SC : Sentence :=
  .ex (.ex ((isOmega 1).conj ((injects 0 1).neg.conj (Measure.global 0))))

namespace Measure
open ZFUniverse
universe u

/-- The filter conditions on members of ZFSet. -/
def Ultra (P U : ZFSet.{u}) : Prop :=
  P ∈ U ∧
  (∀ Y ∈ U, Y ⊆ P ∧ ∃ x, x ∈ Y) ∧
  (∀ Y ∈ U, ∀ Z, Y ⊆ Z → Z ⊆ P → Z ∈ U) ∧
  (∀ Y ∈ U, ∀ Z ∈ U, ∃ B ∈ U, B ⊆ Y ∧ B ⊆ Z) ∧
  ∀ Y, Y ⊆ P → Y ∈ U ∨ ∃ Z ∈ U, ∀ x ∈ Z, x ∉ Y

def Complete (K U : ZFSet.{u}) : Prop :=
  ∀ D, D ⊆ U → ¬ Nonempty (K ↪ D) → ∃ B ∈ U, ∀ Y ∈ D, B ⊆ Y

def SmallSets (K U : ZFSet.{u}) : Prop :=
  ∃ B ∈ U, ∀ x ∈ B, ¬ Nonempty (K ↪ x)

def Fine (X U : ZFSet.{u}) : Prop :=
  ∀ a ∈ X, ∃ B ∈ U, ∀ x ∈ B, a ∈ x

def Normal (X U : ZFSet.{u}) : Prop :=
  ∀ f, ZFSet.IsFunc X U f → ∃ B ∈ U, ∀ x ∈ B, ∀ a ∈ x,
    ∀ Y, ZFSet.pair a Y ∈ f → x ∈ Y

def OnSet (K X U : ZFSet.{u}) : Prop :=
  Ultra X.powerset U ∧ Complete K U ∧ SmallSets K U ∧ Fine X U ∧ Normal X U

variable {n : ℕ} (v : Fin n → ZFSet.{u})

theorem read_ultra (P U : Fin n) :
    Realize E v (ultra P U) ↔ Ultra (v P) (v U) := by
  simp only [ultra, Ultra, Formula.neg, realize_rename, Realize, realize_bAll, realize_bEx,
    realize_subset, realize_nonempty]
  simp [Fin.snoc, Fin.castPred, Fin.castLT, E]

theorem read_complete (K U : Fin n) :
    Realize E v (complete K U) ↔ Complete (v K) (v U) := by
  simp only [complete, Complete, Formula.neg, realize_rename, Realize, realize_bAll,
    realize_bEx, realize_injects, realize_subset]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]

theorem read_small (K U : Fin n) :
    Realize E v (small K U) ↔ SmallSets (v K) (v U) := by
  simp only [small, SmallSets, Formula.neg, realize_rename, Realize, realize_bAll,
    realize_bEx, realize_injects]
  simp [Fin.snoc, Fin.castLT]

theorem read_fine (X U : Fin n) : Realize E v (fine X U) ↔ Fine (v X) (v U) := by
  simp only [fine, Fine, realize_rename, Realize, realize_bAll, realize_bEx]
  simp [Fin.snoc, Fin.castPred, Fin.castLT, E]

theorem read_normal (X U : Fin n) :
    Realize E v (normal X U) ↔ Normal (v X) (v U) := by
  simp only [normal, Normal, realize_rename, Realize, realize_bAll, realize_bEx,
    realize_mapsTo, realize_edge]
  simp [Fin.snoc, Fin.castPred, Fin.castLT, E]

theorem read_global (K : Fin n) :
    Realize E v (global K) ↔ ∀ X, ∃ U, OnSet (v K) X U := by
  simp only [global, OnSet, onSet, realize_rename, Realize, FO.realize_isPow,
    read_ultra, read_complete, read_small, read_fine, read_normal]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]

theorem read_SC : Realize E.{u} Fin.elim0 SC ↔
    ∃ K : ZFSet.{u}, ¬ Nonempty (K ↪ om.{u}) ∧ ∀ X, ∃ U, OnSet K X U := by
  simp only [SC, Formula.neg, Realize, realize_isOmega, realize_injects, read_global]
  simp [Fin.snoc, Fin.castLT]

end Measure
end Erdos1167.Certificate
