import Fragmento.Elevada
import Fragmento.Intervalo

/-! First the small collapse, then the lower preparation and Cohen.
The optional larger cardinal is transported with its witness. -/
namespace Puente.Bounded.Finite
open Prepare Prepare.Schedule Checked OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M : Type} [SetModel M] {k : Ic M} {b : Prop}

def Stock (b : Prop) (d : ℕ) (M : Type) [SetModel M] : Prop :=
  ∃ k μ : Ic M, PartialSC k (k.tower (d+1)) ∧ Witness k μ ∧ Above b k

open Collapse in
theorem prepare [Countable M] {d : ℕ} (u : PartialSC k (k.tower (d+1))) (e : Above b k) :
    ∃ (N : Type) (_ : SetModel N) (_ : Countable N), Stock b d N := by
  have a := u.inacc (k.tower_ge _)
  obtain ⟨μ,l,m,cf,lim⟩ := Collapse.singular a
  have i := (Ic.lt_exp _).trans m
  obtain ⟨G,_,g⟩ := exists_gen M (Cohen.empty (X := μ.succ.V × μ.V) (i.trans μ.lt_succ))
  have z : Fact (Gen M G) := ⟨g⟩
  obtain ⟨f,v⟩ := small_preserves u (Collapse.small a i.le l) G
  have count : Countable (Ext M G) :=
    Function.Surjective.countable (f := vl G) (fun x => (vl_surj x).imp fun _ h => h.symm)
  exact ⟨_,inferInstance,count,_,_,v,Collapse.witness l m cf lim G f,
    e.lift G (n := 0) (by rw [Ic.tower_zero]; exact (Collapse.small a i.le l).le)⟩

theorem cohen [Countable M] {μ : Ic M} (n : ℕ) (i : 1 ≤ n)
    (u : PartialSC k (k.tower (n+1))) (w : Witness k μ) (e : Above b k) :
    ∃ (N : Type) (_ : SetModel N) (_ : Countable N) (j : Ic N), j.Inacc ∧ Above b j ∧
    ∃ (X : Type) (_ : Cod N X) (_ : Small N X), Ic.mk N X = j.tower n ∧
    ∃ (H : GenericFilter (Cohen j X)) (_ : Fact (Gen N H)),
    NoFold H j ∧ (target H j).Inacc ∧
    PartialSC (target H j) (target H j).exp ∧
    ∃ μ : Ic (Ext N H), Witness (target H j) μ := by
  let c : Schedule M := ⟨k,u.inacc (k.tower_ge _),μ,w.lt,n⟩
  obtain ⟨G,g,f,a,J,z,r,d,v⟩ := Finite.prepared c i u
  have count : Countable (Ext M G) :=
    Function.Surjective.countable (f := vl G) (fun x => (vl_surj x).imp fun _ h => h.symm)
  have w' := (lowOld G).retains.witness f w
  have w'' := (cohenOld J a w'.lt).retains.witness r w'
  exact ⟨_,inferInstance,count,_,a,e.lift G (n := 0)
    (by rw [Ic.tower_zero]; exact c.low_size),_,inferInstance,inferInstance,site_size G,J,z,r,d,v,_,w''⟩

theorem keep [Countable M] {X : Type} [Cod M X] [Small M X] (H : GenericFilter (Cohen k X)) [Fact (Gen M H)]
    (a : k.Inacc) {d : ℕ} (u : 1 ≤ d) (s : Ic.mk M X = k.tower d) (e : Above b k) :
    Above b (target H k) := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n+1 := ⟨d-1,by omega⟩
  have i := a.inf.trans (k.tower_ge n)
  rw [Ic.tower_succ] at s
  have : Nonempty X := ⟨(Ic.infinite.mp ((i.trans (Ic.lt_exp _).le).trans_eq s.symm)).choose Om.zero⟩
  apply e.lift H (n := n+1)
  rw [Ic.tower_succ]
  exact cohen_size i (k.tower_ge _) s.le

theorem finish [Countable M] {μ : Ic M} {c : Mag.Sequence k μ.succ}
    (G : GenericFilter c.Forcing) [Fact (Gen M G)] (w : Witness k μ) :
    Witness (target G k) (target G μ) ∧ (target G k).cf = (target G μ).succ := by
  have l := μ.lt_succ.trans (Ic.lt_exp _)
  have f : Retains G μ := by
    refine ⟨fun B _ _ s => Mag.Sequence.no_fold_small G
      ((Ic.mk_V _).trans_le l.le) (s.trans_eq (Ic.mk_V _).symm),?_⟩
    exact fun e => Mag.Sequence.old_pred G (e.trans l.le)
  exact ⟨f.witness (Mag.Sequence.no_fold G) w,(Mag.Sequence.cof G w.regular).trans
    (le_antisymm (succUp G w.uncountable.le)
      (Ic.succ_le.mpr (Mag.Sequence.no_fold_chi G _ ((Ic.mk_V _).trans_lt μ.lt_succ))))⟩

end
end Puente.Bounded.Finite
