import Certificado.Normalidad

/-!
Comparison in both directions for every finite beth iterate. The
reverse inequality uses the actual size of the lower order.
-/
namespace Puente
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M A P : Type} [SetModel M] [Cod M A] [Small M A] [Cod M P] [Small M P]
  [Preorder P] [DfOrder M P] (G : GenericFilter P) [Fact (Gen M G)] {k : Ic M}

theorem lift_exp (A : Type) [Cod M A] [Small M A] :
    Ic.mk (Ext M G) (Ck M G (Fn M A Prop)) ≤ (Ic.mk (Ext M G) (Ck M G A)).exp := by
  let R (t : Ck M G (Fn M A Prop)) (x : Ck M G A) := dn t (dn x)
  have f : Df (Ext M G) (fun z : Ck M G (Fn M A Prop) × Ck M G A => R z.1 z.2) :=
    Df.rel₂ (S := fun (t : Fn M A Prop) (x : A) => t x) (by fun_prop)
  rw [Ic.exp_mk,Ic.mk_le]
  exact ⟨fun t => ⟨R t,f.sec t⟩,Df.lam f _,fun x y e => Ck.ext (Fn.ext' fun a =>
    congrArg (fun z : Fn (Ext M G) (Ck M G A) Prop => z (up a)) e)⟩

theorem tower_down (k : Ic M) (j : ℕ) :
    Ic.mk (Ext M G) (Ck M G (k.tower j).V) ≤ (target G k).tower j := by
  induction j with
  | zero => rw [Ic.tower_zero,Ic.tower_zero,target]
  | succ j ih =>
    rw [Ic.tower_succ]
    refine le_trans (b := Ic.mk (Ext M G) (Ck M G (Fn M (k.tower j).V Prop)))
      (lift_le G ?_) ((lift_exp G _).trans ?_)
    · rw [Ic.mk_V,← Ic.exp_mk,Ic.mk_V]
    · rw [Ic.tower_succ]
      exact Ic.exp_mono ih

theorem tower_exact (hi : Ic.omega M ≤ k) (s : Ic.mk M P ≤ k) (j : ℕ) :
    Ic.mk (Ext M G) (Ck M G (k.tower j).V) = (target G k).tower j := by
  refine le_antisymm (tower_down G _ _) ?_
  have a := tower_up G k hi (n := 0) (by rw [Ic.tower_zero]; exact s) j
  rw [Nat.zero_add] at a
  exact a

namespace Prepare.Schedule
variable {c : Schedule M} {F : GenericFilter c.Low} [hF : Fact (Gen M F)]

theorem low_size (c : Schedule M) : Ic.mk M c.Low ≤ c.k := by
  refine le_trans (b := Ic.mk M (El (c.L c.last))) (Ic.mk_le.mpr ?_)
    ((Ic.mk_el _).trans_le (c.lower_size c.last))
  exact ⟨fun p => ⟨p.val,p.property⟩,by fun_prop,fun _ _ h => Low.ext
    (congrArg (fun a : El (c.L c.last) => a.val) h)⟩

theorem site_size (F : GenericFilter c.Low) [Fact (Gen M F)] :
    Ic.mk (Ext M F) (Site F) = (target F c.k).tower c.depth := by
  rw [← tower_exact F c.high.inf c.low_size]
  have e : Ic.mk M c.Points = Ic.mk M (c.k.tower c.depth).V := by
    rw [Ic.mk_V]
    exact Ic.mk_el _
  exact le_antisymm (lift_le F e.le) (lift_le F e.symm.le)

theorem upper_size (w : Ic.omega (Ext M F) ≤ target F c.k) :
    Ic.mk (Ext M F) (Upper F) ≤ (target F c.k).tower (c.depth+1) := by
  rw [Ic.tower_succ]
  exact Cohen.bound (Ic.tower_hi w _) (site_size F).le

end Prepare.Schedule
end
end Puente
