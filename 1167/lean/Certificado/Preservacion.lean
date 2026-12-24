import Certificado.Parcial

/-!
Local preparation theorem. In the actual generic extension the same
checked critical cardinal is inaccessible and carries normal fine
measures on *every* new type up to any specified finite beth bound.
The ground hypotheses concern only the sentence SC and coded sets.
-/
namespace Puente
open Filter OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M P : Type} [SetModel M] [Cod M P] [Small M P] [Preorder P] [DfOrder M P]
def NoFold (G : GenericFilter P) [Fact (Gen M G)] (k : Ic M) :=
  ∀ B : Type, ∀ [Cod M B] [Small M B], Ic.mk M B < k → Ic.mk (Ext M G) (Ck M G B) < target G k

end
end Puente
namespace Puente.Prepare.Schedule
open Filter OAI.PartitionConsistency.ForcingQuotient
noncomputable section

variable {M X : Type} [SetModel M] [Countable M] {c : Schedule M}
  [Cod M X] [Small M X] (G : GenericFilter c.Cond) [hG : Fact (Gen M G)]

theorem full_control (U : GenericFilter c.Cond) [Fact (Gen M U)]
    (h : Super c.k) (s : c.k ≤ Ic.mk M X)
    {n : ℕ} (size : Ic.mk M X ≤ c.k.beth.tower n) :
    NoFold U c.k ∧ ∃ D : Filter (Ck M U (Fn M X Prop)),
      Normal (target U c.k) D (fun y b => dn y (dn b) :
        Ck M U (Fn M X Prop) → Ck M U X → Prop) := by
  have l : Ic.mk M (Fn M X Prop) ≤ c.k.beth.tower (n+1) := by
    rw [← Ic.exp_mk,Ic.tower_succ]
    exact Ic.exp_mono size
  obtain ⟨t,_,e,v⟩ := action_over c h _ l (all M X)
  let r (a : t.S) (x : X) := (cd x : M) ε a.val
  have d : Df M (fun z : t.S × X => r z.1 z.2) := by unfold r; fun_prop
  let z : t.S → Fn M X Prop := fun a => ⟨r a,d.sec a⟩
  have dz : Df M z := Df.lam d _
  have g : Normal c.k t.D (fun a x => z a x) :=
    t.u.restrict (f := fun x : X => (⟨cd x,t.trans e (mem_all x)⟩ : El t.Y))
      (by fun_prop) fun _ _ he => cd_inj.mp (congrArg (fun x : El t.Y => x.val) he)
  obtain ⟨a⟩ := v z dz
  have dt : Df M (fun w : Fn M X Prop × X => w.1 w.2) := by fun_prop
  exact ⟨fun _ _ _ l => a.preserve U c.high.inf s g (t := fun w x => w x) dt dz l,
    _,a.normal U c.high.inf s g (t := fun w x => w x) dt dz⟩

theorem protected_full (U : GenericFilter c.Cond) [Fact (Gen M U)] (h : Super c.k) :
    NoFold U c.k :=
  (full_control U h (Ic.mk_V _).symm.le ((Ic.mk_V c.k).trans_le (c.k.lt_beth.le.trans (c.k.beth.tower_ge 0)))).1

theorem supported (h : Super c.k) (s : c.k ≤ Ic.mk M X)
    {n : ℕ} (size : Ic.mk M X ≤ c.k.tower n) :
    Ic.omega (Ext M G) < target G c.k ∧ Supports (target G c.k) (Ck M G X) := by
  have m := (c.k.tower_lt n).le.trans (c.k.beth.tower_ge 0)
  obtain ⟨e,_,v⟩ := full_control G h s (size.trans m)
  refine ⟨?_,v.supports⟩
  rw [← om_eq G]
  exact e (Om M) ((Ic.mk_el _).trans_lt c.high.uncountable)

theorem local_sc (h : Super c.k) (j : ℕ) :
    PartialSC (target G c.k) ((target G c.k).tower j) := by
  let m := c.depth+6+j
  obtain ⟨g,u⟩ := supported G h ((c.k.tower_ge m).trans_eq (Ic.mk_V _).symm)
    (Ic.mk_V (c.k.tower m)).le
  refine ⟨g,fun _ _ _ l => u.mono (l.trans ?_)⟩
  exact tower_up G _ c.high.inf c.cond_size j

theorem critical (h : Super c.k) : (target G c.k).Inacc :=
  (local_sc G h 0).inacc (Ic.tower_ge _ _)

theorem two_powers (h : Super c.k) :
    PartialSC (target G c.k) (target G c.k).exp.exp := by
  simpa only [show 2 = Nat.succ (Nat.succ 0) from rfl,Ic.tower_succ,Ic.tower_zero] using local_sc G h 2

end
end Puente.Prepare.Schedule
