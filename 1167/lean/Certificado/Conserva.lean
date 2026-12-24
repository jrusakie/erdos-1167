import Certificado.Diagonal

/-! No collapse to an old smaller size, and a normal fine measure in
the extension on the checked support. New diagonal families are covered. -/
namespace Puente
open Filter OAI.PartitionConsistency.ForcingQuotient
noncomputable section

variable {M A P Z B X : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  [Cod M X] [Small M X] [Cod M Z] [Small M Z]
  {D : Filter A} {k : Ic M} {z : A → Z} {t : Z → X → Prop}

theorem escaping (hi : Ic.omega M ≤ k) (s : k ≤ Ic.mk M X)
    (u : Normal k D (fun a => t (z a))) (dt : Df M (fun x : Z × X => t x.1 x.2)) :
    ∃ f : Z → k.V, Df M f ∧ ∀ b, ∀ᶠ a in D, f (z a) ≠ b := by
  obtain ⟨g,dg,hg⟩ := Ic.mk_le.mp ((Ic.mk_V k).trans_le s)
  have := k.V_pos hi
  have d : Df M (fun a => num M (t a) < k) := (Df.num dt).icLt (Df.const _)
  have r : Df M (fun w : Z × k.V => ¬ t w.1 (g w.2)) :=
    (dt.comp (f := fun w : Z × k.V => (w.1,g w.2)) (by fun_prop)).not
  obtain ⟨f,df,hf⟩ := choose_part d (R := fun a b => ¬t a (g b)) r (by
    intro a ha
    by_contra! h
    have l := num_inj (p := fun _ => True) (by fun_prop) (dt.sec a) dg
      (fun x _ => h x) (fun _ _ _ _ e => hg e)
    rw [num_all,Ic.mk_V] at l
    exact ha.not_ge l)
  refine ⟨f,df,fun b => ?_⟩
  filter_upwards [u.small,u.fine (g b)] with a h e l
  exact hf _ h (l.symm ▸ e)

namespace Action
variable [Countable M] [Cod M P] [Small M P] [Preorder P] [DfOrder M P]
  (a : Action M D z P) (G : GenericFilter P) [hG : Fact (Gen M G)]

include a

theorem no_fold (u : Ultra k D) (dz : Df M z)
    {f : Z → k.V} (df : Df M f) (hf : ∀ b, ∀ᶠ x in D, f (z x) ≠ b)
    (m : Ic.mk M B < k) : Ic.mk (Ext M G) (Ck M G B) < target G k := by
  let := u.ne
  let := a.proper G
  rw [target,Ic.mk_lt]
  rintro ⟨g,dg,inj⟩
  obtain ⟨b,hb⟩ := a.constant G u dz m (dg.comp (Df.lift (G := G) df))
  obtain ⟨x,hx⟩ := hb.exists
  have w := a.old G (V := fun y => ¬ f y = f (dn x))
    (by fun_prop) (hf (f (dn x)))
  obtain ⟨y,hy,l⟩ := (hb.and w).exists
  exact l (congrArg dn (inj (hy.trans hx.symm)))

theorem preserve (hi : Ic.omega M ≤ k) (s : k ≤ Ic.mk M X)
    (u : Normal k D (fun a => t (z a))) (dt : Df M (fun x : Z × X => t x.1 x.2))
    (dz : Df M z) {B : Type} [Cod M B] [Small M B] (m : Ic.mk M B < k) :
    Ic.mk (Ext M G) (Ck M G B) < target G k := by
  obtain ⟨f,df,hf⟩ := escaping hi s u dt
  exact a.no_fold G u.toUltra dz df hf m

theorem normal (hi : Ic.omega M ≤ k) (s : k ≤ Ic.mk M X)
    (u : Normal k D (fun a => t (z a))) (dt : Df M (fun x : Z × X => t x.1 x.2))
    (dz : Df M z) :
    Normal (target G k) (a.derived G) (fun y b => t (dn y) (dn b) : Ck M G Z → Ck M G X → Prop) := by
  refine ⟨a.ultra G u.toUltra dz,Df.rel₂ dt,?_,?_,?_⟩
  · have d : Df M (fun y => num M (t y) < k) := (Df.num dt).icLt (Df.const _)
    refine (a.old G d u.small).mono fun y e => (num_lift G (dt.sec (dn y))).trans_lt ?_
    exact a.preserve G hi s u dt dz ((Ic.mk_el _).trans_lt e)
  · intro b
    exact a.old G (V := fun y => t y (dn b))
      (dt.comp (f := fun y => (y,dn b)) (by fun_prop)) (u.fine (dn b))
  · exact a.diag G u.toUltra dz dt (fun _ d e => u.press d e)

end Action
end
end Puente
