import Certificado.Kappa

/-! Recover intersections from the regressive-selector property.
This also works for an empty family or an empty indexing type. -/
namespace Puente
open Filter OAI.PartitionConsistency.ForcingQuotient
noncomputable section

variable {M A P Z B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {D : Filter A} {k : Ic M}

theorem diagonal [D.NeBot] (split : ∀ p : A → Prop, Df M p →
    (∀ᶠ x in D, p x) ∨ ∀ᶠ x in D, ¬p x)
    {s : A → B → Prop} (d : Df M (fun x : A × B => s x.1 x.2))
    (press : ∀ f : A → B, Df M f → (∀ᶠ x in D, s x (f x)) → ∃ b, ∀ᶠ x in D, f x = b)
    (p : B → A → Prop) (dp : Df M (fun x : B × A => p x.1 x.2))
    (h : ∀ b, ∀ᶠ x in D, p b x) : ∀ᶠ x in D, ∀ b, s x b → p b x := by
  have e : Df M (fun a => ∀ b, s a b → p b a) :=
    Df.all (d.imp (dp.comp (f := fun z : A × B => (z.2,z.1)) (by fun_prop)))
  refine (split _ e).resolve_right fun n => ?_
  have step (a) (g : ¬∀ b, s a b → p b a) : ∃ b, s a b ∧ ¬ p b a := by
    by_contra ng
    exact g fun b u => by_contra fun m => ng ⟨b,u,m⟩
  obtain ⟨a,ha⟩ := n.exists
  have : Nonempty B := ⟨(step _ ha).choose⟩
  obtain ⟨f,df,hf⟩ := choose_part e.not (R := fun a b => s a b ∧ ¬p b a)
    (d.and (dp.comp (f := fun z : A × B => (z.2,z.1)) (by fun_prop)).not) step
  obtain ⟨b,v⟩ := press f df (n.mono fun a g => (hf a g).1)
  obtain ⟨x,nx,g,k⟩ := (n.and (v.and (h b))).exists
  exact (hf _ nx).2 (g.symm ▸ k)

namespace Action
variable [Countable M] [Cod M P] [Small M P] [Preorder P] [DfOrder M P]
  [Cod M Z] [Small M Z] {z : A → Z} (a : Action M D z P)
  (G : GenericFilter P) [hG : Fact (Gen M G)]

theorem ultra (u : Ultra k D) (dz : Df M z) : Ultra (target G k) (a.derived G) := by
  let := u.ne
  let := a.proper G
  refine ⟨a.proper G,a.definable G u dz,a.split G u dz,?_⟩
  intro I _ _ l p d g
  have e (f : Ck M G Z → I) (df : Df (Ext M G) f) : ∃ i, ∀ᶠ x in a.derived G, f x = i := by
    obtain ⟨y,_⟩ := Gm.ne G
    have ne := (a.proper G).nonempty
    have : Nonempty I := ⟨f ne.some⟩
    obtain ⟨b,m,dm,inj⟩ := target_covers G l
    have small : Ic.mk M {x : k.V // x < b} < k := by
      have g' := Ic.V_lt b
      rwa [num_sub] at g'
    obtain ⟨v,hv⟩ := a.constant G u dz small (dm.comp df)
    obtain ⟨x,hx⟩ := hv.exists
    exact ⟨f x,hv.mono fun _ eq => inj (eq.trans hx.symm)⟩
  exact (diagonal (a.split G u dz) (s := fun _ _ => True) (by fun_prop)
    (fun f df _ => e f df) p d g).mono fun _ m b => m b trivial

theorem diag (u : Ultra k D) (dz : Df M z)
    {r : Z → B → Prop} (d : Df M (fun x : Z × B => r x.1 x.2))
    (l : Presses M D (fun s => r (z s)))
    (p : Ck M G B → Ck M G Z → Prop)
    (dp : Df (Ext M G) (fun x : Ck M G B × Ck M G Z => p x.1 x.2))
    (h : ∀ b, ∀ᶠ y in a.derived G, p b y) :
    ∀ᶠ y in a.derived G, ∀ b, r (dn y) (dn b) → p b y := by
  let := u.ne
  let := a.proper G
  exact diagonal (a.split G u dz) (s := fun y b => r (dn y) (dn b))
    (Df.rel₂ d) (fun _ df => a.press G u dz d l df) p dp h

end Action
end
end Puente
