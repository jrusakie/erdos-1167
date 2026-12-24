import Certificado.Respuesta

/-!
Pressing down for selectors chosen in the extension. A selector may be
regressive only on a set accepted by the derived filter. Its name is not
postulated to be a function from the ground model.
-/
namespace Puente.Action
open Filter OAI.PartitionConsistency.ForcingQuotient Tables
noncomputable section

variable {M A P Z B : Type} [SetModel M] [Countable M]
  [Cod M A] [Small M A] [Cod M P] [Small M P] [Preorder P] [DfOrder M P]
  [Cod M Z] [Small M Z] [Cod M B] [Small M B]
  {D : Filter A} {z : A → Z} {k : Ic M} (a : Action M D z P)
  (G : GenericFilter P) [hG : Fact (Gen M G)]

def Presses (M : Type) [SetModel M] {A B : Type} [Cod M A] [Cod M B]
    (D : Filter A) (s : A → B → Prop) : Prop :=
  ∀ R : B → A → Prop, Df M (fun x : B × A => R x.1 x.2) →
    (∀ᶠ x in D, ∃ b, s x b ∧ R b x) → ∃ b, ∀ᶠ x in D, R b x

theorem press (u : Ultra k D) (dz : Df M z)
    {t : Z → B → Prop} (d : Df M (fun x : Z × B => t x.1 x.2))
    (l : Presses M D (fun s => t (z s)))
    {f : Ck M G Z → Ck M G B} (df : Df (Ext M G) f)
    (reg : ∀ᶠ y in a.derived G, t (dn y) (dn (f y))) :
    ∃ b, ∀ᶠ y in a.derived G, f y = b := by
  let := u.ne
  let := a.proper G
  obtain ⟨_,_,C,_,_,_,e⟩ := onto (G := G) (⟨f,df⟩ : New M G Z B)
  obtain ⟨p,hp,r⟩ := a.table G u dz C
  let R (b : B) (s : A) := ∃ q, (C.row (z s)).forces q b ∧ Sim (a.go s p) q
  have dr : Df M (fun x : B × A => R x.1 x.2) :=
    Df.ex (Df.and (C.df.comp (f := fun x : (B × A) × P => (z x.1.2,x.1.1,x.2)) (by fun_prop))
      (by fun_prop))
  have ok : ∀ᶠ s in D, ∃ b, t (z s) b ∧ R b s := by
    have d' : Df M (fun s => ∃ b, t (z s) b ∧ R b s) :=
      Df.ex (Df.and (d.comp (f := fun x : A × B => (z x.1,x.2)) (by fun_prop))
        (dr.comp (f := fun x : A × B => (x.2,x.1)) (by fun_prop)))
    refine (u.split _ d').resolve_right fun n => ?_
    have g := a.decides G C hp (Q := fun y b => ¬t y b) d.not (by
      filter_upwards [r,n] with s h m
      obtain ⟨b,hb⟩ := h
      exact ⟨b,fun ht => m ⟨b,ht,hb⟩,hb⟩)
    obtain ⟨y,hy,b,hb,j⟩ := (reg.and g).exists
    exact hb (by rw [(e _ _).mp j]; exact hy)
  obtain ⟨b,m⟩ := l R dr ok
  have v := a.decides G C hp (Q := fun _ y => y = b) (by fun_prop)
    (m.mono fun _ hb => ⟨b,rfl,hb⟩)
  refine ⟨up b,v.mono ?_⟩
  rintro y ⟨w,rfl,h⟩
  exact Ck.ext ((e _ _).mp h).symm

theorem constant (u : Ultra k D) (dz : Df M z) (m : Ic.mk M B < k)
    {f : Ck M G Z → Ck M G B} (df : Df (Ext M G) f) :
    ∃ b, ∀ᶠ y in a.derived G, f y = b := by
  refine a.press G u dz (t := fun _ _ => True) (by fun_prop) ?_ df (Eventually.of_forall fun _ => trivial)
  intro R d h
  obtain ⟨b,_,g⟩ := u.some (q := fun _ : B => True) (by fun_prop) (num_all.trans_lt m) d h
  exact ⟨b,g⟩

end
end Puente.Action
