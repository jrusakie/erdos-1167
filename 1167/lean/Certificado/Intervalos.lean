import Certificado.Cofinterna

/-! Solovay's cover by short sets, for the internal regular cardinal l.
The sequence of disjoint intervals is selected inside the model. -/
namespace Puente.Solovay
open Filter
noncomputable section
variable {M A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {k l : Ic M}

abbrev Parts (l : Ic M) := Fn M l.V Prop
abbrev Measure (k l : Ic M) (D : Filter (Parts l)) := Normal k D (fun a x => a x)

theorem code (reg : l.Regular) (hi : Ic.omega M < k) (le : k ≤ l) :
    ∃ (s : Fn M (Parts l) l.V) (f : Fn M l.V (Parts l)),
      (∀ b, num M (f b) < k) ∧ ∀ x : Parts l, num M x < k →
        ∀ e, x e → ∃ a, f (s x) a ∧ e ≤ a ∧ ∃ b, x b ∧ a ≤ b := by
  have := l.V_pos reg.inf
  let R (x : Parts l) (y : l.V) :=
    (∀ a, x a → a < y) ∧ ∀ z, z < y → ∃ a, x a ∧ z ≤ a
  obtain ⟨s,ds,h⟩ := choose_part (M := M) (p := fun x : Parts l => num M x < k)
    (R := R) (by fun_prop) (by unfold R; fun_prop) fun x hx => by
      obtain ⟨y,h1,h2⟩ := IWO.min (M := M) (p := fun y => ∀ a, x a → a < y)
        (by fun_prop) (reg.bdd x.df (hx.trans_le le))
      exact ⟨y,h1,fun z e => by_contra fun n => e.not_ge
        (h2 z fun a ha => lt_of_not_ge fun g => n ⟨a,ha,g⟩)⟩
  let S (b : l.V) (x : Parts l) := num M x < k ∧ s x = b
  obtain ⟨f,df,u⟩ := choice (M := M) (R := fun (b : l.V) (x : Parts l) =>
    num M x < k ∧ ((∃ t, S b t) → s x = b)) (by unfold S; fun_prop) fun b => by
      by_cases e : ∃ t, S b t
      · obtain ⟨a,h1,h2⟩ := e
        exact ⟨a,h1,fun _ => h2⟩
      · exact ⟨⟨fun _ => False,by fun_prop⟩,(num_empty (fun _ => id) _).trans_lt hi,
          fun n => (e n).elim⟩
  refine ⟨⟨s,ds⟩,⟨f,df⟩,fun b => (u b).1,fun x hx e he => ?_⟩
  have a := h (f (s x)) (u _).1
  unfold R at a
  rw [(u (s x)).2 ⟨x,hx,rfl⟩] at a
  obtain ⟨v,hv,w⟩ := a.2 _ ((h x hx).1 _ he)
  exact ⟨v,hv,w,(h x hx).2 v (a.1 _ hv)⟩

theorem intervals {D : Filter (Parts l)} (u : Measure k l D) (reg : l.Regular)
    (hi : Ic.omega M < k) (le : k ≤ l) :
    ∃ (s : Fn M (Parts l) l.V) (f : Fn M l.V (Parts l)) (g : Fn M l.V l.V),
      (∀ b, num M (f b) < k) ∧ ∀ e, ∀ᶠ x in D, ∃ a, f (s x) a ∧ e ≤ a ∧ a ≤ g e := by
  obtain ⟨s,f,v,h⟩ := code reg hi le
  let R (e b : l.V) (x : Parts l) := ∃ a, f (s x) a ∧ e ≤ a ∧ a ≤ b
  have d : Df M (fun z : (l.V × l.V) × Parts l => R z.1.1 z.1.2 z.2) := by
    unfold R; fun_prop
  obtain ⟨g,dg,w⟩ := choice (M := M) (R := fun e b => ∀ᶠ x in D, R e b x)
    (u.eventually (p := fun (z : l.V × l.V) x => R z.1 z.2 x) d) fun e =>
      u.press (p := R e) (by unfold R; fun_prop) (by
        filter_upwards [u.small,u.fine e] with x hx he
        obtain ⟨a,ha,z,b,hb,j⟩ := h x hx e he
        exact ⟨b,hb,a,ha,z,j⟩)
  exact ⟨s,f,⟨g,dg⟩,v,w⟩

end
end Puente.Solovay
