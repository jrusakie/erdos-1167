import Certificado.Mezcla

/-! Dependent choices with a condition on the complete previous
history. The induction, like the recursion, is internal. -/
namespace Puente
noncomputable section
variable {M A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {lt : A → A → Prop}

theorem WO.history (w : WO M lt) (b : B) {R : A → Fn M A B → B → Prop}
    (d : Df M (fun z : A × Fn M A B × B => R z.1 z.2.1 z.2.2))
    (loc : ∀ a (p q : Fn M A B), (∀ x, lt x a → p x = q x) → ∀ y, R a p y → R a q y)
    (step : ∀ a (p : Fn M A B), (∀ x, lt x a → R x p (p x)) → ∃ y, R a p y) :
    ∃ f : Fn M A B, ∀ a, R a f (f a) := by
  let good (z : A × Fn M A B) := ∀ x, lt x z.1 → R x z.2 (z.2 x)
  have dg : Df M good :=
    Df.all ((w.df' (by fun_prop) (by fun_prop)).imp
      (d.comp (f := fun z : (A × Fn M A B) × A => (z.2,z.1.2,z.1.2 z.2)) (by fun_prop)))
  have : Nonempty B := ⟨b⟩
  have dt : Df M (fun z : (A × Fn M A B) × B => R z.1.1 z.1.2 z.2) :=
    d.comp (f := fun z : (A × Fn M A B) × B => (z.1.1,z.1.2,z.2)) (by fun_prop)
  obtain ⟨F,dF,hF⟩ := choose_part dg (R := fun z y => R z.1 z.2 y) dt (fun z => step z.1 z.2)
  obtain ⟨f,df,hf⟩ := w.rec_ex b (H := fun a g => F (a,g)) (by fun_prop)
  let q : Fn M A B := ⟨f,df⟩
  refine ⟨q,w.ind (p := fun a => R a q (q a)) (d.comp (f := fun a => (a,q,q a)) (by fun_prop)) ?_⟩
  intro a ih
  obtain ⟨dt',e⟩ := hf a
  let p : Fn M A B := ⟨cut lt b a f,dt'⟩
  have eq (x : A) (l : lt x a) : p x = q x := by simp [p,q,cut,l]
  have ok : good (a,p) := by
    intro x l
    change R x p (p x)
    rw [eq x l]
    exact loc x q p (fun y hy => (eq y (w.trans hy l)).symm) _ (ih _ l)
  have l := loc a p q eq _ (hF (a,p) ok)
  change R a q (f a)
  rw [e]
  exact l

theorem WO.chain (w : WO M lt) (b : B) {Q : A → B → Prop} {r : B → B → Prop}
    (d : Df M (fun z : A × B => Q z.1 z.2)) (dr : Df M (fun z : B × B => r z.1 z.2))
    (step : ∀ a (p : Fn M A B), (∀ x, lt x a → Q x (p x)) →
      (∀ x, lt x a → ∀ y, lt y x → r (p y) (p x)) →
      ∃ y, Q a y ∧ ∀ x, lt x a → r (p x) y) :
    ∃ f : Fn M A B, (∀ a, Q a (f a)) ∧ ∀ a x, lt x a → r (f x) (f a) := by
  have dl := w.df
  obtain ⟨f,h⟩ := w.history b
    (R := fun a p y => Q a y ∧ ∀ x, lt x a → r (p x) y)
    (by fun_prop) (fun a p q e y g => ⟨g.1,fun x l => by rw [← e x l]; exact g.2 x l⟩)
    (fun a p e => step a p (fun x l => (e x l).1) (fun x l => (e x l).2))
  exact ⟨f,fun a => (h a).1,fun a => (h a).2⟩

end
end Puente
