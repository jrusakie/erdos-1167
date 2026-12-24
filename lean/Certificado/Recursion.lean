import Certificado.Ramas

/-! Dependent choices along a coded well-order with a local invariant. -/
namespace Puente
open StdTypes Set
noncomputable section
variable {M A B : Type} [SetModel M] [Founded M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  [LinearOrder A] [IWO M A]

theorem IWO.choices (b : B) {Q : A → B → Prop} {R : A → Fn M A B → B → Prop}
    (dq : Df M (fun z : A × B => Q z.1 z.2))
    (dr : Df M (fun z : A × Fn M A B × B => R z.1 z.2.1 z.2.2))
    (loc : ∀ a (p q : Fn M A B), (∀ x, x < a → p x = q x) → ∀ y, R a p y → R a q y)
    (step : ∀ a (p : Fn M A B), (∀ x, x < a → Q x (p x)) → ∃ y, Q a y ∧ R a p y) :
    ∃ f : Fn M A B, ∀ a, Q a (f a) ∧ R a f (f a) := by
  let good (z : A × Fn M A B) := ∀ x, x < z.1 → Q x (z.2 x)
  have dg : Df M good := by unfold good; fun_prop
  have : Nonempty B := ⟨b⟩
  obtain ⟨F,dF,hF⟩ := choose_part dg (R := fun z y => Q z.1 y ∧ R z.1 z.2 y)
    (by fun_prop) (fun z => step z.1 z.2)
  obtain ⟨f,df,hf⟩ := (IWO.wo (M := M) (α := A)).rec_ex b (H := fun a g => F (a,g)) (by fun_prop)
  refine ⟨⟨f,df⟩,?_⟩
  have : WellFoundedLT A := IWO.wf M
  intro a
  have wf : WellFounded ((· < ·) : A → A → Prop) := wellFounded_lt
  induction a using wf.induction with
  | h a ih =>
    obtain ⟨d,e⟩ := hf a
    let p : Fn M A B := ⟨cut (· < ·) b a f,d⟩
    have eq (x : A) (l : x < a) : p x = f x := by simp [p,cut,l]
    have r := hF (a,p) (by
      intro x l
      change Q x (p x)
      rw [eq x l]
      exact (ih x l).1)
    change Q a (f a) ∧ R a ⟨f,df⟩ (f a)
    rw [e]
    exact ⟨r.1,loc a p _ eq _ r.2⟩

end
end Puente
