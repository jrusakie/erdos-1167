import Certificado.Soportes

/-! The projected measure restricts to typical initial segments.
The order of the two limits is important and is kept explicit. -/
namespace Puente.Mag.Space
open Filter
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k χ : Ic M} (t : Space k)

def trace (s : Places k) : Weight k :=
  ⟨fun X => ∃ Y : Sub k, s Y ∧ (∀ᶠ u in t.D, Y (t.z u)) ∧ ∀ x, x < t.z s → (X x ↔ Y x),
    by fun_prop⟩

@[fun_prop] theorem df_trace {f : A → Places k} (d : Df M f) :
    Df M (fun a => t.trace (f a)) := by unfold trace; apply Df.lam; fun_prop

theorem limit_agree {p : Places k → Point k → Prop}
    (d : Df M (fun z : Places k × Point k => p z.1 z.2)) :
    ∀ᶠ s in t.D, ∀ x, x < t.z s → (p s x ↔ ∀ᶠ r in t.D, p r x) :=
  t.diag (fun x s => p s x ↔ ∀ᶠ r in t.D, p r x) (by fun_prop)
    (fun x _ => t.agrees (by fun_prop))

theorem transfer {p : Places k → Point k → Prop}
    (d : Df M (fun z : Places k × Point k => p z.1 z.2)) :
    ∀ᶠ s in t.D, Likes (t.trace s) (p s) ↔ ∀ᶠ u in t.D, ∀ᶠ r in t.D, p r (t.z u) := by
  let L : Sub k := ⟨fun x => ∀ᶠ r in t.D, p r x,by fun_prop⟩
  have a : ∀ᶠ s in t.D, ∀ Y : Sub k, s Y →
      ((∀ x, x < t.z s → (L x ↔ Y x)) → ∀ x, x < cap k → (L x ↔ Y x)) := by
    refine t.u.diag (fun Y s =>
      (∀ x, x < t.z s → (L x ↔ Y x)) → ∀ x, x < cap k → (L x ↔ Y x)) (by fun_prop) fun Y => ?_
    by_cases h : ∀ x, x < cap k → (L x ↔ Y x)
    · exact Eventually.of_forall fun _ _ => h
    obtain ⟨x,g⟩ := not_forall.mp h
    obtain ⟨l,e⟩ := not_imp.mp g
    exact (t.tail _ l).mono fun _ m g => (e (g _ m)).elim
  filter_upwards [t.limit_agree d,t.u.fine L,a] with s l f g
  rw [show Likes (t.trace s) (p s) ↔ t.trace s ⟨p s,d.sec s⟩ from likes_iff (t.trace s) ⟨p s,d.sec s⟩]
  constructor
  · rintro ⟨Y,hY,m,e⟩
    exact m.mono fun u h => (g Y hY (fun x hx => (l x hx).symm.trans (e x hx)) _ (t.lt u)).mpr h
  · exact fun h => ⟨L,f,h,l⟩

theorem transfer_fn {F : Places k → Sub k} (d : Df M F) :
    ∀ᶠ s in t.D, t.trace s (F s) ↔ ∀ᶠ u in t.D, ∀ᶠ r in t.D, F r (t.z u) := by
  filter_upwards [t.transfer (p := fun s x => F s x) (by fun_prop)] with s h
  exact (likes_iff _ _).symm.trans h

theorem transfer_const {p : Point k → Prop} (d : Df M p) :
    ∀ᶠ s in t.D, Likes (t.trace s) p ↔ ∀ᶠ u in t.D, p (t.z u) := by
  filter_upwards [t.transfer (p := fun _ => p) (by fun_prop)] with s h
  exact h.trans (eventually_congr (Eventually.of_forall fun _ => eventually_const))

theorem valid : ∀ᶠ s in t.D, Valid (t.trace s) := by
  have : Nonempty (Sub k) := ⟨⟨fun _ => False,by fun_prop⟩⟩
  have n : ∀ᶠ s in t.D, ∀ X : Sub k, Likes (t.trace s) (fun x => ¬ X x) ↔ ¬t.trace s X := by
    refine t.each (by fun_prop) fun X d => ?_
    filter_upwards [t.transfer (p := fun s x => ¬X s x) (by fun_prop),t.transfer_fn d] with s h q
    refine h.trans ((eventually_congr (Eventually.of_forall fun u => t.u.neg
      (p := fun r => X r (t.z u)) (by fun_prop))).trans ?_)
    exact (t.u.neg (by fun_prop)).trans (not_congr q.symm)
  have a : ∀ᶠ s in t.D, ∀ z : Sub k × Sub k, t.trace s z.1 → t.trace s z.2 →
      Likes (t.trace s) (fun x => z.1 x ∧ z.2 x) := by
    refine t.each (by fun_prop) fun F d => ?_
    filter_upwards [t.transfer (p := fun s x => (F s).1 x ∧ (F s).2 x) (by fun_prop),
      t.transfer_fn d.fst,t.transfer_fn d.snd] with s h e f l r
    exact h.mpr (((e.mp l).and (f.mp r)).mono fun _ hr => hr.1.and hr.2)
  filter_upwards [t.transfer_const (p := fun _ => True) (by fun_prop),n,a] with s e h g
  exact ⟨e.mpr (Eventually.of_forall fun _ => trivial),h,fun X Y => g (X,Y)⟩

end
end Puente.Mag.Space
