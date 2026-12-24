import Certificado.Fusion

/-! Simultaneous pure refinement for a small collection of dense tests.
Each test can start with an independently specified initial condition. -/
namespace Puente.Prepare.Schedule
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] [Small M A] {c : Schedule M} {p q : M}
  {i : c.J}

theorem Above.refineAll (hp : Above i p) (len : ∀ j : c.J, i < j → Ic.mk M A < j.val)
    {Q : A → M → Prop} (d : Df M (fun z : A × M => Q z.1 z.2))
    (mono : ∀ a q r, incl q r → Q a q → Q a r)
    (step : ∀ a q, Above i q → incl p q → ∃ r, Above i r ∧ incl q r ∧ Q a r) :
    ∃ r, Above i r ∧ incl p r ∧ ∀ a, Q a r := by
  obtain ⟨lt,w⟩ := exists_WO (M := M) (α := A)
  let b : El c.poset := ⟨p,c.mem.mpr hp.1⟩
  let R (a : A) (y : El c.poset) := Above i y.val ∧ incl p y.val ∧ Q a y.val
  have dR : Df M (fun z : A × El c.poset => R z.1 z.2) := by
    unfold R
    exact Df.and (by fun_prop) (Df.and (by fun_prop)
      (d.comp (f := fun z : A × El c.poset => (z.1,z.2.val)) (by fun_prop)))
  have choose (a : A) (f : Fn M A (El c.poset)) (g : ∀ x, lt x a → R x (f x))
      (s : ∀ x, lt x a → ∀ y, lt y x → incl (f y).val (f x).val) :
      ∃ y, R a y ∧ ∀ x, lt x a → incl (f x).val y.val := by
    obtain ⟨q,hq,l,e⟩ := hp.bound (w.df' Df.id (Df.const a))
      (f := fun x => (f x).val) (by fun_prop) len (fun x hx => ⟨(g x hx).1,(g x hx).2.1⟩)
      (fun x hx y hy => by
        rcases w.tri x y with t|rfl|t
        · exact .inl (s y hy x t)
        · exact .inl (incl.refl _)
        · exact .inr (s x hx y t))
    obtain ⟨r,hr,u,v⟩ := step a q hq l
    exact ⟨⟨r,c.mem.mpr hr.1⟩,⟨hr,l.trans u,v⟩,fun x hx => (e x hx).trans u⟩
  obtain ⟨f,g,s⟩ := w.chain b dR (r := fun x y => incl x.val y.val) (by fun_prop) choose
  obtain ⟨r,h,l,e⟩ := hp.bound (d := fun _ => True) (by fun_prop)
    (f := fun x => (f x).val) (by fun_prop) len (fun x _ => ⟨(g x).1,(g x).2.1⟩)
    (fun x _ y _ => by
      rcases w.tri x y with t|rfl|t
      · exact .inl (s y x t)
      · exact .inl (incl.refl _)
      · exact .inr (s x y t))
  exact ⟨r,h,l,fun x => mono x _ _ (e x trivial) (g x).2.2⟩

def Captures (i : c.J) (p u : M) (d : M → Prop) : Prop :=
  ∃ v, Stays i v ∧ incl u v ∧ ∃ r, c.Valid r ∧ d r ∧ c.Mimics (un p v) r

theorem Above.predict (hp : Above i p)
    (len : ∀ j : c.J, i < j → Ic.mk M A < j.val)
    {u : A → M} (du : Df M u) (hu : ∀ a, Stays i (u a))
    {d : A → M → Prop} (dd : Df M (fun z : A × M => d z.1 z.2))
    (dense : ∀ a q, c.Valid q → ∃ r, c.Valid r ∧ incl q r ∧ d a r) :
    ∃ r, Above i r ∧ incl p r ∧ ∀ a, Captures i r (u a) (d a) := by
  refine hp.refineAll len (Q := fun a r => Captures i r (u a) (d a)) ?_ ?_ ?_
  · unfold Captures
    fun_prop
  · rintro a q r l ⟨v,hv,m,w,hw,e,f⟩
    exact ⟨v,hv,m,w,hw,e,f.mono ((l.trans (incl.left _ _)).join (incl.right _ _))⟩
  · intro a q hq _
    obtain ⟨r,hr,l,e⟩ := dense a _ (hq.glue (hu a))
    obtain ⟨y,hy,u',w⟩ := hq.blend hr ((incl.left _ _).trans l)
    have g := pre_mono ((incl.right _ _).trans l) i.val.succ
    change incl (take (u a) i.val) (take r i.val) at g
    rw [(hu a).2] at g
    exact ⟨y,hy,u',_,hr.restrict i,g,r,hr,e,w⟩

end
end Puente.Prepare.Schedule
