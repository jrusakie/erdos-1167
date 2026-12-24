import Certificado.Colapso

/-!
Large sets of small traces. All quantification over an entire trace is
obtained by internal diagonal intersection.
-/
namespace Puente
open Filter
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k : Ic M}

structure Sky (k : Ic M) where
  Y : M
  trans : ∀ {x y}, x ε Y → y ε x → y ε Y
  D : Filter (El (pow Y))
  u : Normal k D Extract.elts

theorem Super.sky (h : Super k) (B : M) : ∃ t : Sky k, B ε t.Y := by
  obtain ⟨Y,hy,sy⟩ := exists_trans B
  obtain ⟨D,u⟩ := h.localMeasure Y
  exact ⟨⟨Y,fun {_ _} a b => sy _ _ a b,D,u⟩,hy⟩

namespace Sky
variable (t : Sky k)

abbrev S := El (pow t.Y)
instance : t.D.NeBot := t.u.ne

@[fun_prop] theorem df {p : A → t.S → Prop}
    (d : Df M (fun z : A × t.S => p z.1 z.2)) :
    Df M (fun x => ∀ᶠ s in t.D, p x s) := t.u.eventually d

theorem sub {s : t.S} {x : M} (h : x ε s.val) : x ε t.Y := mem_pow.mp s.property _ h

theorem fine {x : M} (h : x ε t.Y) : ∀ᶠ s in t.D, x ε s.val := t.u.fine ⟨x,h⟩

theorem diag (p : M → t.S → Prop) (d : Df M (fun z : M × t.S => p z.1 z.2))
    (h : ∀ x, x ε t.Y → ∀ᶠ s in t.D, p x s) : ∀ᶠ s in t.D, ∀ x, x ε s.val → p x s := by
  have hh := t.u.diag (fun b s => p b.val s)
    (d.comp (f := fun z : El t.Y × t.S => (z.1.val,z.2)) (by fun_prop)) fun b => h _ b.property
  exact hh.mono fun _ e x hx => e ⟨x,t.sub hx⟩ hx

theorem diag₂ (p : M → M → t.S → Prop) (d : Df M (fun z : (M × M) × t.S => p z.1.1 z.1.2 z.2))
    (h : ∀ x, x ε t.Y → ∀ y, y ε t.Y → ∀ᶠ s in t.D, p x y s) :
    ∀ᶠ s in t.D, ∀ x, x ε s.val → ∀ y, y ε s.val → p x y s := by
  refine t.diag _ ?_ fun x hx => t.diag _ ?_ (h x hx)
  · refine Df.all (Df.imp (by fun_prop) ?_)
    exact d.comp (f := fun z : (M × t.S) × M => ((z.1.1,z.2),z.1.2)) (by fun_prop)
  · exact d.comp (f := fun z : M × t.S => ((x,z.1),z.2)) (by fun_prop)

theorem decide {p : t.S → Prop} (d : Df M p) :
    (∀ᶠ s in t.D, p s) ↔ ¬ (∀ᶠ s in t.D, ¬p s) := by
  rw [t.u.neg d,not_not]

theorem extensional :
    ∀ᶠ s in t.D, ∀ x, x ε s.val → ∀ y, y ε s.val →
      (∀ a, a ε s.val → (a ε x ↔ a ε y)) → x = y := by
  refine t.diag₂ _ (by fun_prop) fun x hx y hy => ?_
  by_cases e : x = y
  · exact Eventually.of_forall fun _ _ => e
  have w : ∃ a, ¬ (a ε x ↔ a ε y) := by
    by_contra! h
    exact e (set_ext h)
  obtain ⟨a,ha⟩ := w
  have hy' : a ε t.Y := by
    by_cases h : a ε x
    · exact t.trans hx h
    · exact t.trans hy (by_contra fun n => ha (iff_of_false h n))
  exact (t.fine hy').mono fun _ m f => (ha (f _ m)).elim

end Sky

namespace Trace

theorem inj {s : M} (ext : ∀ x, x ε s → ∀ y, y ε s →
    (∀ a, a ε s → (a ε x ↔ a ε y)) → x = y) (x : M) :
    x ε s → ∀ y, y ε s → pi s x = pi s y → x = y := by
  refine mem_ind (p := fun x => x ε s → ∀ y, y ε s → pi s x = pi s y → x = y)
    (by fun_prop) ?_ x
  intro b ih hb y hy e
  refine ext b hb y hy fun a ha => ⟨fun h => ?_,fun h => ?_⟩
  · have l := into ha h
    rw [e] at l
    obtain ⟨z,hz,g,r⟩ := mem.mp l
    rwa [ih _ h ha z g r]
  · have l := into ha h
    rw [← e] at l
    obtain ⟨z,hz,g,r⟩ := mem.mp l
    rwa [← ih _ hz g a ha r.symm]

end Trace

namespace Sky
open Trace
variable (t : Sky k)

theorem faithful :
    ∀ᶠ s in t.D, ∀ x, x ε s.val → ∀ y, y ε s.val →
      (pi s.val x = pi s.val y ↔ x = y) ∧ (pi s.val x ε pi s.val y ↔ x ε y) := by
  filter_upwards [t.extensional] with s h x hx y hy
  refine ⟨⟨inj h x hx y hy,congrArg _⟩,?_,into hx⟩
  intro g
  obtain ⟨z,hz,f,e⟩ := mem.mp g
  rwa [inj h _ hx _ f e]

theorem keeps {x y : M} (hx : x ε t.Y) (hy : y ε t.Y) :
    ∀ᶠ s in t.D, (pi s.val x ε pi s.val y ↔ x ε y) := by
  filter_upwards [t.faithful,t.fine hx,t.fine hy] with s h a b
  exact (h x a y b).2

end Sky
end
end Puente
