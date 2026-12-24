import Certificado.Familias

/-!
The exact set of ordered pairs. Restricting the alphabet to genuine
pairs is important when bounding its size. The collapse equality is
proved in both directions. No pairs are lost on taking a trace.
-/
namespace Puente
open Filter Trace
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k : Ic M} {x y a b z : M}

def rectangle (x y : M) := pick (pairSpace x y) fun z =>
  ∃ a, a ε x ∧ ∃ b, b ε y ∧ z = pr a b

@[fun_prop] theorem df_rectangle {x y : A → M} (h : Df M x) (g : Df M y) :
    Df M (fun s => rectangle (x s) (y s)) := by unfold rectangle; fun_prop

theorem mem_rectangle : z ε rectangle x y ↔ ∃ a, a ε x ∧ ∃ b, b ε y ∧ z = pr a b := by
  rw [rectangle,mem_pick (by fun_prop)]
  exact ⟨And.right,fun ⟨a,e,b,g,r⟩ => ⟨r.symm ▸ mem_pairSpace e g,a,e,b,g,r⟩⟩

theorem pr_mem (e : a ε x) (g : b ε y) : pr a b ε rectangle x y :=
  mem_rectangle.mpr ⟨a,e,b,g,rfl⟩

theorem rectangle_sub (x y : M) : incl (rectangle x y) (pairSpace x y) := by
  intro z hz
  obtain ⟨_,u,_,v,rfl⟩ := mem_rectangle.mp hz
  exact mem_pairSpace u v

theorem rectangle_all (x y : M) : rectangle x y = all M (El x × El y) := by
  apply set_ext
  intro z
  constructor
  · intro l
    obtain ⟨a,u,b,v,rfl⟩ := mem_rectangle.mp l
    exact mem_all ((⟨a,u⟩ : El x),(⟨b,v⟩ : El y))
  intro e
  obtain ⟨⟨a,b⟩,rfl⟩ := of_mem_all e
  exact pr_mem a.property b.property

theorem rect_card (h : Ic.omega M ≤ k) (s : Ic.card x ≤ k) (t : Ic.card y ≤ k) :
    Ic.card (rectangle x y) ≤ k := by
  rw [rectangle_all]
  exact Ic.pair_le h ((Ic.mk_el _).trans_le s) ((Ic.mk_el _).trans_le t)

namespace Sky
variable {t : Sky k}

theorem rect_eq (hx : x ε t.Y) (hy : y ε t.Y) (r : rectangle x y ε t.Y)
    (code : ∀ a, a ε x → ∀ b, b ε y → ∀ᶠ s in t.D,
      pi s.val (pr a b) = pr (pi s.val a) (pi s.val b)) :
    ∀ᶠ s in t.D, pi s.val (rectangle x y) = rectangle (pi s.val x) (pi s.val y) := by
  have l : ∀ᶠ s in t.D, ∀ z, z ε pi s.val (rectangle x y) →
      z ε rectangle (pi s.val x) (pi s.val y) := by
    refine t.each (by fun_prop) fun z hz => ?_
    obtain ⟨a,u,b,v,rfl⟩ := mem_rectangle.mp hz
    filter_upwards [code a u b v,t.fine (t.trans hx u),t.fine (t.trans hy v)] with s h m n
    rw [h]; exact pr_mem (into m u) (into n v)
  have e : ∀ᶠ s in t.D, ∀ a, a ε pi s.val x →
      ∀ b, b ε pi s.val y → pr a b ε pi s.val (rectangle x y) := by
    refine t.each (by fun_prop) fun a u => t.each (by fun_prop) fun b v => ?_
    filter_upwards [code a u b v,t.fine (t.trans r (pr_mem u v))] with s h m
    rw [← h]; exact into m (pr_mem u v)
  filter_upwards [l,e] with s m n
  refine incl.antisymm m fun z hz => ?_
  obtain ⟨_,u,_,v,rfl⟩ := mem_rectangle.mp hz
  exact n _ u _ v

theorem Full.rect (g : t.Full) (hx : x ε t.Y) (hy : y ε t.Y) : rectangle x y ε t.Y :=
  g.subset (g.pairs hx hy) (rectangle_sub _ _)

theorem Full.rectangles (g : t.Full) (hx : x ε t.Y) (hy : y ε t.Y) :
    ∀ᶠ s in t.D, pi s.val (rectangle x y) = rectangle (pi s.val x) (pi s.val y) :=
  rect_eq hx hy (g.rect hx hy) fun _ u _ v => g.code (t.trans hx u) (t.trans hy v)

end Sky
end
end Puente

