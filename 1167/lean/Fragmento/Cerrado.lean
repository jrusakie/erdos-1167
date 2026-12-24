import Fragmento.Espejo

/-!
The collapsed universe of a full support is closed under the finite
set operations actually used below. The powerset assertion comes
from the varying-subset theorem, not just from relativization.
-/
namespace Puente.Bounded.Slice
open Filter Trace
noncomputable section
variable {M : Type} [SetModel M] {k : Ic M} {t : Sky k} {Y x y : M}

/-- Individual subsets are available. The collection of all subsets
need not itself be a member. -/
structure Frame (Y : M) : Prop where
  trans : TransSet Y
  pair : ∀ {x y}, x ε Y → y ε Y → upair x y ε Y
  rect : ∀ {x y}, x ε Y → y ε Y → rectangle x y ε Y
  subset : ∀ {x y}, y ε Y → incl x y → x ε Y

structure Closed (Y : M) : Prop where
  trans : TransSet Y
  pair : ∀ {x y}, x ε Y → y ε Y → upair x y ε Y
  join : ∀ {x y}, x ε Y → y ε Y → un x y ε Y
  powers : ∀ {x}, x ε Y → pow x ε Y

theorem Closed.subset (c : Closed Y) (e : y ε Y) (u : incl x y) : x ε Y :=
  c.trans (c.powers e) (mem_pow.mpr u)

theorem Closed.pr (c : Closed Y) (a : x ε Y) (b : y ε Y) : Puente.pr x y ε Y :=
  c.pair (c.pair a a) (c.pair a b)

theorem Closed.pairs (c : Closed Y) (a : x ε Y) (b : y ε Y) : pairSpace x y ε Y :=
  c.powers (c.powers (c.join a b))

theorem Closed.frame (c : Closed Y) : Frame Y :=
  ⟨c.trans,c.pair,fun u v => c.subset (c.pairs u v) (rectangle_sub _ _),c.subset⟩

theorem Closed.coords (c : Closed Y) (a : x ε Y) (n : ℕ) : Prepare.coords n x ε Y := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [Prepare.coords,Function.iterate_succ_apply']
    exact c.powers ih

theorem original (h : t.Full) : Closed t.Y := ⟨t.trans,h.pair,h.join,h.powers⟩

theorem collapsed (h : t.Full) : ∀ᶠ s in t.D, Closed (pi s.val t.Y) := by
  have p : ∀ᶠ s in t.D, ∀ x, x ε pi s.val t.Y → pow x ε pi s.val t.Y := by
    refine t.each (by fun_prop) fun x hx => ?_
    filter_upwards [t.power (h.powers hx),t.fine (h.powers hx)] with s a b
    rw [← a]; exact into b (h.powers hx)
  have w : ∀ᶠ s in t.D, ∀ x, x ε pi s.val t.Y → ∀ y, y ε pi s.val t.Y →
      upair x y ε pi s.val t.Y ∧ un x y ε pi s.val t.Y := by
    refine t.each (by fun_prop) fun x hx => t.each (by fun_prop) fun y hy => ?_
    filter_upwards [t.fine hx,t.fine hy,t.fine (h.pair hx hy),t.fine (h.join hx hy)] with s a b f g
    rw [← Sky.upair_eq a b,← Sky.union_eq]
    exact ⟨into f (h.pair hx hy),into g (h.join hx hy)⟩
  filter_upwards [p,w] with s l r
  refine ⟨?_,fun a b => (r _ a _ b).1,fun a b => (r _ a _ b).2,fun e => l _ e⟩
  intro x y hx hy
  obtain ⟨u,hu,_,rfl⟩ := Trace.mem.mp hx
  obtain ⟨v,hv,m,rfl⟩ := Trace.mem.mp hy
  exact into m (t.trans hu hv)

end
end Puente.Bounded.Slice
