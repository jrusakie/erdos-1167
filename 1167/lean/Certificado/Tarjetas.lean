import Certificado.Rectangulos

/-!
A row term needs at most max(omega, |L|) triples for the lower
partial order L. The bound also allows all masks, including names
which are coherent only below their own prefix.
-/
namespace Puente
open Filter Trace
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k : Ic M} {x y u L W : M}

namespace Prepare

def Budget (L u : M) := Ic.card u ≤ Ic.omega M ∨ Ic.card u ≤ Ic.card L
def surface (L W : M) := rectangle L (rectangle W (all M Prop))
def pool (L W : M) := pick (pow (surface L W)) (Budget L)

@[fun_prop] theorem budget_df {l v : A → M} (dl : Df M l) (dv : Df M v) :
    Df M (fun a => Budget (l a) (v a)) := by unfold Budget; fun_prop

@[fun_prop] theorem surface_df {l w : A → M} (dl : Df M l) (dw : Df M w) :
    Df M (fun a => surface (l a) (w a)) := by unfold surface; fun_prop

@[fun_prop] theorem pool_df {l w : A → M} (dl : Df M l) (dw : Df M w) :
    Df M (fun a => pool (l a) (w a)) := by unfold pool; fun_prop

theorem mem_pool : u ε pool L W ↔ incl u (surface L W) ∧ Budget L u := by
  rw [pool,mem_pick (by fun_prop),mem_pow]; rfl

theorem pool_sub (L W : M) : incl (pool L W) (pow (surface L W)) :=
  fun _ h => mem_pow.mpr (mem_pool.mp h).1

theorem budget : Budget L u ↔ Ic.card u ≤ max (Ic.omega M) (Ic.card L) :=
  le_max_iff.symm

end Prepare
open Prepare
namespace Sky
variable {t : Sky k}

/-- Each side uses only the individual old elements of the domain. -/
theorem pick_eq {p : M → Prop} {q : t.S → M → Prop} (lX : incl x t.Y) (d : Df M p)
    (e : Df M (fun z : t.S × M => q z.1 z.2))
    (h : ∀ a, a ε x → ∀ᶠ s in t.D, q s (pi s.val a) ↔ p a) :
    ∀ᶠ s in t.D, pi s.val (pick x p) = pick (pi s.val x) (q s) := by
  have v : ∀ᶠ s in t.D, ∀ z, z ε pi s.val (pick x p) → q s z :=
    t.each e fun a l => (h _ ((mem_pick d).mp l).1).mono fun _ m => m.mpr ((mem_pick d).mp l).2
  have w : ∀ᶠ s in t.D, ∀ z, z ε pi s.val x → q s z → z ε pi s.val (pick x p) := by
    refine t.each (by fun_prop) fun a l => ?_
    by_cases b : p a
    · exact (t.fine (lX _ l)).mono fun _ g _ => into g ((mem_pick d).mpr ⟨l,b⟩)
    exact (h a l).mono fun _ e m => (b (e.mp m)).elim
  filter_upwards [v,w] with s m n
  apply set_ext
  intro z
  rw [mem_pick (e.sec s)]
  refine ⟨fun l => ⟨?_,m _ l⟩,fun l => n _ l.1 l.2⟩
  obtain ⟨a,u,g,rfl⟩ := Trace.mem.mp l
  exact into g ((mem_pick d).mp u).1

theorem budget_eq (e : k.set ε t.Y) (hi : k.Inacc)
    (h : ∀ᶠ s in t.D, Ic.card (pi s.val u) ≤ Ic.card (pi s.val L) ↔ Ic.card u ≤ Ic.card L)
    (a : ∀ᶠ s in t.D, Ic.card (pi s.val u) ≤ Ic.card (pi s.val (Ic.omega M).set) ↔
      Ic.card u ≤ Ic.card (Ic.omega M).set) :
    ∀ᶠ s in t.D, Budget (pi s.val L) (pi s.val u) ↔ Budget L u := by
  filter_upwards [h,a,fixed_ord (Ic.lt_def.mp hi.uncountable) e] with s l m g
  rw [g,Ic.card_set] at m
  exact or_congr m l

theorem pool_project {t : Sky k} (mx : incl (pow (surface L W)) t.Y)
    (raw : ∀ᶠ s in t.D, pi s.val (pow (surface L W)) =
      pow (surface (pi s.val L) (pi s.val W)))
    (size : ∀ u, u ε pow (surface L W) → ∀ᶠ s in t.D,
      Budget (pi s.val L) (pi s.val u) ↔ Budget L u) :
    ∀ᶠ s in t.D, pi s.val (pool L W) = pool (pi s.val L) (pi s.val W) := by
  have v := pick_eq mx (p := Budget L) (q := fun s => Budget (pi s.val L))
    (by fun_prop) (by fun_prop) size
  filter_upwards [v,raw] with s a b
  unfold pool
  rw [a,b]

end Sky
end
end Puente
