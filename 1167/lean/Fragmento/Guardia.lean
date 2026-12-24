import Fragmento.Fijas
import Fragmento.Listas

/-! The guard is reflected with an explicit size bound for the top
row. Derived from Certificado.Superior and Certificado.Proyeccion. -/
namespace Puente
open Filter Trace Prepare
noncomputable section
variable {M : Type} [SetModel M] {k : Ic M} {t : Sky k} {L W x y z p r R : M} {m : ℕ}

theorem Prepare.pool_tight (h : Ic.omega M ≤ k) (i : 1 ≤ m)
    (u : Ic.card L ≤ k) (v : Ic.card W ≤ k.tower m) :
    Ic.card (pool L W) ≤ k.tower m := by
  obtain ⟨d,rfl⟩ : ∃ d, m = d+1 := ⟨m-1,by omega⟩
  have a := Ic.tower_hi h (d+1)
  have size : Ic.card (surface L W) ≤ k.tower (d+1) :=
    rect_card a (u.trans (k.tower_ge _)) (rect_card a v (props.trans a))
  rw [Ic.tower_succ] at size ⊢
  rw [← Ic.mk_el]
  exact Bounded.subsets_size (Ic.tower_hi h d) (k.tower_ge _) size
    (f := fun a : El (pool L W) => a.val) (by fun_prop) Subtype.val_injective
    (fun a => (mem_pool.mp a.property).1)
    (fun a => (budget.mp (mem_pool.mp a.property).2).trans (max_le h u))

namespace Sky.Room

theorem pool_mem (g : t.Room m) (i : 1 ≤ m) (e : k.set ε t.Y) (hi : k.Inacc)
    (l : L ε t.Y) (w : W ε t.Y) (u : Ic.card L ≤ k) (v : Ic.card W ≤ k.tower m) :
    pool L W ε t.Y := by
  have a : surface L W ε t.Y := g.rect l (g.rect w (g.bits e hi).mem)
  exact g.H.close g.inf (fun _ z => g.subset a (mem_pool.mp z).1)
    (pool_tight hi.inf i u v)

theorem pool_eq (g : t.Room m) (e : k.set ε t.Y) (hi : k.Inacc)
    (l : L ε t.Y) (w : W ε t.Y) :
    ∀ᶠ s in t.D, pi s.val (pool L W) = pool (pi s.val L) (pi s.val W) := by
  have b := g.bits e hi
  have v : incl (pow (surface L W)) t.Y := g.subsets (g.rect l (g.rect w b.mem))
  refine pool_project v ?_ ?_
  · filter_upwards [t.power_in v,g.rectangles l (g.rect w b.mem),g.rectangles w b.mem,
      show ∀ᶠ s in t.D, pi s.val (all M Prop) = all M Prop from b.fix] with s a c d f
    unfold surface at *
    rw [a,c,d,f]
  intro u m
  have p := v _ m
  exact budget_eq e hi (g.le p l) (g.le p (t.trans e (Ic.lt_def.mp hi.uncountable)))

theorem fires_eq (g : t.Room m) (e : k.set ε t.Y) (hi : k.Inacc)
    (l : L ε t.Y) (m : z ε t.Y) (a : r ε t.Y) (u : x ε t.Y) (b : Prop) :
    ∀ᶠ s in t.D, fires (pi s.val L) (pi s.val z) (pi s.val r) (pi s.val x) b ↔
      fires L z r x b := by
  unfold fires
  refine t.some_iff l (by fun_prop) fun q hq => and_ae (incl_eq (t.trans l hq) a) ?_
  filter_upwards [g.edge (t.trans l hq) (g.pr u (g.bit e b)) m,g.code u (g.bit e b),
    g.bit_code e hi b] with s h r v
  rwa [r,v] at h

set_option maxHeartbeats 800000 in
theorem coherent_eq (g : t.Room m) (e : k.set ε t.Y) (hi : k.Inacc)
    (l : L ε t.Y) (w : W ε t.Y) (a : p ε t.Y) (d : R ε t.Y) :
    ∀ᶠ s in t.D, Coherent (pi s.val L) (pi s.val W) (pi s.val p) (pi s.val R) ↔
      Coherent L W p R := by
  unfold Coherent
  refine t.over_iff l (by fun_prop) fun r hr => imp_ae (incl_eq a (t.trans l hr)) ?_
  refine t.over_iff d (by fun_prop) fun u hu => t.over_iff d (by fun_prop) fun v hv => ?_
  refine t.over_iff w (by fun_prop) fun x hx => t.over_iff w (by fun_prop) fun y hy => ?_
  refine bit_iff fun b => bit_iff fun c => ?_
  filter_upwards [g.fires_eq e hi l (t.trans d hu) (t.trans l hr) (t.trans w hx) b,
    g.fires_eq e hi l (t.trans d hv) (t.trans l hr) (t.trans w hy) c,
    equal (t.trans d hu) (t.trans d hv),equal (t.trans w hx) (t.trans w hy)] with s h j m n
  rw [h,j,m,n]

theorem allowed_eq (g : t.Room m) (i : 1 ≤ m) (e : k.set ε t.Y) (hi : k.Inacc)
    (l : L ε t.Y) (w : W ε t.Y) (a : p ε t.Y) (d : R ε t.Y)
    (u : Ic.card L ≤ k) (v : Ic.card W ≤ k.tower m) :
    ∀ᶠ s in t.D, Allowed (pi s.val k.set) (pi s.val L) (pi s.val W) (pi s.val p) (pi s.val R) ↔
      Allowed k.set L W p R := by
  filter_upwards [incl_eq d (g.pool_mem i e hi l w u v),g.pool_eq e hi l w,
    g.strict d e,
    g.coherent_eq e hi l w a d] with s b j m n
  unfold Allowed
  rw [← j,b,m,n]


theorem send_pr (g : t.Room m) (hx : x ε t.Y) (hy : y ε t.Y) :
    ∀ᶠ s in t.D, pi s.val (send y (Puente.pr x)) = send (pi s.val y) (Puente.pr (pi s.val x)) := by
  have d : Df M (Puente.pr x) := by fun_prop
  have a : ∀ᶠ s in t.D, incl (pi s.val (send y (Puente.pr x))) (send (pi s.val y) (Puente.pr (pi s.val x))) := by
    refine t.each (by fun_prop) fun z hz => ?_
    obtain ⟨b,hb,rfl⟩ := (mem_send d).mp hz
    filter_upwards [t.fine (t.trans hy hb),g.code hx (t.trans hy hb)] with s h l
    exact (mem_send (by fun_prop)).mpr ⟨_,into h hb,l⟩
  have b : ∀ᶠ s in t.D, ∀ b, b ε pi s.val y → Puente.pr (pi s.val x) b ε pi s.val (send y (Puente.pr x)) := by
    refine t.each (by fun_prop) fun z hz => ?_
    have l := t.trans hy hz
    filter_upwards [t.fine (g.pr hx l),g.code hx l] with s h e
    rw [← e]
    exact into h ((mem_send d).mpr ⟨z,hz,rfl⟩)
  filter_upwards [a,b] with s h l
  refine h.antisymm fun z hz => ?_
  obtain ⟨v,hv,rfl⟩ := (mem_send (by fun_prop : Df M (Puente.pr (pi s.val x)))).mp hz
  exact l v hv


end Sky.Room
end
end Puente
