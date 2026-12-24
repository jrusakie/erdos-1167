import Fragmento.Herencia

/-!
Use H((beth_d(k))⁺). It is closed under pairs, joins and subsets,
and powers are only needed with a proof of the new size bound.
The bounded injection test is adapted from Certificado.Reflejo.
-/
namespace Puente.Sky
open Filter Trace Prepare Bounded
noncomputable section
variable {M : Type} [SetModel M] {k : Ic M} {t : Sky k} {x y z : M} {d n : ℕ}

structure Room (t : Sky k) (d : ℕ) : Prop where
  high : k.Inacc
  H : Hereditary.Model (k.tower d) t.Y

namespace Room

theorem make (u : PartialSC k (k.tower (d+1))) : ∃ t : Sky k, t.Room d := by
  have a := u.inacc (k.tower_ge _)
  obtain ⟨Y,h,m⟩ := Hereditary.exists_model (Ic.tower_hi a.inf d)
  have b : Ic.mk M (El Y) ≤ k.tower (d+1) := by
    rw [Ic.mk_el,Ic.tower_succ _ d]
    exact m
  obtain ⟨D,g⟩ := (u.2 _ b).measure
  exact ⟨⟨Y,h.trans,D,g⟩,a,h⟩

theorem inf (g : t.Room d) : Ic.omega M ≤ k.tower d := Ic.tower_hi g.high.inf _

theorem pair (g : t.Room d) (hx : x ε t.Y) (hy : y ε t.Y) : upair x y ε t.Y :=
  g.H.pair g.inf hx hy

theorem join (g : t.Room d) (hx : x ε t.Y) (hy : y ε t.Y) : un x y ε t.Y :=
  g.H.join g.inf hx hy

theorem subset (g : t.Room d) (hy : y ε t.Y) (l : incl x y) : x ε t.Y := g.H.sub g.inf hy l

theorem subsets (g : t.Room d) (hx : x ε t.Y) : incl (pow x) t.Y :=
  fun _ m => g.subset hx (mem_pow.mp m)

theorem power_small (g : t.Room d) (hx : x ε t.Y) (m : Ic.card x < k) :
    pow x ε t.Y := g.H.powers g.inf hx (by
  rw [← Ic.exp_eq]
  exact (g.high.limit _ m).le.trans (k.tower_ge _))

theorem ordinal (g : t.Room d) {i : Ic M} (h : i ≤ k.tower d) :
    i.set ε t.Y := g.H.ordinal g.inf h

theorem top (g : t.Room d) : k.set ε t.Y := g.ordinal (k.tower_ge _)

theorem pr (g : t.Room d) (hx : x ε t.Y) (hy : y ε t.Y) : Puente.pr x y ε t.Y :=
  g.pair (g.pair hx hx) (g.pair hx hy)

theorem code (g : t.Room d) (hx : x ε t.Y) (hy : y ε t.Y) :
    ∀ᶠ s in t.D, pi s.val (Puente.pr x y) = Puente.pr (pi s.val x) (pi s.val y) := by
  filter_upwards [t.fine hx,t.fine hy,t.fine (g.pair hx hx),t.fine (g.pair hx hy)]
    with s a b c d
  unfold Puente.pr
  rw [upair_eq c d,upair_eq a a,upair_eq a b]

theorem edge (g : t.Room d) (hx : x ε t.Y) (hy : y ε t.Y) (hz : z ε t.Y) :
    ∀ᶠ s in t.D, Puente.pr (pi s.val x) (pi s.val y) ε pi s.val z ↔ Puente.pr x y ε z := by
  filter_upwards [t.keeps (g.pr hx hy) hz,g.code hx hy] with s e a
  rwa [← a]


theorem rect (g : t.Room d) (a : x ε t.Y) (b : y ε t.Y) : rectangle x y ε t.Y := by
  refine g.H.close g.inf ?_ (rect_card g.inf (g.H.size a) (g.H.size b))
  intro z hz
  obtain ⟨_,u,_,v,rfl⟩ := mem_rectangle.mp hz
  exact g.pr (t.trans a u) (t.trans b v)

theorem rectangles (g : t.Room d) (a : x ε t.Y) (b : y ε t.Y) :
    ∀ᶠ s in t.D, pi s.val (rectangle x y) = rectangle (pi s.val x) (pi s.val y) :=
  rect_eq a b (g.rect a b) fun _ u _ v => g.code (t.trans a u) (t.trans b v)

theorem inj_rect_bdd {x y : M} : Inj x y ↔
    ∃ f, f ε pow (rectangle x y) ∧
      (∀ a, a ε x → ∃ b, b ε y ∧ Puente.pr a b ε f) ∧
      ∀ a, a ε x → ∀ c, c ε x → ∀ b, b ε y → Puente.pr a b ε f → Puente.pr c b ε f → a = c := by
  constructor
  · rintro ⟨f,h,e⟩
    refine ⟨f,mem_pow.mpr ?_,fun a ha => ?_,fun a ha c hc b _ => e _ _ _ ha hc⟩
    · intro t ht
      obtain ⟨a,b,ha,rfl⟩ := h.dom _ ht
      exact pr_mem ha (h.ran _ _ ha ht)
    · obtain ⟨b,hb,_⟩ := h.tot a ha
      exact ⟨b,h.ran _ _ ha hb,hb⟩
  · rintro ⟨f,_,h,e⟩
    obtain ⟨g,dg,hg⟩ := choice (M := M) (R := fun a : El x => fun b : El y => Puente.pr a.val b.val ε f)
      (by fun_prop) fun a => by
        obtain ⟨b,hb,r⟩ := h _ a.property
        exact ⟨⟨b,hb⟩,r⟩
    refine inj_iff.mpr ⟨g,dg,fun a b l => Subtype.ext (e _ a.property _ b.property _
      (g b).property ?_ (hg b))⟩
    rw [← l]
    exact hg a

theorem inj (g : t.Room d) (hx : x ε t.Y) (hy : y ε t.Y) :
    ∀ᶠ s in t.D, Inj (pi s.val x) (pi s.val y) ↔ Inj x y := by
  have l := g.subsets (g.rect hx hy)
  have e : ∀ᶠ s in t.D, pi s.val (pow (rectangle x y)) =
      pow (rectangle (pi s.val x) (pi s.val y)) := by
    filter_upwards [t.power_in l,g.rectangles hx hy] with s h a
    rw [h,a]
  simp only [inj_rect_bdd]
  apply Eventually.mp e
  suffices a : ∀ᶠ s in t.D,
      (∃ f, f ε pi s.val (pow (rectangle x y)) ∧
        (∀ a, a ε pi s.val x → ∃ b, b ε pi s.val y ∧ Puente.pr a b ε f) ∧
        ∀ a, a ε pi s.val x → ∀ c, c ε pi s.val x → ∀ b, b ε pi s.val y →
          Puente.pr a b ε f → Puente.pr c b ε f → a = c) ↔ Inj x y by
    filter_upwards [a] with s h r
    rw [← r,← inj_rect_bdd]
    exact h
  simp only [inj_rect_bdd]
  refine t.some_in l (by fun_prop) fun f hf => ?_
  have hF := l _ hf
  have h1 : ∀ᶠ s in t.D,
      (∀ a, a ε pi s.val x → ∃ b, b ε pi s.val y ∧ Puente.pr a b ε pi s.val f) ↔
      (∀ a, a ε x → ∃ b, b ε y ∧ Puente.pr a b ε f) :=
    t.over_iff hx (by fun_prop) fun _ ha =>
      t.some_iff hy (by fun_prop) fun _ hb => g.edge (t.trans hx ha) (t.trans hy hb) hF
  suffices h2 : ∀ᶠ s in t.D,
      (∀ a, a ε pi s.val x → ∀ c, c ε pi s.val x → ∀ b, b ε pi s.val y →
        Puente.pr a b ε pi s.val f → Puente.pr c b ε pi s.val f → a = c) ↔
      (∀ a, a ε x → ∀ c, c ε x → ∀ b, b ε y → Puente.pr a b ε f → Puente.pr c b ε f → a = c) from
    (h1.and h2).mono fun _ h => and_congr h.1 h.2
  refine t.over_iff hx (by fun_prop) fun a ha =>
    t.over_iff hx (by fun_prop) fun c hc => t.over_iff hy (by fun_prop) fun b hb => ?_
  filter_upwards [g.edge (t.trans hx ha) (t.trans hy hb) hF,
    g.edge (t.trans hx hc) (t.trans hy hb) hF,equal (t.trans hx ha) (t.trans hx hc)] with s h i j
  rw [h,i,j]

theorem le (g : t.Room d) (hx : x ε t.Y) (hy : y ε t.Y) :
    ∀ᶠ s in t.D, Ic.card (pi s.val x) ≤ Ic.card (pi s.val y) ↔ Ic.card x ≤ Ic.card y := by
  simp only [Ic.card_le,← inj_iff]
  exact g.inj hx hy


end Room
end
end Puente.Sky
