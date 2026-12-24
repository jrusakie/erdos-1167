import Certificado.Recinto

/-!
Comparison is reflected, including in the direction where an injection
exists only on the variable traces. Bound the graph in a power set and
use a left-unique total relation. Internal choice is used on return.
-/
namespace Puente
open Filter Trace
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k : Ic M}

def pairSpace (x y : M) : M := pow (pow (un x y))
@[fun_prop] theorem Df.pairSpace {x y : A → M} (dx : Df M x) (dy : Df M y) :
    Df M (fun a => Puente.pairSpace (x a) (y a)) := ((dx.un dy).pow).pow

theorem mem_pairSpace {x y a b : M} (ha : a ε x) (hb : b ε y) : Puente.pr a b ε pairSpace x y := by
  apply mem_pow.mpr
  intro z hz
  apply mem_pow.mpr
  intro w hw
  rcases mem_upair.mp hz with rfl|rfl <;> rcases mem_upair.mp hw with rfl|rfl
  · exact mem_un.mpr (.inl ha)
  · exact mem_un.mpr (.inl ha)
  · exact mem_un.mpr (.inl ha)
  · exact mem_un.mpr (.inr hb)

theorem inj_bdd {x y : M} : Inj x y ↔
    ∃ f, f ε pow (pairSpace x y) ∧
      (∀ a, a ε x → ∃ b, b ε y ∧ Puente.pr a b ε f) ∧
      ∀ a, a ε x → ∀ c, c ε x → ∀ b, b ε y → Puente.pr a b ε f → Puente.pr c b ε f → a = c := by
  constructor
  · rintro ⟨f,h,e⟩
    refine ⟨f,mem_pow.mpr ?_,fun a ha => ?_,fun a ha c hc b _ => e _ _ _ ha hc⟩
    · intro t ht
      obtain ⟨a,b,ha,rfl⟩ := h.dom _ ht
      exact mem_pairSpace ha (h.ran _ _ ha ht)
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

namespace Sky
variable {t : Sky k} {x y z : M}

theorem union_eq (s x y : M) : pi s (un x y) = un (pi s x) (pi s y) := by
  apply set_ext
  intro a
  rw [mem_un]
  simp only [Trace.mem,mem_un]
  grind

theorem Full.pairs (g : t.Full) (hx : x ε t.Y) (hy : y ε t.Y) : pairSpace x y ε t.Y :=
  g.powers (g.powers (g.join hx hy))

theorem Full.space (g : t.Full) (hx : x ε t.Y) (hy : y ε t.Y) :
    ∀ᶠ s in t.D, pi s.val (pairSpace x y) = pairSpace (pi s.val x) (pi s.val y) := by
  have l := g.powers (g.join hx hy)
  filter_upwards [t.power (g.powers l),t.power l] with s h e
  unfold pairSpace
  rw [h,e,union_eq]

theorem equal (hx : x ε t.Y) (hy : y ε t.Y) :
    ∀ᶠ s in t.D, pi s.val x = pi s.val y ↔ x = y := by
  filter_upwards [t.faithful,t.fine hx,t.fine hy] with s e a b
  exact (e x a y b).1

theorem Full.edge (g : t.Full) (hx : x ε t.Y) (hy : y ε t.Y) (hz : z ε t.Y) :
    ∀ᶠ s in t.D, Puente.pr (pi s.val x) (pi s.val y) ε pi s.val z ↔ Puente.pr x y ε z := by
  filter_upwards [t.keeps (g.pr hx hy) hz,g.code hx hy] with s e a
  rwa [← a]

theorem Full.inj (g : t.Full) (hx : x ε t.Y) (hy : y ε t.Y) :
    ∀ᶠ s in t.D, Inj (pi s.val x) (pi s.val y) ↔ Inj x y := by
  have l := g.powers (g.pairs hx hy)
  have e : ∀ᶠ s in t.D, pi s.val (pow (pairSpace x y)) =
      pow (pairSpace (pi s.val x) (pi s.val y)) := by
    filter_upwards [t.power l,g.space hx hy] with s h a
    rw [h,a]
  simp only [inj_bdd]
  apply Eventually.mp e
  suffices a : ∀ᶠ s in t.D,
      (∃ f, f ε pi s.val (pow (pairSpace x y)) ∧
        (∀ a, a ε pi s.val x → ∃ b, b ε pi s.val y ∧ Puente.pr a b ε f) ∧
        ∀ a, a ε pi s.val x → ∀ c, c ε pi s.val x → ∀ b, b ε pi s.val y →
          Puente.pr a b ε f → Puente.pr c b ε f → a = c) ↔ Inj x y by
    filter_upwards [a] with s h r
    rw [← r,← inj_bdd]
    exact h
  simp only [inj_bdd]
  refine t.some_iff l (by fun_prop) fun f hf => ?_
  have hF := t.trans l hf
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

theorem Full.le (g : t.Full) (hx : x ε t.Y) (hy : y ε t.Y) :
    ∀ᶠ s in t.D, Ic.card (pi s.val x) ≤ Ic.card (pi s.val y) ↔ Ic.card x ≤ Ic.card y := by
  simp only [Ic.card_le,← inj_iff]
  exact g.inj hx hy

end Sky
end
end Puente
