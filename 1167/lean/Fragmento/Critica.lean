import Fragmento.Sala

/-! Initiality, regularity and the strong limit test below the top
cardinal. Specialization of Certificado.Critico to bounded closure. -/
namespace Puente.Sky.Room
open Filter Trace
noncomputable section
variable {M : Type} [SetModel M] {k : Ic M} {t : Sky k} {x y : M} {d : ℕ}

theorem strict (g : t.Room d) (hx : x ε t.Y) (hy : y ε t.Y) :
    ∀ᶠ s in t.D, Ic.card (pi s.val x) < Ic.card (pi s.val y) ↔ Ic.card x < Ic.card y := by
  simp only [← not_le]
  exact (g.le hy hx).mono fun _ e => not_congr e

theorem initial (g : t.Room d) (h : k.set ε t.Y) :
    ∀ᶠ s in t.D, (Ic.card (pi s.val k.set)).set = pi s.val k.set := by
  have e : ∀ᶠ s in t.D, ∀ b, b ε pi s.val k.set → ¬Inj (pi s.val k.set) b := by
    refine t.each (by fun_prop) fun b hb => ?_
    exact (g.inj h (t.trans h hb)).mono fun _ l he => Ic.maximal hb (inj_iff.mp (l.mp he))
  filter_upwards [e] with s l
  let c : Ic M := ⟨⟨_,Trace.on k.on s.val⟩,fun b hb => l b.val hb⟩
  exact congrArg Ic.set (Ic.card_set c)

theorem bound (g : t.Room d) (h : x ε t.Y) (b : BoundTest x) :
    ∀ᶠ s in t.D, BoundTest (pi s.val x) := by
  have u : ∀ᶠ s in t.D, ∀ y, y ε pi s.val (pow x) → ¬Inj (pi s.val x) y →
      ∃ z, z ε pi s.val x ∧ ∀ a, a ε y → a ε z := by
    refine t.each (by fun_prop) fun y hy => ?_
    have h' := g.subset h (mem_pow.mp hy)
    by_cases n : Inj x y
    · exact (g.inj h h').mono fun _ e f => (f (e.mpr n)).elim
    obtain ⟨z,hz,hb⟩ := b y hy n
    filter_upwards [t.fine (t.trans h hz)] with s f _
    refine ⟨_,into f hz,fun a ha => ?_⟩
    obtain ⟨c,hc,m,rfl⟩ := Trace.mem.mp ha
    exact into m (hb _ hc)
  filter_upwards [u,t.power_in (g.subsets h)] with s l e
  unfold BoundTest
  rwa [← e]

theorem limit (g : t.Room d) (h : k.set ε t.Y) (b : LimitTest k.set) :
    ∀ᶠ s in t.D, LimitTest (pi s.val k.set) := by
  unfold LimitTest
  refine t.each (by fun_prop) fun y hy => ?_
  have m := (Ic.mem_iff (k.on.mem hy) k).mp hy
  have l := g.power_small (t.trans h hy) m
  filter_upwards [g.inj h l,t.power l] with s e f
  rw [← f,e]
  exact b _ hy

theorem tail (g : t.Room d) (e : k.set ε t.Y) {i : Ic M} (h : i < k) :
    ∀ᶠ s in t.D, i < t.crit s := by
  filter_upwards [g.initial e,t.fine (t.trans e (Ic.lt_def.mp h)),fixed_ord (Ic.lt_def.mp h) e]
    with s f a b
  rw [Ic.lt_def,crit,f,← b]
  exact into a h

theorem inacc (g : t.Room d) (e : k.set ε t.Y) (h : k.Inacc) :
    ∀ᶠ s in t.D, (t.crit s).Inacc := by
  obtain ⟨a,b,c⟩ := Ic.inacc_iff.mp h
  filter_upwards [g.initial e,g.tail e a,g.bound e b,g.limit e c] with s f l u v
  refine Ic.inacc_iff.mpr ⟨l,?_⟩
  rw [crit,f]
  exact ⟨u,v⟩

theorem segment (g : t.Room d) (e : k.set ε t.Y) (h : Ic.omega M ≤ k) :
    ∀ᶠ s in t.D, t.crit s < k ∧ (t.crit s).set = pi s.val k.set ∧
      ∀ x, x ε k.set → (x ε s.val ↔ x ε (t.crit s).set) := by
  filter_upwards [g.initial e,cut e h] with s f w
  obtain ⟨b,p,r⟩ := w
  change (t.crit s).set = _ at f
  refine ⟨?_,f,?_⟩
  · rw [Ic.lt_def,f,p]
    exact b.property
  · rwa [f,p]


end
end Puente.Sky.Room
