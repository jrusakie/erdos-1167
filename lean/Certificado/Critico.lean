import Certificado.Regla

/-! Reflection of inaccessibility, with its point of evaluation fixed. -/
namespace Puente.Sky
open Filter Trace
noncomputable section

variable {M A : Type} [SetModel M] [Cod M A] {k : Ic M} {t : Sky k} {x y : M}

theorem Full.strict (g : t.Full) (hx : x ε t.Y) (hy : y ε t.Y) :
    ∀ᶠ s in t.D, Ic.card (pi s.val x) < Ic.card (pi s.val y) ↔ Ic.card x < Ic.card y := by
  simp only [← not_le]
  exact (g.le hy hx).mono fun _ e => not_congr e

theorem Full.initial (g : t.Full) {i : Ic M} (h : i.set ε t.Y) :
    ∀ᶠ s in t.D, (Ic.card (pi s.val i.set)).set = pi s.val i.set := by
  have e : ∀ᶠ s in t.D, ∀ b, b ε pi s.val i.set → ¬Inj (pi s.val i.set) b := by
    refine t.each (by fun_prop) fun b hb => ?_
    exact (g.inj h (t.trans h hb)).mono fun _ l he => Ic.maximal hb (inj_iff.mp (l.mp he))
  filter_upwards [e] with s l
  let c : Ic M := ⟨⟨_,Trace.on i.on s.val⟩,fun b hb => l b.val hb⟩
  exact congrArg Ic.set (Ic.card_set c)

theorem Full.bound (g : t.Full) (h : x ε t.Y) (b : BoundTest x) :
    ∀ᶠ s in t.D, BoundTest (pi s.val x) := by
  have u : ∀ᶠ s in t.D, ∀ y, y ε pi s.val (pow x) → ¬Inj (pi s.val x) y →
      ∃ z, z ε pi s.val x ∧ ∀ a, a ε y → a ε z := by
    refine t.each (by fun_prop) fun y hy => ?_
    have h' := t.trans (g.powers h) hy
    by_cases n : Inj x y
    · exact (g.inj h h').mono fun _ e f => (f (e.mpr n)).elim
    obtain ⟨z,hz,hb⟩ := b y hy n
    filter_upwards [t.fine (t.trans h hz)] with s f _
    refine ⟨_,into f hz,fun a ha => ?_⟩
    obtain ⟨c,hc,m,rfl⟩ := Trace.mem.mp ha
    exact into m (hb _ hc)
  filter_upwards [u,t.power (g.powers h)] with s l e
  unfold BoundTest
  rwa [← e]

theorem Full.limit (g : t.Full) (h : x ε t.Y) (b : LimitTest x) :
    ∀ᶠ s in t.D, LimitTest (pi s.val x) := by
  unfold LimitTest
  refine t.each (by fun_prop) fun y hy => ?_
  have l := g.powers (t.trans h hy)
  filter_upwards [g.inj h l,t.power l] with s e f
  rw [← f,e]
  exact b _ hy

theorem whole (h : x ε t.Y) (l : Ic.card x < k) : ∀ᶠ s in t.D, incl x s.val := by
  have g := t.u.meet (by rwa [Ic.mk_el] : Ic.mk M (El x) < k)
    (fun a s => a.val ε s.val) (by fun_prop) (fun a => t.fine (t.trans h a.property))
  exact g.mono fun _ e b hb => e ⟨b,hb⟩

theorem fixed_ord (h : x ε k.set) (g : k.set ε t.Y) : ∀ᶠ s in t.D, pi s.val x = x :=
  (whole (t.trans g h) ((Ic.mem_iff (k.on.mem h) k).mp h)).mono fun _ e =>
    Trace.fixed (k.on.mem h).1 e

def crit (t : Sky k) (s : t.S) := Ic.card (pi s.val k.set)

@[fun_prop] theorem crit_df (t : Sky k) {f : A → t.S} (df : Df M f) :
    Df M (fun a => t.crit (f a)) := by unfold crit; fun_prop

theorem Full.tail (g : t.Full) (e : k.set ε t.Y) {i : Ic M} (h : i < k) :
    ∀ᶠ s in t.D, i < t.crit s := by
  filter_upwards [g.initial e,t.fine (t.trans e (Ic.lt_def.mp h)),fixed_ord (Ic.lt_def.mp h) e]
    with s f a b
  rw [Ic.lt_def,crit,f,← b]
  exact into a h

theorem Full.inacc (g : t.Full) (e : k.set ε t.Y) (h : k.Inacc) :
    ∀ᶠ s in t.D, (t.crit s).Inacc := by
  obtain ⟨a,b,c⟩ := Ic.inacc_iff.mp h
  filter_upwards [g.initial e,g.tail e a,g.bound e b,g.limit e c] with s f l u v
  refine Ic.inacc_iff.mpr ⟨l,?_⟩
  rw [crit,f]
  exact ⟨u,v⟩

theorem cut (e : k.set ε t.Y) (h : Ic.omega M ≤ k) :
    ∀ᶠ s in t.D, ∃ b : k.V, pi s.val k.set = b.val.val ∧
      ∀ x, x ε k.set → (x ε s.val ↔ x ε b.val.val) := by
  have u := t.u.restrict (f := fun a : k.V =>
    (⟨a.val.val,t.trans e a.property⟩ : El t.Y)) (by fun_prop)
      fun _ _ g => Subtype.ext (Subtype.ext (congrArg (fun x : El t.Y => x.val) g))
  obtain ⟨z,_,p,_⟩ := u.seed h
  filter_upwards [p] with s r
  have f : ∀ x, x ε k.set → (x ε s.val ↔ x ε (z s).val.val) :=
    fun x hx => r ⟨⟨x,k.on.mem hx⟩,hx⟩
  refine ⟨z s,?_,f⟩
  apply set_ext
  intro b
  rw [Trace.mem]
  have fixed (x : M) (hx : x ε (z s).val.val) : pi s.val x = x :=
    Trace.fixed ((z s).val.property.mem hx).1 fun y hy =>
      (f _ (k.on.1 _ (z s).property _ ((z s).val.property.1 _ hx _ hy))).mpr
        ((z s).val.property.1 _ hx _ hy)
  constructor
  · rintro ⟨x,hx,l,rfl⟩
    have d := (f x hx).mp l
    rwa [fixed _ d]
  · intro l
    have d := k.on.1 _ (z s).property _ l
    exact ⟨b,d,(f b d).mpr l,(fixed _ l).symm⟩

theorem Full.segment (g : t.Full) (e : k.set ε t.Y) (h : Ic.omega M ≤ k) :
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
end Puente.Sky
