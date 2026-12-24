import Certificado.Cielo

/-!
The power-set step includes arbitrary varying subsets. The reverse
inclusion uses both the existence of a coded selector and a diagonal
intersection. Mere elementarity of the uncollapsed trace would not give it.
-/
namespace Puente.Sky
open Filter Trace
noncomputable section
variable {M : Type} [SetModel M] {k : Ic M} (t : Sky k) {X : M}

theorem each {p : t.S → M → Prop} (d : Df M (fun z : t.S × M => p z.1 z.2))
    (h : ∀ y, y ε X → ∀ᶠ s in t.D, p s (pi s.val y)) :
    ∀ᶠ s in t.D, ∀ b, b ε pi s.val X → p s b := by
  have g : ∀ᶠ s in t.D, ∀ y, y ε s.val → y ε X → p s (pi s.val y) := by
    refine t.diag _ ?_ fun y _ => ?_
    · exact Df.imp (by fun_prop)
        (d.comp (f := fun z : M × t.S => (z.2,pi z.2.val z.1)) (by fun_prop))
    · by_cases e : y ε X
      · exact (h y e).mono fun _ l _ => l
      · exact Eventually.of_forall fun _ f => (e f).elim
  filter_upwards [g] with s l b hb
  obtain ⟨y,hy,r,rfl⟩ := Trace.mem.mp hb
  exact l y r hy

theorem over_in (hx : ∀ a, a ε X → a ε t.Y) {p : t.S → M → Prop} {q : M → Prop}
    (d : Df M (fun z : t.S × M => p z.1 z.2))
    (h : ∀ y, y ε X → ∀ᶠ s in t.D, p s (pi s.val y) ↔ q y) :
    ∀ᶠ s in t.D, (∀ b, b ε pi s.val X → p s b) ↔ ∀ y, y ε X → q y := by
  by_cases e : ∀ y, y ε X → q y
  · exact (t.each d (fun y hy => (h y hy).mono fun _ g => g.mpr (e y hy))).mono
      fun _ l => iff_of_true l e
  · obtain ⟨y,hy,ny⟩ := not_forall.mp e |>.imp fun _ h => not_imp.mp h
    filter_upwards [t.fine (hx _ hy),h y hy] with s g r
    exact iff_of_false (fun l => ny (r.mp (l _ (into g hy)))) e

theorem some_in (hx : ∀ a, a ε X → a ε t.Y) {p : t.S → M → Prop} {q : M → Prop}
    (d : Df M (fun z : t.S × M => p z.1 z.2))
    (h : ∀ y, y ε X → ∀ᶠ s in t.D, p s (pi s.val y) ↔ q y) :
    ∀ᶠ s in t.D, (∃ b, b ε pi s.val X ∧ p s b) ↔ ∃ y, y ε X ∧ q y := by
  have a := t.over_in hx (q := fun y => ¬q y) (p := fun s b => ¬p s b) d.not
    fun y hy => (h y hy).mono fun _ e => not_congr e
  filter_upwards [a] with s g
  simpa only [not_forall,exists_prop,not_imp,not_not] using not_congr g

theorem over_iff (hx : X ε t.Y) {p : t.S → M → Prop} {q : M → Prop}
    (d : Df M (fun z : t.S × M => p z.1 z.2))
    (h : ∀ y, y ε X → ∀ᶠ s in t.D, p s (pi s.val y) ↔ q y) :
    ∀ᶠ s in t.D, (∀ b, b ε pi s.val X → p s b) ↔ ∀ y, y ε X → q y :=
  t.over_in (fun _ g => t.trans hx g) d h

theorem some_iff (hx : X ε t.Y) {p : t.S → M → Prop} {q : M → Prop}
    (d : Df M (fun z : t.S × M => p z.1 z.2))
    (h : ∀ y, y ε X → ∀ᶠ s in t.D, p s (pi s.val y) ↔ q y) :
    ∀ᶠ s in t.D, (∃ b, b ε pi s.val X ∧ p s b) ↔ ∃ y, y ε X ∧ q y :=
  t.some_in (fun _ g => t.trans hx g) d h

theorem cover {f : t.S → M} (df : Df M f)
    (h : ∀ᶠ s in t.D, f s ε pi s.val X) :
    ∃ x, x ε X ∧ ∀ᶠ s in t.D, f s = pi s.val x := by
  obtain ⟨b,hb⟩ := t.u.press (p := fun b s => b.val ε X ∧ f s = pi s.val b.val)
    (by fun_prop) (h.mono fun s hs => by
      obtain ⟨x,hx,g,e⟩ := Trace.mem.mp hs
      exact ⟨⟨x,t.sub g⟩,g,hx,e⟩)
  exact ⟨_,hb.exists.choose_spec.1,hb.mono fun _ e => e.2⟩

theorem agree {f : t.S → M} (df : Df M f)
    (h : ∀ᶠ s in t.D, f s ε pow (pi s.val X)) :
    ∃ x, x ε pow X ∧ ∀ᶠ s in t.D, f s = pi s.val x := by
  let p (x : M) := ∀ᶠ s in t.D, pi s.val x ε f s
  have dp : Df M p := t.df (p := fun x s => pi s.val x ε f s) (by fun_prop)
  let c : M := compr (fun x : El X => p x.val)
  have dc : Df M (fun x : El X => p x.val) := dp.comp (by fun_prop : Df M (fun a : El X => a.val))
  have ch {x : M} : x ε c ↔ x ε X ∧ p x := by
    rw [show c = _ from rfl,mem_compr dc]
    exact ⟨fun ⟨a,e,g⟩ => e.symm ▸ And.intro a.property g,fun ⟨hx,hp⟩ => ⟨⟨x,hx⟩,rfl,hp⟩⟩
  have w : ∀ᶠ s in t.D, ∀ x, x ε s.val → (pi s.val x ε f s ↔ p x) := by
    refine t.diag _ (by fun_prop) fun x _ => ?_
    have d : Df M (fun s : t.S => pi s.val x ε f s) := by fun_prop
    by_cases e : p x
    · exact (show ∀ᶠ s in t.D, pi s.val x ε f s from e).mono fun _ l => iff_of_true l e
    · exact ((t.u.neg d).mpr e).mono fun _ l => iff_of_false l e
  refine ⟨c,mem_pow.mpr (fun _ hx => (ch.mp hx).1),?_⟩
  filter_upwards [h,w] with s l g
  apply set_ext
  intro b
  rw [Trace.mem]
  constructor
  · intro hb
    obtain ⟨x,hx,m,rfl⟩ := Trace.mem.mp (mem_pow.mp l _ hb)
    exact ⟨x,ch.mpr ⟨hx,(g _ m).mp hb⟩,m,rfl⟩
  · rintro ⟨x,hx,m,rfl⟩
    exact (g _ m).mpr (ch.mp hx).2

theorem power_in (hx : ∀ a, a ε pow X → a ε t.Y) : ∀ᶠ s in t.D, pi s.val (pow X) = pow (pi s.val X) := by
  have inc (s : t.S) (y : M) (h : y ε pi s.val (pow X)) : y ε pow (pi s.val X) := by
    obtain ⟨z,hz,_,rfl⟩ := Trace.mem.mp h
    refine mem_pow.mpr fun w hw => ?_
    obtain ⟨v,hv,m,rfl⟩ := Trace.mem.mp hw
    exact into m (mem_pow.mp hz _ hv)
  have d : Df M (fun s : t.S => ∀ y, y ε pow (pi s.val X) → y ε pi s.val (pow X)) := by fun_prop
  suffices hh : ∀ᶠ s in t.D, ∀ y, y ε pow (pi s.val X) → y ε pi s.val (pow X) from
    hh.mono fun s l => set_ext fun y => ⟨inc s y,l y⟩
  apply (t.decide d).mpr
  intro ew
  have : Nonempty M := ⟨X⟩
  obtain ⟨f,df,hf⟩ := choose_part d.not
    (R := fun s y => y ε pow (pi s.val X) ∧ ¬y ε pi s.val (pow X)) (by fun_prop)
    (fun s e => by simpa only [not_forall,exists_prop,not_imp] using e)
  obtain ⟨x,g,r⟩ := t.agree df (ew.mono fun s e => (hf s e).1)
  obtain ⟨s,e,m,u⟩ := (ew.and ((t.fine (hx _ g)).and r)).exists
  exact (hf s e).2 (u.symm ▸ into m g)

theorem power (hx : pow X ε t.Y) : ∀ᶠ s in t.D, pi s.val (pow X) = pow (pi s.val X) :=
  t.power_in fun _ g => t.trans hx g

end
end Puente.Sky
