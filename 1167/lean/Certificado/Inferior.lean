import Certificado.Inmoviles

/-! The collapse of the lower poset at the critical ordinal. This step
uses stationarity of no externally chosen well-order. -/
namespace Puente.Prepare.Schedule
open Filter Trace
noncomputable section
variable {M : Type} [SetModel M] {c : Schedule M} {t : Sky c.k}

structure Base (c : Schedule M) (t : Sky c.k) : Prop where
  full : t.Full
  upper : c.k.set ε t.Y
  book : c.book c.L ε t.Y

namespace Base
variable (h : Base c t)
include h

theorem lower (i : c.J) : c.L i ε t.Y :=
  h.full.subset h.book (fun _ e => c.bounded (low_valid e))

theorem window (x : M) : c.window x ε t.Y := by
  refine h.full.subset h.book fun p hp => mem_pow.mpr fun a ha => ?_
  obtain ⟨j,_,e⟩ := in_window.mp hp _ ha
  exact mem_sUn.mpr ⟨_,(mem_img (by fun_prop : Df M (c.alphabet c.L))).mpr ⟨j,rfl⟩,e⟩

theorem prior_fixed (j : c.J) (l : j < c.last) : t.Fixed j.val.set := by
  have g : j.val.set ε c.k.set := l
  exact ⟨t.trans h.upper g,(Ic.card_set _).trans_lt l,
    fun _ e => Sky.fixed_ord (c.k.on.1 _ g _ e) h.upper⟩

theorem stable (i : c.J) : ∀ p, p ε c.L i → t.Fix p := by
  refine (IWO.wo (M := M) (α := c.J)).ind (p := fun j => ∀ p, p ε c.L j → t.Fix p)
    (by fun_prop) ?_ i
  intro j ih p hp
  obtain ⟨r,g⟩ := c.lower.mp hp
  refine Sky.fix_of (t.trans (h.lower j) hp) (g.trans_le (c.upper j)) ?_
  intro a ha
  obtain ⟨d,l,e⟩ := c.letter r ha
  obtain ⟨u,v,rfl⟩ := mem_tag.mp e
  have lt := lt_of_lt_of_le l (c.upper j)
  have f : t.Fixed (c.L d) := ⟨h.lower _,(c.lower_size d).trans_lt lt,ih d l⟩
  have m := h.prior_fixed d lt
  have w : t.Fixed (c.W d) := m.coords h.full c.high _
  have pl := f.pool h.full w c.high h.upper
  unfold Sky.Fix
  filter_upwards [h.full.code m.mem (t.trans pl.mem v),
    show ∀ᶠ s in t.D, pi s.val d.val.set = d.val.set from m.fix,
    show ∀ᶠ s in t.D, pi s.val u = u from pl.point _ v] with s l a b
  rw [l,a,b]

theorem fixed :
    ∀ᶠ s in t.D, ∀ p, p ε s.val → p ε c.L c.last → pi s.val p = p := by
  refine t.diag _ (by fun_prop) fun p _ => ?_
  by_cases e : p ε c.L c.last
  · exact (show ∀ᶠ s in t.D, pi s.val p = p from h.stable _ _ e).mono fun _ g _ => g
  · exact Eventually.of_forall fun _ g => (e g).elim

theorem contains :
    ∀ᶠ s in t.D, ∀ x, x ε s.val → x ε c.k.set → incl (c.window x) s.val := by
  refine t.diag _ (by fun_prop) fun x _ => ?_
  by_cases e : x ε c.k.set
  · exact (Sky.whole (h.window x) (window_lt (i := c.last) e)).mono fun _ g _ => g
  · exact Eventually.of_forall fun _ g => (e g).elim

theorem reflects :
    ∀ᶠ s in t.D, ∀ p, p ε s.val → p ε c.L c.last →
      ∃ x, x ε s.val ∧ x ε c.k.set ∧ p ε c.window x := by
  refine t.diag _ (by fun_prop) fun p _ => ?_
  by_cases e : p ε c.L c.last
  · obtain ⟨x,hx,w⟩ := each_window e
    exact (t.fine (t.trans h.upper hx)).mono fun _ g _ => ⟨x,g,hx,w⟩
  · exact Eventually.of_forall fun _ g => (e g).elim

theorem cut :
    ∀ᶠ s in t.D, ∃ i : c.J, i < c.last ∧ i.val = t.crit s ∧ i.val.set = pi s.val c.k.set ∧
      (∀ p, p ε c.L i ↔ p ε c.L c.last ∧ p ε s.val) ∧
      (∀ p, p ε c.L i → pi s.val p = p) ∧ pi s.val (c.L c.last) = c.L i := by
  filter_upwards [h.full.inacc h.upper c.high,h.full.segment h.upper c.high.inf,
    h.full.tail h.upper c.lt,h.contains,h.reflects,h.fixed] with s hi st lo m g f
  let i : c.J := ⟨t.crit s,lo,st.1.le,hi⟩
  have eq (p : M) : p ε c.L i ↔ p ε c.L c.last ∧ p ε s.val := by
    constructor
    · intro e
      obtain ⟨x,l,w⟩ := each_window e
      have u := c.k.on.1 _ (show i.val.set ε c.k.set from st.1) _ l
      exact ⟨prior e (c.upper _),m _ ((st.2.2 _ u).mpr l) u _ w⟩
    · rintro ⟨e,z⟩
      obtain ⟨x,hx,l,w⟩ := g _ z e
      exact window_low (low_valid e) w ((st.2.2 _ l).mp hx)
  refine ⟨i,st.1,rfl,st.2.1,eq,fun p a => f _ ((eq p).mp a).2 ((eq p).mp a).1,?_⟩
  apply set_ext
  intro p
  rw [Trace.mem,eq]
  constructor
  · rintro ⟨u,hu,l,rfl⟩
    rw [f _ l hu]
    exact ⟨hu,l⟩
  · rintro ⟨a,b⟩
    exact ⟨p,a,b,(f _ b a).symm⟩

end Base
end
end Puente.Prepare.Schedule
