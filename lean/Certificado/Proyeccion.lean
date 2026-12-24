import Certificado.Superior

/-! The projection is onto the whole initial iteration, including the
Cohen stage at the critical ordinal. No external generic occurs here. -/
namespace Puente
open Filter Trace Prepare
noncomputable section
variable {M A : Type} [SetModel M] {k : Ic M} {t : Sky k} {x y : M}

theorem Sky.Full.send_pr (g : t.Full) (hx : x ε t.Y) (hy : y ε t.Y) :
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

namespace Prepare.Schedule
variable {c : Schedule M} {t : Sky c.k}

def group (i : c.J) : M := compr (Stays i)

theorem mem_group {i : c.J} {p : M} : p ε group i ↔ Stays i p :=
  mem_raw (by fun_prop) c.poset fun _ h => c.mem.mpr h.1

theorem decideGroup (i : c.J) {p : M} :
    p ε group i ↔ ∃ z, z ε c.L i ∧ ∃ R, R ε pow (pool (c.L i) (c.W i)) ∧
      Allowed i.val.set (c.L i) (c.W i) z R ∧ p = un z (tag i.val R) :=
  mem_group.trans stays_iff

theorem last_group (c : Schedule M) : group c.last = c.poset := by
  apply set_ext
  intro p
  rw [mem_group,c.mem]
  exact ⟨And.left,Valid.last⟩

namespace Base
variable (h : Base c t)
include h

theorem coordinates : c.W c.last ε t.Y := h.full.coords h.upper _
theorem poset : c.poset ε t.Y := h.full.subset h.book fun _ e => c.bounded (c.mem.mp e)

theorem poolTop : pool (c.L c.last) (c.W c.last) ε t.Y :=
  h.full.pool_mem h.upper c.high (h.lower _) h.coordinates

theorem form :
    ∀ᶠ s in t.D, ∀ a, a ε pi s.val c.poset ↔
      ∃ z, z ε pi s.val (c.L c.last) ∧ ∃ R, R ε pi s.val (pow (pool (c.L c.last) (c.W c.last))) ∧
        Allowed (pi s.val c.k.set) (pi s.val (c.L c.last)) (pi s.val (c.W c.last)) z R ∧
        a = un z (send R (Puente.pr (pi s.val c.k.set))) := by
  let L := c.L c.last
  let W := c.W c.last
  let B := pow (pool L W)
  let A (s : t.S) := Allowed (pi s.val c.k.set) (pi s.val L) (pi s.val W)
  have da : Df M (fun z : t.S × M × M => A z.1 z.2.1 z.2.2) := by unfold A; fun_prop
  have hl : L ε t.Y := h.lower _
  have hb : B ε t.Y := h.full.powers h.poolTop
  have left : ∀ᶠ s in t.D, ∀ a, a ε pi s.val c.poset →
      ∃ z, z ε pi s.val L ∧ ∃ R, R ε pi s.val B ∧ A s z R ∧
        a = un z (send R (Puente.pr (pi s.val c.k.set))) := by
    refine t.each (by unfold A; fun_prop) fun a ha => ?_
    obtain ⟨p,hp,R,hr,g,rfl⟩ := stays_iff.mp (c.mem.mp ha).last
    have l := t.trans hl hp
    have r := t.trans hb hr
    filter_upwards [t.fine l,t.fine r,h.full.send_pr h.upper r,
      h.full.allowed_eq h.upper c.high hl h.coordinates l r] with s q d j w
    refine ⟨_,into q hp,_,into d hr,w.mpr g,?_⟩
    rw [Sky.union_eq,tag]
    exact congrArg (un _) j
  have right : ∀ᶠ s in t.D, ∀ z, z ε pi s.val L → ∀ R, R ε pi s.val B → A s z R →
      un z (send R (Puente.pr (pi s.val c.k.set))) ε pi s.val c.poset := by
    refine t.each (by unfold A; fun_prop) fun p hp =>
      t.each (by unfold A; fun_prop) fun R hr => ?_
    have l := t.trans hl hp
    have r := t.trans hb hr
    have d := h.full.allowed_eq h.upper c.high hl h.coordinates l r
    by_cases g : Allowed c.k.set L W p R
    · have a := c.mem.mpr (atop (i := c.last) hp g).1
      filter_upwards [t.fine (t.trans h.poset a),h.full.send_pr h.upper r] with s q j _
      have u := into q a
      rw [Sky.union_eq,tag] at u
      rw [← j]
      exact u
    · exact d.mono fun _ e l => (g (e.mp l)).elim
  filter_upwards [left,right] with s u v a
  exact ⟨u _,fun ⟨z,q,R,d,g,e⟩ => e.symm ▸ v _ q _ d g⟩

theorem projected :
    ∀ᶠ s in t.D, ∃ i : c.J, i < c.last ∧ i.val = t.crit s ∧ i.val.set = pi s.val c.k.set ∧
      (∀ p, p ε c.L i ↔ p ε c.L c.last ∧ p ε s.val) ∧
      (∀ p, p ε c.L i → pi s.val p = p) ∧ pi s.val (c.L c.last) = c.L i ∧
      pi s.val (c.W c.last) = c.W i ∧ pi s.val c.poset = group i := by
  filter_upwards [h.cut,h.form,t.power (h.full.powers h.poolTop),
    h.full.pool_eq h.upper c.high (h.lower c.last) h.coordinates,
    h.full.coords_eq h.upper c.depth] with s v u d f w
  obtain ⟨i,l,e,m,b,y,a⟩ := v
  have r : pi s.val (c.W c.last) = c.W i := w.trans (congrArg (coords c.depth) m.symm)
  refine ⟨i,l,e,m,b,y,a,r,set_ext fun x => ?_⟩
  rw [u,d,f,a,r,← m,decideGroup]
  rfl

end Base
end Prepare.Schedule
end
end Puente
