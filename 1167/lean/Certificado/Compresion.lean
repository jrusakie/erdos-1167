import Certificado.Pronostico

/-!
A varying extension in the critical initial order can be brought down
to one condition, stronger than the original condition in the ground order.
-/
namespace Puente.Prepare.Schedule
open Filter Trace
noncomputable section

variable {M B : Type} [SetModel M] [Cod M B] [Small M B]
  {c : Schedule M} {t : Sky c.k} {s : t.S} {i : c.J} {p q : M}
  {d : B → t.S → M → Prop} {f : t.S → M}

def trial (f : t.S → M) (s : t.S) (p : M) := un (f s) (pi s.val p)

omit [Small M B] in
theorem Ready.master (h : Ready (t := t) d s (f s)) (a : p ε s.val) (e : c.Valid p) :
    c.Valid (trial (t := t) f s p) ∧ c.Mimics (trial (t := t) f s p) p := by
  obtain ⟨i,u,v,l,_⟩ := h
  exact ⟨v.glue (u.hit a e),(u.sim a e).mono
    ((l.trans (incl.left _ _)).join (incl.right _ _))⟩

omit [Small M B] in
theorem Base.compress (h : Base c t)
    (df : Df M f) (ev : ∀ᶠ s in t.D, Ready (t := t) d s (f s))
    (dd : Df M (fun z : B × t.S × M => d z.1 z.2.1 z.2.2))
    (hp : c.Valid p) (b : B) (hb : (cd b : M) ε t.Y) :
    ∃ q, c.Valid q ∧ incl p q ∧
      ∀ᶠ s in t.D, ∃ r, c.Valid r ∧ d b s r ∧ c.Mimics (trial (t := t) f s q) r := by
  let R (s : t.S) (u : M) := u ε pi s.val c.poset ∧ incl (pi s.val p) u ∧
    ∃ r, c.Valid r ∧ d b s r ∧ c.Mimics (un (f s) u) r
  have db : Df M (fun z : t.S × M => d b z.1 z.2) :=
    dd.comp (f := fun z : t.S × M => (b,z.1,z.2)) (by fun_prop)
  have dr : Df M (fun z : t.S × M => R z.1 z.2) := by unfold R; fun_prop
  have pY := t.trans h.poset (c.mem.mpr hp)
  have ex : ∀ᶠ s in t.D, ∃ u, R s u := by
    filter_upwards [ev,t.fine pY,t.fine hb] with s l a m
    obtain ⟨i,w,_,_,e⟩ := l
    obtain ⟨v,hv,g,r⟩ := e b m _ (w.hit a hp)
    exact ⟨v,by rw [w.onto]; exact mem_group.mpr hv,g,r⟩
  have : Nonempty M := ⟨p⟩
  obtain ⟨u,du,hg⟩ := choose_part (p := fun s => ∃ u, R s u) (Df.ex dr) dr (fun _ x => x)
  have r := ex.mono hg
  obtain ⟨q,hq,e⟩ := t.cover du (r.mono fun _ a => a.1)
  have l := Sky.incl_eq pY (t.trans h.poset hq)
  obtain ⟨s,a,i,y⟩ := (r.and (e.and l)).exists
  have v := a.2.1
  rw [i] at v
  refine ⟨q,c.mem.mp hq,y.mp v,?_⟩
  filter_upwards [r,e] with s w h'
  rw [h'] at w
  exact w.2.2

end
end Puente.Prepare.Schedule
