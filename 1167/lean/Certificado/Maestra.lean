import Certificado.Sincronia

/-!
Ground master conditions. Each upper row is masked by its entire
projection. The pair check fixes the lower prefix of the test condition
before reflecting a possible conflict.
-/
namespace Puente.Prepare.Schedule
open Filter Trace
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {c : Schedule M} {t : Sky c.k}
  {i : c.J} {s : t.S} {p q r x y : M}

theorem Sync.hit (h : Sync (t := t) s i) (hp : p ε s.val) (v : c.Valid p) :
    Stays i (pi s.val p) :=
  mem_group.mp (by rw [← h.onto]; exact into hp (c.mem.mpr v))

theorem Sync.rows (h : Sync (t := t) s i) (hp : p ε s.val) (v : c.Valid p) :
    row (pi s.val p) i.val = pi s.val (row p c.k) := by
  obtain ⟨a,b⟩ := h.split _ hp v
  rw [b,take_row a]

theorem Sync.test (h : Sync (t := t) s i) (hp : p ε s.val) (v : c.Valid p)
    (hq : q ε s.val) (w : c.Valid q) (e : r ε c.L c.last)
    (a : incl (pi s.val p) r) (b : incl (pi s.val q) r) :
    Coherent (c.L c.last) (c.W c.last) (pre r i.val) (c.Tops p q) := by
  have g := low_valid e
  apply (h.good _ hp v _ hq w _ (g.below i) _).2.2
  rw [← h.rows hp v,← h.rows hq w]
  exact (g.pass i).2.mono (incl.refl _) ((row_mono a _).join (row_mono b _))

def masked (c : Schedule M) (S p : M) :=
  send (row p c.k) (guard (c.L c.last) (c.W c.last) (pi S p))

@[fun_prop] theorem masked_df {S p : A → M} (ds : Df M S) (dp : Df M p) :
    Df M (fun a => c.masked (S a) (p a)) := by unfold masked; fun_prop

def master (c : Schedule M) (S : M) : M :=
  sUn (send (pick S c.Valid) (c.masked S))

@[fun_prop] theorem master_df {S : A → M} (ds : Df M S) : Df M (fun a => c.master (S a)) := by
  unfold master
  fun_prop

theorem mem_masked {S : M} : x ε c.masked S p ↔
    ∃ z, z ε row p c.k ∧ x = guard (c.L c.last) (c.W c.last) (pi S p) z :=
  mem_send (by fun_prop)

theorem mem_master {S : M} : x ε c.master S ↔
    ∃ p, p ε S ∧ c.Valid p ∧ x ε c.masked S p := by
  rw [master,mem_sUn]
  have dp : Df M c.Valid := by fun_prop
  have dm : Df M (c.masked S) := by fun_prop
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨p,hp,rfl⟩ := (mem_send dm).mp ha
    exact ⟨_,(mem_pick dp).mp hp |>.1,(mem_pick dp).mp hp |>.2,e⟩
  · rintro ⟨p,g,v,l⟩
    exact ⟨_,(mem_send dm).mpr ⟨_,(mem_pick dp).mpr ⟨g,v⟩,rfl⟩,l⟩

theorem master_small {S : M} (sm : Ic.card S < c.k) : Ic.card (c.master S) < c.k := by
  refine Ic.covered_lt c.high (p := fun p : El S => c.Valid p.val) (by fun_prop)
    (f := fun p => c.masked S p.val) (by fun_prop) ?_ ?_ ?_
  · exact (num_le (by fun_prop)).trans_lt ((Ic.mk_el _).trans_lt sm)
  · intro p v
    exact (Ic.card_send (by fun_prop)).trans_lt (v.width c.last)
  · intro x hx
    obtain ⟨p,hp,v,e⟩ := mem_master.mp hx
    exact ⟨⟨p,hp⟩,v,e⟩

theorem Sync.allowed (h : Sync (t := t) s i) (sm : Ic.card s.val < c.k) :
    Allowed c.k.set (c.L c.last) (c.W c.last) emp (c.master s.val) := by
  refine ⟨?_,(master_small sm).trans_eq (Ic.card_set _).symm,?_⟩
  · intro x hx
    obtain ⟨p,_,v,e⟩ := mem_master.mp hx
    obtain ⟨z,m,rfl⟩ := mem_masked.mp e
    exact guard_pool ((v.pass c.last).2.1 _ m)
  · intro r hr _ a ha b hb x hx y hy d f u v
    obtain ⟨p,hp,vp,m⟩ := mem_master.mp ha
    obtain ⟨q,hq,vq,n⟩ := mem_master.mp hb
    obtain ⟨w,hw,rfl⟩ := mem_masked.mp m
    obtain ⟨z,hz,rfl⟩ := mem_masked.mp n
    obtain ⟨e,g⟩ := (guard_iff hr hx).mp u
    obtain ⟨l,j⟩ := (guard_iff hr hy).mp v
    have d' := h.test hp vp hq vq hr e l _ hr (pre_sub _ _)
    have m' : w ε c.Tops p q := mem_un.mpr (.inl hw)
    have n' : z ε c.Tops p q := mem_un.mpr (.inr hz)
    constructor
    · intro eq
      rw [← eq] at v
      exact (d' _ m' _ m' _ hx _ hy _ _ g ((guard_iff hr hy).mp v).2).1 rfl
    · exact (d' _ m' _ n' _ hx _ hy _ _ g j).2

def crown (c : Schedule M) (S : M) := tag c.k (c.master S)

@[fun_prop] theorem crown_df {S : A → M} (ds : Df M S) : Df M (fun a => c.crown (S a)) := by
  unfold crown
  fun_prop

theorem Sync.above (h : Sync (t := t) s i) (sm : Ic.card s.val < c.k) :
    Above i (c.crown s.val) := by
  have l := c.vacant.below c.last
  have m : pre emp c.last.val = emp := (pre_sub _ _).antisymm (incl.empty _)
  rw [m] at l
  have g := (atop (i := c.last) l (h.allowed sm)).1
  rw [empty_un] at g
  exact ⟨g,pre_tag _ (Ic.succ_le.mpr h.early)⟩

theorem Sync.sim (h : Sync (t := t) s i) (hp : p ε s.val) (v : c.Valid p) :
    c.Mimics (un (c.crown s.val) (pi s.val p)) p := by
  refine mimics_of fun j z hz => ?_
  rcases (c.upper j).eq_or_lt with rfl|e
  · refine .inr ⟨pi s.val p,?_,mem_row.mpr (mem_un.mpr (.inl (pr_tag.mpr
      ⟨rfl,mem_master.mpr ⟨p,hp,v,mem_masked.mpr ⟨_,hz,rfl⟩⟩⟩)))⟩
    have l := h.hit hp v
    intro x hx
    obtain ⟨j,w,rfl⟩ := l.1.shape hx
    exact pr_pre.mpr ⟨mem_un.mpr (.inr hx),(l.index hx).trans_lt h.early⟩
  · apply Or.inl
    have u := (h.split p hp v).2
    refine mem_row.mpr (mem_un.mpr (.inr ?_))
    rw [u]
    exact mem_un.mpr (.inl (pr_pre.mpr ⟨mem_row.mp hz,e⟩))

theorem Base.master_exists (h : Base c t) :
    ∀ᶠ s in t.D, ∃ i : c.J, Sync (t := t) s i ∧ Above i (c.crown s.val) ∧
      ∀ p, p ε s.val → c.Valid p → c.Mimics (un (c.crown s.val) (pi s.val p)) p := by
  filter_upwards [h.sync,t.u.small] with s l m
  obtain ⟨i,u⟩ := l
  rw [Extract.size] at m
  exact ⟨i,u,u.above m,fun _ => u.sim⟩

end
end Puente.Prepare.Schedule
