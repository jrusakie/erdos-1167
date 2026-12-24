import Fragmento.Partitura

/-!
Bounded variant of the projection. The only extra premises at the
guard are the ground row bounds. The projected group, simultaneous
master and validity assertions are the original ones. Adapted from
Certificado.Inferior, Proyeccion, Sincronia and Maestra.
-/
namespace Puente.Prepare.Schedule
open Filter Trace
noncomputable section
variable {M : Type} [SetModel M] {c : Schedule M} {t : Sky c.k}
namespace Short
variable (h : Short c t)
include h

theorem window (x : M) (hx : x ε c.k.set) : c.window x ε t.Y := by
  refine h.full.H.close h.full.inf ?_ ((window_lt (i := c.last) hx).le.trans (c.k.tower_ge _))
  intro p hp
  refine h.book _ (mem_pow.mpr ?_)
  intro a ha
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
  have w : t.Fixed (c.W d) := h.full.fix_coords m c.high _
  have pl := h.full.fix_pool f w c.high h.upper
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
  · exact (Sky.whole (h.window x e) (window_lt (i := c.last) e)).mono fun _ g _ => g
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
  have hb : incl B t.Y := h.powTop
  have left : ∀ᶠ s in t.D, ∀ a, a ε pi s.val c.poset →
      ∃ z, z ε pi s.val L ∧ ∃ R, R ε pi s.val B ∧ A s z R ∧
        a = un z (send R (Puente.pr (pi s.val c.k.set))) := by
    refine t.each (by unfold A; fun_prop) fun a ha => ?_
    obtain ⟨p,hp,R,hr,g,rfl⟩ := stays_iff.mp (c.mem.mp ha).last
    have l := t.trans hl hp
    have r := hb _ hr
    filter_upwards [t.fine l,t.fine r,h.full.send_pr h.upper r,
      h.full.allowed_eq h.positive h.upper c.high hl h.coordinates l r (c.lower_size _) le_rfl] with s q d j w
    refine ⟨_,into q hp,_,into d hr,w.mpr g,?_⟩
    rw [Sky.union_eq,tag]
    exact congrArg (un _) j
  have right : ∀ᶠ s in t.D, ∀ z, z ε pi s.val L → ∀ R, R ε pi s.val B → A s z R →
      un z (send R (Puente.pr (pi s.val c.k.set))) ε pi s.val c.poset := by
    refine t.each (by unfold A; fun_prop) fun p hp =>
      t.each (by unfold A; fun_prop) fun R hr => ?_
    have l := t.trans hl hp
    have r := hb _ hr
    have d := h.full.allowed_eq h.positive h.upper c.high hl h.coordinates l r (c.lower_size _) le_rfl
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
  filter_upwards [h.cut,h.form,t.power_in h.powTop,
    h.full.pool_eq h.upper c.high (h.lower c.last) h.coordinates,
    h.full.coords_eq c.depth (by omega)] with s v u d f w
  obtain ⟨i,l,e,m,b,y,a⟩ := v
  have r : pi s.val (c.W c.last) = c.W i := w.trans (congrArg (coords c.depth) m.symm)
  refine ⟨i,l,e,m,b,y,a,r,set_ext fun x => ?_⟩
  rw [u,d,f,a,r,← m,decideGroup]
  rfl

theorem row_mem {p : M} (g : c.Valid p) : row p c.k ε t.Y :=
  h.full.subset h.poolTop (g.pass c.last).2.1

theorem split :
    ∀ᶠ s in t.D, ∀ p, p ε s.val → c.Valid p →
      pre p c.k ε s.val ∧ pi s.val p =
        un (pre p c.k) (send (pi s.val (row p c.k)) (pr (pi s.val c.k.set))) := by
  refine t.diag _ (by fun_prop) fun p _ => ?_
  by_cases e : c.Valid p
  · have l := e.below c.last
    filter_upwards [t.fine (t.trans (h.lower _) l),h.full.send_pr h.upper (h.row_mem e),
      show ∀ᶠ s in t.D, pi s.val (pre p c.k) = pre p c.k from h.stable _ _ l]
      with s m w y _
    refine ⟨m,?_⟩
    have d : p = un (pre p c.k) (tag c.k (row p c.k)) := e.last.split
    calc
      _ = pi s.val (un (pre p c.k) (tag c.k (row p c.k))) := congrArg _ d
      _ = _ := by rw [Sky.union_eq,y,tag,w]
  · exact Eventually.of_forall fun _ g => (e g).elim

theorem pairs :
    ∀ᶠ s in t.D, ∀ p, p ε s.val → ∀ q, q ε s.val → ∀ z, z ε s.val →
      c.Valid p → c.Valid q →
      Allowed (pi s.val c.k.set) (pi s.val (c.L c.last)) (pi s.val (c.W c.last))
        (pi s.val z) (un (pi s.val (row p c.k)) (pi s.val (row q c.k))) →
      Allowed c.k.set (c.L c.last) (c.W c.last) z (c.Tops p q) := by
  refine t.diag₃ _ (by fun_prop) fun p _ q _ z hz => ?_
  by_cases e : c.Valid p ∧ c.Valid q
  · have u := h.full.join (h.row_mem e.1) (h.row_mem e.2)
    filter_upwards [h.full.allowed_eq h.positive h.upper c.high (h.lower c.last) h.coordinates hz u (c.lower_size c.last) le_rfl]
      with s l _ _
    rw [Sky.union_eq] at l
    exact l.mp
  · exact Eventually.of_forall fun _ a b => (e ⟨a,b⟩).elim

theorem sync : ∀ᶠ s in t.D, ∃ i : c.J, Sync (t := t) s i := by
  filter_upwards [h.projected,h.split,h.pairs] with s r l w
  obtain ⟨i,u,v,e,b,y,f,d,g⟩ := r
  refine ⟨i,u,v,b,y,g,fun p a hp => ?_,fun p a hp q m hq z hz h' => ?_⟩
  · obtain ⟨h₁,h₂⟩ := l _ a hp
    rw [← e] at h₂
    exact ⟨(b _).mpr ⟨hp.below c.last,h₁⟩,h₂⟩
  · apply w p a q m z ((b z).mp hz).2 hp hq
    rwa [← e,f,d,y z hz]


end Short

theorem Short.master_exists (h : Short c t) :
    ∀ᶠ s in t.D, ∃ i : c.J, Sync (t := t) s i ∧ Above i (c.crown s.val) ∧
      ∀ p, p ε s.val → c.Valid p → c.Mimics (un (c.crown s.val) (pi s.val p)) p := by
  filter_upwards [h.sync,t.u.small] with s l m
  obtain ⟨i,u⟩ := l
  rw [Extract.size] at m
  exact ⟨i,u,u.above m,fun _ => u.sim⟩

end
end Puente.Prepare.Schedule
