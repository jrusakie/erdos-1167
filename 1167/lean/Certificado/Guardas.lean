import Certificado.Amalgama

/-!
Mask a single term by a lower condition. The guard strengthens
the test at which an assignment becomes available.
-/
namespace Puente.Prepare
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A]
  {L W t u q r x y : M} {b : Prop}

def guard (L W u t : M) : M :=
  pick (rectangle L (rectangle W (all M Prop))) fun z =>
    ∃ r, r ε L ∧ incl u r ∧ ∃ x, x ε W ∧ ∃ b : Prop,
      fires L t r x b ∧ z = pr r (pr x (cd b))

@[fun_prop] theorem guard_df {l w u t : A → M} (dl : Df M l) (dw : Df M w)
    (du : Df M u) (dt : Df M t) :
    Df M (fun a => guard (l a) (w a) (u a) (t a)) := by unfold guard; fun_prop

theorem mem_guard : y ε guard L W u t ↔
    y ε rectangle L (rectangle W (all M Prop)) ∧ ∃ r, r ε L ∧ incl u r ∧
      ∃ x, x ε W ∧ ∃ b : Prop, fires L t r x b ∧ y = pr r (pr x (cd b)) := mem_pick (by fun_prop)

theorem guard_pool (m : t ε pool L W) : guard L W u t ε pool L W := by
  refine mem_pool.mpr ⟨fun _ e => (mem_guard.mp e).1,budget.mpr ?_⟩
  let R (a : El (guard L W u t)) (z : El L × El t) :=
    ∃ p v, z.2.val = pr p v ∧ a.val = pr z.1.val v
  obtain ⟨f,df,h⟩ := choice (M := M) (R := R) (by unfold R; fun_prop) (by
    intro a
    obtain ⟨_,r,hr,_,x,_,b,⟨p,_,_,hp⟩,e⟩ := mem_guard.mp a.property
    exact ⟨(⟨r,hr⟩,⟨_,hp⟩),p,_,rfl,e⟩)
  have i : Ic.omega M ≤ max (Ic.omega M) (Ic.card L) := le_max_left _ _
  have g := Ic.pair_le i ((Ic.mk_el L).trans_le (le_max_right _ _))
    ((Ic.mk_el t).trans_le (budget.mp (mem_pool.mp m).2))
  refine (Ic.mk_el _).symm.trans_le ((Ic.mk_le.mpr
    (show Emb M (El (guard L W u t)) (El L × El t) from ⟨f,df,?_⟩)).trans g)
  intro a b l
  obtain ⟨_,_,p,r⟩ := h a
  obtain ⟨_,_,q,v⟩ := h b
  rw [l] at p r
  exact Subtype.ext (r.trans (by rw [(pr_inj.mp (p.symm.trans q)).2,v]))

theorem guard_iff (hr : r ε L) (hx : x ε W) :
    fires L (guard L W u t) r x b ↔ incl u r ∧ fires L t r x b := by
  constructor
  · rintro ⟨p,hp,e,a⟩
    obtain ⟨_,q,_,h,y,_,d,g,v⟩ := mem_guard.mp a
    obtain ⟨rfl,w⟩ := pr_inj.mp v
    obtain ⟨rfl,j⟩ := pr_inj.mp w
    rw [cd_inj.mp j]
    exact ⟨h.trans e,g.mono e⟩
  · rintro ⟨h,l⟩
    exact ⟨r,hr,incl.refl _,mem_guard.mpr ⟨pr_mem hr (pr_mem hx (mem_all b)),
      r,hr,h,x,hx,b,l,rfl⟩⟩

namespace Schedule
variable {c : Schedule M} {p a : M} {i j : c.J}

def Emits (c : Schedule M) (p : M) (j : c.J) (r x : M) (b : Prop) : Prop :=
  ∃ t, t ε row p j.val ∧ fires (c.L j) t r x b

@[fun_prop] theorem emits_df {p r x : A → M} {j : A → c.J} {b : A → Prop}
    (dp : Df M p) (dj : Df M j) (dr : Df M r) (dx : Df M x) (db : Df M b) :
    Df M (fun a => c.Emits (p a) (j a) (r a) (x a) (b a)) := by unfold Emits; fun_prop

theorem Emits.mono (h : c.Emits p j r x b) (e : incl p q) (l : incl r a) : c.Emits q j a x b := by
  obtain ⟨t,ht,m⟩ := h
  exact ⟨_,row_mono e _ _ ht,m.mono l⟩

def Mimics (c : Schedule M) (p q : M) : Prop :=
  ∀ j : c.J, ∀ r, r ε c.L j → incl (pre p j.val) r → incl (pre q j.val) r →
    ∀ x, x ε c.W j → ∀ b, c.Emits q j r x b → c.Emits p j r x b

@[fun_prop] theorem mimics_df {p q : A → M} (dp : Df M p) (dq : Df M q) :
    Df M (fun a => c.Mimics (p a) (q a)) := by unfold Mimics; fun_prop

theorem Mimics.mono (h : c.Mimics p q) (e : incl p a) : c.Mimics a q :=
  fun _ _ hr l m _ hx _ g =>
    (h _ _ hr ((pre_mono e _).trans l) m _ hx _ g).mono e (incl.refl _)

theorem Valid.agree (hp : c.Valid p) (hr : r ε c.L j) (l : incl (pre p j.val) r)
    (hx : x ε c.W j) {d : Prop} (e : c.Emits p j r x b) (f : c.Emits p j r x d) : b = d := by
  obtain ⟨t,ht,w⟩ := e
  obtain ⟨u,hu,g⟩ := f
  exact (hp.check j _ hr l _ ht _ hu _ hx _ hx _ _ w g).2 rfl

theorem Mimics.union (h : c.Mimics p q) (hp : c.Valid p) (hq : c.Valid q) : c.Valid (un p q) := by
  refine hp.union_of hq fun j r hr l => ?_
  have a := (pre_mono (incl.left _ _) _).trans l
  have b := (pre_mono (incl.right _ _) _).trans l
  have m (t x : M) (g : t ε row (un p q) j.val) (hx : x ε c.W j) (v : Prop)
      (w : fires (c.L j) t r x v) : c.Emits p j r x v := by
    rw [row_un,mem_un] at g
    exact g.elim (fun p => ⟨_,p,w⟩) fun q => h j r hr a b _ hx _ ⟨_,q,w⟩
  intro t ht u hu x hx y hy d v hd hv
  constructor
  · rintro rfl
    rw [row_un,mem_un] at ht
    rcases ht with e|e
    · exact (hp.check j _ hr a _ e _ e _ hx _ hy _ _ hd hv).1 rfl
    · exact (hq.check j _ hr b _ e _ e _ hx _ hy _ _ hd hv).1 rfl
  · rintro rfl
    exact hp.agree hr a hx (m _ _ ht hx _ hd) (m _ _ hu hy _ hv)

theorem Mimics.compatible (h : c.Mimics p q) (hp : c.Valid p) (hq : c.Valid q) :
    ∀ a, c.Valid a → incl p a → ∃ d, c.Valid d ∧ incl a d ∧ incl q d :=
  fun a ha e => ⟨_,(h.mono e).union ha hq,incl.left _ _,incl.right _ _⟩

end Schedule
end
end Puente.Prepare
