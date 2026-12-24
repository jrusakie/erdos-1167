import Fragmento.Reflejada

/-! A trace bound for an arbitrary set by a single given injection.
It never quantifies over the powerset of the set of tests.
The prediction and compression then use the same assertions as in
Certificado.Compresion, Fragmento.Finita.
-/
namespace Puente
open Filter Trace
noncomputable section

namespace Sky
variable {M : Type} [SetModel M] {k : Ic M} {t : Sky k} {x y : M} {d n : ℕ}

theorem count_le (hy : incl y t.Y) (l : Ic.card x ≤ Ic.card y) :
    ∀ᶠ s in t.D, Ic.card (pick x (fun a => a ε s.val)) ≤ Ic.card (pi s.val y) := by
  obtain ⟨f,df,hf⟩ := Ic.card_le.mp l
  have a : ∀ᶠ s in t.D, ∀ b, b ε s.val → ∀ u : El x, u.val = b → (f u).val ε s.val := by
    refine t.diag _ (by fun_prop) fun b _ => ?_
    by_cases h : b ε x
    · refine (t.fine (hy _ (f ⟨b,h⟩).property)).mono fun s e u eq => ?_
      rwa [show u = ⟨b,h⟩ from Subtype.ext eq]
    · exact Eventually.of_forall fun _ u eq => (h (eq ▸ u.property)).elim
  filter_upwards [a,t.count_any y] with s h b
  refine le_trans (Ic.card_le.mpr ?_) b
  have q : Df M (fun a => a ε s.val) := by fun_prop
  let X := pick x (fun a => a ε s.val)
  let g (u : El X) : El x := ⟨u.val,((mem_pick q).mp u.property).1⟩
  have m (u : El X) : (f (g u)).val ε pick y (fun a => a ε s.val) :=
    (mem_pick q).mpr ⟨(f (g u)).property,h _ ((mem_pick q).mp u.property).2 _ rfl⟩
  exact ⟨fun u => ⟨_,m u⟩,by unfold g; fun_prop,fun u v e =>
    Subtype.ext (congrArg (fun z : El x => z.val) (hf (Subtype.ext
      (congrArg (fun z => z.val) e))))⟩

theorem Room.count (g : t.Room d) (m : Ic.card x ≤ k.tower n) (l : n ≤ d+1) :
    ∀ᶠ s in t.D, Ic.card (pick x (fun y => y ε s.val)) ≤ (t.crit s).tower n := by
  filter_upwards [count_le (g.coords_in n l) m,g.coords_eq n l,g.initial g.top] with s a b e
  rw [Ic.tower,crit,e,← b]
  exact a

end Sky

namespace Prepare.Schedule
variable {M B : Type} [SetModel M] [Cod M B] [Small M B]
  {c : Schedule M} {t : Sky c.k} {s : t.S} {i : c.J} {p q : M}
  {d : B → t.S → M → Prop} {f : t.S → M}

omit [Small M B] in
theorem Short.compress (h : Short c t)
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


variable {Z : Type} [Cod M Z] [Small M Z]

theorem Short.forecastFinite (h : Short c t)
    {n : ℕ} (lenBound : n ≤ c.depth+1) (size : Ic.mk M B ≤ c.k.tower n)
    (dd : Df M (fun z : B × t.S × M => d z.1 z.2.1 z.2.2))
    (dense : ∀ b s p, c.Valid p → ∃ q, c.Valid q ∧ incl p q ∧ d b s q) :
    ∃ f : t.S → M, Df M f ∧ ∀ᶠ s in t.D, Ready (t := t) d s (f s) := by
  have ev : ∀ᶠ s in t.D, ∃ q, Ready (t := t) d s q := by
    filter_upwards [h.master_exists,h.full.count (x := all M B) size lenBound] with s g r
    obtain ⟨i,u,v,_⟩ := g
    have dt : Fact (Df M (fun b : B => (cd b : M) ε s.val)) := ⟨by fun_prop⟩
    let T := {b : B // (cd b : M) ε s.val}
    have l (j : c.J) (e : i < j) : Ic.mk M T < j.val := by
      refine (trace_bound (B := B) s).trans_lt (r.trans_lt (Ic.tower_bound (c.inacc j) ?_ n))
      rw [← u.level]
      exact e
    have len (j : c.J) (e : i < j) : Ic.mk M (T × El (group i)) < j.val :=
      (c.inacc j).prod (l j e)
        ((Ic.mk_el _).trans_lt (group_lt e))
    obtain ⟨q,hq,a,b⟩ := v.predict len (u := fun x => x.2.val) (by fun_prop)
      (fun x => mem_group.mp x.2.property)
      (d := fun x p => d x.1.val s p)
      (dd.comp (f := fun z : (T × El (group i)) × M => (z.1.1.val,s,z.2)) (by unfold T; fun_prop))
      (fun x => dense x.1.val s)
    exact ⟨q,i,u,hq,a,fun x hx z hz => b (⟨x,hx⟩,⟨z,mem_group.mpr hz⟩)⟩
  have : Nonempty M := ⟨emp⟩
  have dr := ready_df dd
  obtain ⟨f,df,hf⟩ := choose_part (p := fun s => ∃ q, Ready (t := t) d s q)
    (Df.ex dr) dr (fun _ e => e)
  exact ⟨f,df,ev.mono hf⟩


theorem Short.finiteAction (h : Short c t) (u : incl (all M (c.Tests Z)) t.Y)
    {n : ℕ} (lenBound : n ≤ c.depth+1) (size : Ic.mk M (c.Tests Z) ≤ c.k.tower n) {z : t.S → Z} (dz : Df M z) :
    Nonempty (Action M t.D z c.Cond) := by
  have d := test_df (c := c) (t := t) dz
  obtain ⟨f,df,hf⟩ := h.forecastFinite lenBound size d (test_dense (t := t) z)
  let v (s : t.S) (p : c.Cond) := trial (t := t) f s p.val
  let go (s : t.S) (p : c.Cond) := c.pack (v s p)
  have old (p : c.Cond) := t.trans h.poset (c.mem.mpr p.property)
  have master (p : c.Cond) : ∀ᶠ s in t.D, (go s p).val = v s p ∧ c.Mimics (go s p).val p.val := by
    filter_upwards [hf,t.fine (old p)] with s e hp
    obtain ⟨a,b⟩ := Ready.master (f := f) e hp p.property
    have l : (go s p).val = v s p := pack_ok a
    exact ⟨l,by rw [l]; exact b⟩
  refine ⟨⟨go,by unfold go v trial; fun_prop,?_,fun p =>
    (master p).mono fun _ e => sim_of e.2,?_⟩⟩
  · intro p q e
    filter_upwards [master p,master q,Sky.incl_eq (old p) (old q)] with s l r a
    change incl (go s p).val (go s q).val
    rw [l.1,r.1]
    exact (incl.left _ _).join ((a.mpr e).trans (incl.right _ _))
  · intro R dr dense p
    let b : c.Tests Z := ⟨_,dr⟩
    obtain ⟨q,hq,l,g⟩ := h.compress df hf d p.property b (u _ (mem_all _))
    let q' : c.Cond := ⟨q,hq⟩
    refine ⟨q',l,?_⟩
    filter_upwards [g,master q'] with s m y
    obtain ⟨r,hr,l,a⟩ := m
    have ok : (c.pack r).val = r := pack_ok hr
    refine ⟨c.pack r,l (dense (z s)),sim_of ?_⟩
    rw [ok,y.1]
    exact a

end Prepare.Schedule
end
end Puente
