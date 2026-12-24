import Fragmento.Soportes

/-! Specialization to finite-power bounds of the forecast and action
in Certificado.Pronostico and Certificado.Accion. The new input is
Sky.Full.count, so no support containing the entire beth-omega heap
is needed. The name space and the forcing action are unchanged. -/
namespace Puente.Prepare.Schedule
open Filter Trace
noncomputable section
variable {M B Z : Type} [SetModel M] [Cod M B] [Small M B] [Cod M Z] [Small M Z]
  {c : Schedule M} {t : Sky c.k} {d : B → t.S → M → Prop}

theorem Base.forecastFinite (h : Base c t) (hb : all M B ε t.Y)
    {n : ℕ} (size : Ic.mk M B ≤ c.k.tower n)
    (dd : Df M (fun z : B × t.S × M => d z.1 z.2.1 z.2.2))
    (dense : ∀ b s p, c.Valid p → ∃ q, c.Valid q ∧ incl p q ∧ d b s q) :
    ∃ f : t.S → M, Df M f ∧ ∀ᶠ s in t.D, Ready (t := t) d s (f s) := by
  have ev : ∀ᶠ s in t.D, ∃ q, Ready (t := t) d s q := by
    filter_upwards [h.master_exists,h.full.count h.upper hb size] with s g r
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


theorem Base.finiteAction (h : Base c t) (u : all M (c.Tests Z) ε t.Y) 
    {n : ℕ} (size : Ic.mk M (c.Tests Z) ≤ c.k.tower n) {z : t.S → Z} (dz : Df M z) :
    Nonempty (Action M t.D z c.Cond) := by
  have d := test_df (c := c) (t := t) dz
  obtain ⟨f,df,hf⟩ := h.forecastFinite u size d (test_dense (t := t) z)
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
    obtain ⟨q,hq,l,g⟩ := h.compress df hf d p.property b (t.trans u (mem_all _))
    let q' : c.Cond := ⟨q,hq⟩
    refine ⟨q',l,?_⟩
    filter_upwards [g,master q'] with s m y
    obtain ⟨r,hr,l,a⟩ := m
    have ok : (c.pack r).val = r := pack_ok hr
    refine ⟨c.pack r,l (dense (z s)),sim_of ?_⟩
    rw [ok,y.1]
    exact a
end
end Puente.Prepare.Schedule
