import Certificado.Beth

/-! Simultaneous prediction for a prescribed ground repertoire of
dense tests. Its size, not the size of the whole seed, enters the fusion. -/
namespace Puente.Prepare.Schedule
open Filter Trace
noncomputable section

variable {M A B : Type} [SetModel M] [Cod M A] [Cod M B] [Small M B]
  {c : Schedule M} {t : Sky c.k} {s : t.S} {i : c.J}

@[fun_prop] theorem group_df {f : A → c.J} (d : Df M f) : Df M (fun a => group (f a)) :=
  Df.raw (p := fun a => Stays (f a)) (by fun_prop) (fun _ => c.poset) fun _ _ h => c.mem.mpr h.1


def Ready (d : B → t.S → M → Prop) (s : t.S) (q : M) :=
  ∃ i : c.J, Sync (t := t) s i ∧ Above i q ∧ incl (c.crown s.val) q ∧
    ∀ b : B, (cd b : M) ε s.val → ∀ u, Stays i u → Captures i q u (d b s)

omit [Small M B] in
@[fun_prop] theorem sync_df {f : A → t.S} {g : A → c.J} (df : Df M f) (dg : Df M g) :
    Df M (fun a => Sync (t := t) (f a) (g a)) := by
  have eq (s : t.S) (i : c.J) : Sync (t := t) s i ↔
      i < c.last ∧ i.val = t.crit s ∧
      (∀ p, p ε c.L i ↔ p ε c.L c.last ∧ p ε s.val) ∧
      (∀ p, p ε c.L i → pi s.val p = p) ∧ pi s.val c.poset = group i ∧
      (∀ p, p ε s.val → c.Valid p →
        pre p c.k ε c.L i ∧ pi s.val p = un (pre p c.k) (tag i.val (pi s.val (row p c.k)))) ∧
      (∀ p, p ε s.val → c.Valid p → ∀ q, q ε s.val → c.Valid q → ∀ z, z ε c.L i →
        Allowed i.val.set (c.L i) (c.W i) z (un (pi s.val (row p c.k)) (pi s.val (row q c.k))) →
        Allowed c.k.set (c.L c.last) (c.W c.last) z (c.Tops p q)) :=
    ⟨fun h => ⟨h.early,h.level,h.lower,h.fixed,h.onto,h.split,h.good⟩,
      fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩
  simp only [eq]
  fun_prop

variable {d : B → t.S → M → Prop}
omit [Small M B] in
theorem ready_df (dd : Df M (fun z : B × t.S × M => d z.1 z.2.1 z.2.2)) :
    Df M (fun z : t.S × M => Ready (t := t) d z.1 z.2) := by
  unfold Ready Captures
  fun_prop

theorem trace_bound (s : t.S) [d : Fact (Df M (fun b : B => (cd b : M) ε s.val))] :
    Ic.mk M {b : B // (cd b : M) ε s.val} ≤ Ic.card (pick (all M B) (fun z => z ε s.val)) := by
  rw [← Ic.mk_el,Ic.mk_le]
  exact ⟨fun b => ⟨cd b.val,(mem_pick (by fun_prop)).mpr ⟨mem_all _,b.property⟩⟩,
    by fun_prop,fun _ _ e => Subtype.ext (cd_inj.mp (congrArg
      (fun z : El (pick (all M B) (fun z => z ε s.val)) => z.val) e))⟩

theorem Base.forecast (h : Base c t) (hb : all M B ε t.Y)
    (a : c.k.heap ε t.Y) {n : ℕ} (size : Ic.mk M B ≤ c.k.beth.tower n)
    (dd : Df M (fun z : B × t.S × M => d z.1 z.2.1 z.2.2))
    (dense : ∀ b s p, c.Valid p → ∃ q, c.Valid q ∧ incl p q ∧ d b s q) :
    ∃ f : t.S → M, Df M f ∧ ∀ᶠ s in t.D, Ready (t := t) d s (f s) := by
  have ev : ∀ᶠ s in t.D, ∃ q, Ready (t := t) d s q := by
    filter_upwards [h.master_exists,h.full.heap_count a hb size] with s g r
    obtain ⟨i,u,v,_⟩ := g
    have dt : Fact (Df M (fun b : B => (cd b : M) ε s.val)) := ⟨by fun_prop⟩
    let T := {b : B // (cd b : M) ε s.val}
    have l (j : c.J) (e : i < j) : Ic.mk M T < j.val := by
      refine (trace_bound (B := B) s).trans_lt (r _ (c.inacc j) ?_)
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

end
end Puente.Prepare.Schedule
