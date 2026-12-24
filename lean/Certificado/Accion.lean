import Certificado.Elevador

/-! No assumption of indestructibility enters the construction of
the action. The index set Z and the test names are fixed in the ground. -/
namespace Puente.Prepare.Schedule
open Filter Trace
noncomputable section

variable {M Z : Type} [SetModel M] [Cod M Z] [Small M Z]
  {c : Schedule M} {t : Sky c.k}

theorem Base.action (h : Base c t) (u : all M (c.Tests Z) ε t.Y) (a : c.k.heap ε t.Y)
    {n : ℕ} (size : Ic.mk M Z ≤ c.k.beth.tower n) {z : t.S → Z} (dz : Df M z) :
    Nonempty (Action M t.D z c.Cond) := by
  have d := test_df (c := c) (t := t) dz
  obtain ⟨f,df,hf⟩ := h.forecast u a (tests_size size) d (test_dense (t := t) z)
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

theorem action_over (c : Schedule M) (h : Super c.k) (Z : Type) [Cod M Z] [Small M Z]
    {n : ℕ} (size : Ic.mk M Z ≤ c.k.beth.tower n) (B : M) :
    ∃ t : Sky c.k, Base c t ∧ B ε t.Y ∧
      ∀ z : t.S → Z, Df M z → Nonempty (Action M t.D z c.Cond) := by
  obtain ⟨t,g,e⟩ := h.full (upair (upair c.k.set (c.book c.L)) (upair (upair B c.k.heap) (all M (c.Tests Z))))
  have m := t.trans e (mem_upair.mpr (.inl rfl))
  have u := t.trans e (mem_upair.mpr (.inr rfl))
  have b : Base c t := ⟨g,t.trans m (mem_upair.mpr (.inl rfl)),t.trans m (mem_upair.mpr (.inr rfl))⟩
  have r := t.trans u (mem_upair.mpr (.inl rfl))
  exact ⟨t,b,t.trans r (mem_upair.mpr (.inl rfl)),fun _ =>
    b.action (t.trans u (mem_upair.mpr (.inr rfl))) (t.trans r (mem_upair.mpr (.inr rfl))) size⟩

end
end Puente.Prepare.Schedule
