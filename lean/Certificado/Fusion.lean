import Certificado.Hilo

/-! Small directed unions in the tail. The bound involves only later
stages. The projection including the cut stage stays empty. -/
namespace Puente.Prepare.Schedule
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] [Small M A] {c : Schedule M} {p q : M}
  {i : c.J} {d : A → Prop} {f : A → M}

def united (d : A → Prop) (f : A → M) : M := sUn (slice d f)

theorem mem_united (dd : Df M d) (df : Df M f) {x : M} :
    x ε united d f ↔ ∃ a, d a ∧ x ε f a := by
  rw [united,mem_sUn]
  constructor
  · rintro ⟨y,h,g⟩
    obtain ⟨a,ha,rfl⟩ := (mem_slice dd df).mp h
    exact ⟨a,ha,g⟩
  · rintro ⟨a,ha,g⟩
    exact ⟨_,(mem_slice dd df).mpr ⟨a,ha,rfl⟩,g⟩

theorem sub_united (dd : Df M d) (df : Df M f) {a : A} (h : d a) : incl (f a) (united d f) :=
  fun _ e => (mem_united dd df).mpr ⟨_,h,e⟩

theorem Above.directed (dd : Df M d) (df : Df M f)
    (len : ∀ j : c.J, i < j → Ic.mk M A < j.val)
    (h : ∀ a, d a → Above i (f a))
    (chain : ∀ a, d a → ∀ b, d b → ∃ z, d z ∧ incl (f a) (f z) ∧ incl (f b) (f z)) :
    Above i (united d f) := by
  have past : take (united d f) i.val = emp := by
    refine incl.antisymm ?_ (incl.empty _)
    intro x hx
    obtain ⟨m,e⟩ := mem_pre.mp hx
    obtain ⟨a,ha,g⟩ := (mem_united dd df).mp m
    have r : x ε take (f a) i.val := mem_pre.mpr ⟨g,e⟩
    rwa [(h a ha).2] at r
  refine ⟨⟨?_,fun j _ => ?_⟩,past⟩
  · intro x hx
    obtain ⟨a,ha,e⟩ := (mem_united dd df).mp hx
    exact (h a ha).1.1 _ e
  rcases le_or_gt j i with l|l
  · have m : incl (pre (united d f) j.val) (take (united d f) i.val) :=
      pre_le _ ((show j.val ≤ i.val from l).trans (Ic.lt_succ _).le)
    have r : row (united d f) j.val = emp := no_terms fun _ he => not_mem_emp _
      (past ▸ (pr_take.mpr ⟨mem_row.mp he,show j.val ≤ i.val from l⟩))
    rw [Pass,r]
    rw [past] at m
    exact ⟨m.card.trans_lt (Ic.card_emp (c.inacc j).inf),Allowed.empty (c.inacc j).inf⟩
  have size := (num_le dd).trans_lt (len j l)
  have terms {t : M} (e : t ε row (united d f) j.val) :
      ∃ a, d a ∧ t ε row (f a) j.val := by
    obtain ⟨a,ha,g⟩ := (mem_united dd df).mp (mem_row.mp e)
    exact ⟨a,ha,mem_row.mpr g⟩
  refine ⟨?_,?_,?_,?_⟩
  · refine Ic.covered_lt (c.inacc j) dd (f := fun a => pre (f a) j.val) (by fun_prop)
      size (fun a ha => (h a ha).1.span j) fun b hb => ?_
    obtain ⟨m,e⟩ := mem_pre.mp hb
    obtain ⟨a,ha,g⟩ := (mem_united dd df).mp m
    exact ⟨a,ha,mem_pre.mpr ⟨g,e⟩⟩
  · intro t ht
    obtain ⟨a,ha,e⟩ := terms ht
    exact ((h a ha).1.pass j).2.1 _ e
  · rw [Ic.card_set]
    exact Ic.covered_lt (c.inacc j) dd (f := fun a => row (f a) j.val) (by fun_prop)
      size (fun a ha => (h a ha).1.width j) fun _ => terms
  · intro r hr hr' t ht u hu
    obtain ⟨a,ha,g⟩ := terms ht
    obtain ⟨b,hb,e⟩ := terms hu
    obtain ⟨z,hz,m,n⟩ := chain _ ha _ hb
    exact (h z hz).1.check j _ hr ((pre_mono (sub_united dd df hz) _).trans hr')
      _ (row_mono m _ _ g) _ (row_mono n _ _ e)

theorem Above.bound (hp : Above i p) (dd : Df M d) (df : Df M f)
    (len : ∀ j : c.J, i < j → Ic.mk M A < j.val)
    (h : ∀ a, d a → Above i (f a) ∧ incl p (f a))
    (chain : ∀ a, d a → ∀ b, d b → incl (f a) (f b) ∨ incl (f b) (f a)) :
    ∃ r, Above i r ∧ incl p r ∧ ∀ a, d a → incl (f a) r := by
  by_cases ne : ∃ a, d a
  · refine ⟨_,Above.directed dd df len (fun a ha => (h a ha).1) ?_,?_,
      fun _ ha => sub_united dd df ha⟩
    · intro a ha b hb
      exact (chain _ ha _ hb).elim (fun e => ⟨b,hb,e,incl.refl _⟩)
        (fun e => ⟨a,ha,incl.refl _,e⟩)
    · obtain ⟨a,ha⟩ := ne
      exact (h a ha).2.trans (sub_united dd df ha)
  · exact ⟨_,hp,incl.refl _,fun _ ha => (ne ⟨_,ha⟩).elim⟩

end
end Puente.Prepare.Schedule
