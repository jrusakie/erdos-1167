import Certificado.Cobertura

/-! Solovay's arithmetic at the internal beth-omega above k. -/
namespace Puente.Solovay
open Filter
noncomputable section
variable {M A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {k l : Ic M}

theorem stack_code (h : k.beth ≤ l) :
    k.beth.exp ≤ Ic.mk M (Fn M (Om M) l.V) := by
  let R (i : Om M) (f : Fn M (El (pow k.heap)) l.V) :=
    ∀ x y, f x = f y → ∀ a, a ε k.stack i → (a ε x.val ↔ a ε y.val)
  have ex (i : Om M) : ∃ f, R i f := by
    have l' : Ic.mk M (El (pow (k.stack i))) ≤ Ic.mk M l.V := by
      rw [Ic.mk_el,Ic.mk_V,← Ic.stack_succ]
      exact (k.stage_le _).trans h
    obtain ⟨f,df,j⟩ := Ic.mk_le.mp l'
    let r (z : El (pow k.heap)) := pick z.val fun x => x ε k.stack i
    have e (z : El (pow k.heap)) : r z ε pow (k.stack i) := mem_pow.mpr fun _ m =>
      ((mem_pick (by fun_prop : Df M (fun x => x ε k.stack i))).mp m).2
    let g (z : El (pow k.heap)) : El (pow (k.stack i)) := ⟨r z,e z⟩
    have d : Df M g := by unfold g r; fun_prop
    refine ⟨⟨fun z => f (g z),df.comp d⟩,fun x y w a ha => ?_⟩
    have u : r x = r y := congrArg Subtype.val (j w)
    have m (z : El (pow k.heap)) : a ε r z ↔ a ε z.val := by
      rw [show r z = pick z.val (fun a => a ε k.stack i) from rfl,mem_pick (by fun_prop)]
      exact and_iff_left ha
    rw [← m,← m,u]
  obtain ⟨f,df,t⟩ := choice (M := M) (R := R) (by unfold R; fun_prop) ex
  have d : Df M (fun z : El (pow k.heap) × Om M => f z.2 z.1) := by fun_prop
  rw [Ic.beth,Ic.exp_eq,← Ic.mk_el,Ic.mk_le]
  refine ⟨fun z => ⟨fun i => f i z,Df.sec (f := fun z i => f i z) d z⟩,Df.lam (h := fun z i => f i z) d _,fun x y w => Subtype.ext (set_ext fun a => ?_)⟩
  by_cases m : a ε k.heap
  · obtain ⟨i,u⟩ := (k.heap_mem a).mp m
    exact t i x y (congrArg (fun z : Fn M (Om M) l.V => z i) w) a u
  · exact iff_of_false (fun e => m (mem_pow.mp x.property _ e))
      (fun e => m (mem_pow.mp y.property _ e))

theorem sch (a : k.Inacc) (w : Supports k k.beth.succ.V) :
    k.beth.exp = k.beth.succ := by
  obtain ⟨D,u⟩ := w
  have b := Ic.lt_succ k.beth
  refine le_antisymm ((stack_code b.le).trans ?_) (Ic.succ_le.mpr (Ic.lt_exp _))
  exact seq_le u (Ic.regular_next (a.inf.trans k.lt_beth.le)) a (k.lt_beth.trans b).le

end
end Puente.Solovay
