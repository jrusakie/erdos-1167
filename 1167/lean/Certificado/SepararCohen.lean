import Certificado.BitsCohen

/-! Any checked family admitting λ disjoint coordinates per vertex
injects into the internal power set of λ in the Cohen extension. -/
namespace Puente.Cohen
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M X A : Type} [SetModel M] [Cod M X] [Small M X] [Cod M A] [Small M A]
  {k : Ic M} (G : GenericFilter (Cohen k X)) [g : Fact (Gen M G)]

omit [Small M A] in
theorem separates (a : k.Inacc) {f : A × k.V → X} (d : Df M f)
    (j : Function.Injective f) {x y : A} (n : x ≠ y) :
    ∃ b, bit G (f (x,b)) ≠ bit G (f (y,b)) := by
  obtain ⟨p,hp,b,u,v⟩ := g.out.meet (fun p => ∃ b, assigns p (f (x,b)) True ∧
    assigns p (f (y,b)) False) (by fun_prop) (by
      intro p
      have sm (z : A) : num M (fun b => active p (f (z,b))) < k :=
        (num_inj (by fun_prop) (by fun_prop : Df M (active p))
          (f := fun b => f (z,b)) (by fun_prop) (fun _ l => l)
          (fun _ _ _ _ e => congrArg Prod.snd (j e))).trans_lt (small p)
      have ex : ∃ b, ¬active p (f (x,b)) ∧ ¬active p (f (y,b)) := by
        by_contra v
        have l := num_mono (M := M) (p := fun _ : k.V => True)
          (q := fun b => active p (f (x,b)) ∨ active p (f (y,b))) (by fun_prop) (by fun_prop)
          (fun b _ => by by_contra h; exact v ⟨b,not_or.mp h⟩)
        rw [num_all,Ic.mk_V] at l
        exact (num_union a.uncountable (by fun_prop) (by fun_prop) (sm x) (sm y)).not_ge l
      obtain ⟨b,h1,h2⟩ := ex
      classical
      let F (i : Prop) := if i then f (x,b) else f (y,b)
      have smallP : num M (fun _ : Prop => True) < k :=
        num_all.trans_lt (Prepare.props.trans_lt a.uncountable)
      have inj : Function.Injective F := by
        intro i l e
        have ne : f (x,b) ≠ f (y,b) := fun v => n (congrArg Prod.fst (j v))
        by_cases u : i <;> by_cases v : l <;> simp [F,u,v,ne,Ne.symm ne] at e ⊢
      obtain ⟨q,hq⟩ := fragment (by fun_prop) smallP (f := F) (g := fun i => i)
        (by unfold F; fun_prop) (by fun_prop) (fun _ _ _ _ => @inj _ _)
      have w : Compatible p q := by
        intro a i j ha hb
        obtain ⟨z,_,rfl,rfl⟩ := (hq _ _).mp hb
        by_cases l : j
        · exact (h1 ⟨i,by simpa [F,l] using ha⟩).elim
        exact (h2 ⟨i,by simpa [F,l] using ha⟩).elim
      obtain ⟨r,l,s⟩ := w.extend a.uncountable
      exact ⟨r,l,b,le_iff.mp s _ _ ((hq _ _).mpr ⟨True,trivial,by simp [F]⟩),
        le_iff.mp s _ _ ((hq _ _).mpr ⟨False,trivial,by simp [F]⟩)⟩)
  exact ⟨b,fun l => Eq.mp (value hp v) (Eq.mp l (Eq.mpr (value hp u) trivial))⟩

theorem many (a : k.Inacc) (size : Ic.mk M (A × k.V) ≤ Ic.mk M X) :
    Ic.mk (Ext M G) (Ck M G A) ≤ (target G k).exp := by
  obtain ⟨f,d,j⟩ := Ic.mk_le.mp size
  have v : Df (Ext M G) (fun z : Ck M G A × Ck M G k.V =>
      bit G (f (dn z.1,dn z.2))) :=
    (df_bit G).comp ((Df.lift d).comp Df.pr₂)
  let F (x : Ck M G A) : Fn (Ext M G) (Ck M G k.V) Prop :=
    ⟨fun y => bit G (f (dn x,dn y)),v.comp (f := fun y => (x,y)) (by fun_prop)⟩
  rw [target,Ic.exp_mk,Ic.mk_le]
  refine ⟨F,(by unfold F; fun_prop),?_⟩
  intro x y g
  apply Ck.ext
  by_contra n
  obtain ⟨b,l⟩ := separates G a d j n
  exact l (congrFun (congrArg Fn.toFun g) (up b))

end
end Puente.Cohen
