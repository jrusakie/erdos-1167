import Fragmento.Sucesor

/-! Arrange SCH at the small singular μ. Conditions are the original
Cohen conditions. Each old subset of μ can occupy a fresh row of
length μ. The previous closure proof rules out new subsets of μ. -/
namespace Puente.Bounded.Collapse
open OAI.PartitionConsistency.ForcingQuotient Cohen
noncomputable section
variable {M : Type} [SetModel M] {μ : Ic M}

abbrev Matrix (μ : Ic M) := Cohen μ.succ (μ.succ.V × μ.V)

theorem fresh (p : Matrix μ) : ∃ i : μ.succ.V, ∀ j : μ.V, ¬ active p (i,j) := by
  by_contra! h
  have e := num_range (M := M) (p := active p) (by fun_prop)
    (q' := fun _ : μ.succ.V => True) (by fun_prop) (f := Prod.fst) (by fun_prop) (by
      intro i _
      obtain ⟨j,l⟩ := h i
      exact ⟨(i,j),l,rfl⟩)
  rw [num_all,Ic.mk_V] at e
  exact (Cohen.small p).not_ge e

theorem row (a : Ic.omega M ≤ μ) (p : Matrix μ) (F : Fn M μ.V Prop) :
    ∃ q, q ≤ p ∧ ∃ i : μ.succ.V, ∀ j, assigns q (i,j) (F j) := by
  obtain ⟨i,e⟩ := fresh p
  have le : num M (fun _ : μ.V => True) < μ.succ := by rw [num_all,Ic.mk_V]; exact Ic.lt_succ _
  obtain ⟨r,h⟩ := fragment (by fun_prop) le (f := fun j => (i,j)) (by fun_prop) F.df
    (fun _ _ _ _ g => congrArg F.toFun (congrArg Prod.snd g))
  have c : Cohen.Compatible p r := by
    intro x b d hb hd
    obtain ⟨j,_,rfl,_⟩ := (h _ _).mp hd
    exact (e j ⟨b,hb⟩).elim
  obtain ⟨q,u,v⟩ := c.extend (a.trans_lt (Ic.lt_succ _))
  exact ⟨q,u,i,fun j => Cohen.le_iff.mp v _ _ ((h _ _).mpr ⟨j,trivial,rfl,rfl⟩)⟩

variable (G : GenericFilter (Matrix μ)) [g : Fact (Gen M G)]

theorem enumerate (a : Ic.omega M ≤ μ) (F : Fn M μ.V Prop) :
    ∃ i : μ.succ.V, ∀ j, bit G (i,j) = F j := by
  obtain ⟨p,hp,i,h⟩ := g.out.meet (fun p => ∃ i : μ.succ.V, ∀ j, assigns p (i,j) (F j))
    (by fun_prop) (fun p => row a p F)
  exact ⟨i,fun j => value hp (h j)⟩

theorem sch [Countable M] (a : Ic.omega M ≤ μ) : (target G μ).exp = (target G μ).succ := by
  have d : Df (Ext M G) (fun p : Ck M G μ.succ.V × Ck M G μ.V =>
      bit G (dn p.1,dn p.2)) := (df_bit G).comp Df.pr₂
  let R (i : Ck M G μ.succ.V) : Fn (Ext M G) (Ck M G μ.V) Prop :=
    ⟨fun j => bit G (dn i,dn j),d.comp (f := fun j : Ck M G μ.V => (i,j)) (by fun_prop)⟩
  have df : Df (Ext M G) R := Df.lam d _
  refine le_antisymm (le_trans ?_ (succUp G a)) (Ic.succ_le.mpr (Ic.lt_exp _))
  unfold target
  rw [Ic.exp_mk,Ic.mk_le]
  refine Emb.of_surj df fun S => ?_
  have h := (closed G a).predicate (Ic.mk_V _).le S.df
  obtain ⟨i,l⟩ := enumerate G a ⟨_,h⟩
  exact ⟨up i,Fn.ext' fun j => l (dn j)⟩

end
end Puente.Bounded.Collapse

