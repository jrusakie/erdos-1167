import Certificado.CadenaCohen

/-! The generic function, and its action on internal partial graphs. -/
namespace Puente.Cohen
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M X A : Type} [SetModel M] [Cod M X] [Small M X] [Cod M A]
  {k : Ic M} {p q : Cohen k X} {x : X} {b : Prop}

theorem assign (a : k.Inacc) (v : ¬active p x) (b : Prop) :
    ∃ q, q ≤ p ∧ assigns q x b := by
  let F : Fn M (X × Prop) Prop := ⟨fun z => z = (x,b),by fun_prop⟩
  have c : IsAssignment k F :=
    ⟨(num_single _).trans_lt a.uncountable,fun _ _ _ l m =>
      congrArg Prod.snd ((show _ = (x,b) from l).trans (Eq.symm m))⟩
  have w : Compatible p ⟨F,c⟩ := by
    intro y i j h t
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (y,j) = (x,b) from t)
    exact (v ⟨i,h⟩).elim
  obtain ⟨q,l,m⟩ := w.extend a.uncountable
  exact ⟨q,l,m _ rfl⟩

variable (G : GenericFilter (Cohen k X)) [g : Fact (Gen M G)]

def bit (x : X) := ∃ p, Gm G p ∧ assigns p x True

theorem df_bit : Df (Ext M G) (fun x : Ck M G X => bit G (dn x)) :=
  Df.gen (S := fun x p => assigns p x True) (by fun_prop)

variable {G}

omit g in
theorem value (m : Gm G p) (e : assigns p x b) : bit G x = b := by
  apply propext
  constructor
  · rintro ⟨q,hq,v⟩
    obtain ⟨_,_,u,w⟩ := hq.dir m
    exact (common u w _ _ _ v e) ▸ trivial
  intro t
  exact ⟨p,m,(eq_true t) ▸ e⟩

theorem specified (G : GenericFilter (Cohen k X)) [g : Fact (Gen M G)] (a : k.Inacc)
    (x : X) : ∃ p, Gm G p ∧ assigns p x (bit G x) := by
  obtain ⟨p,hp,b,r⟩ := g.out.meet (fun p => active p x) (by fun_prop) fun p => by
    by_cases h : active p x
    · exact ⟨p,le_rfl,h⟩
    obtain ⟨q,l,v⟩ := assign a h True
    exact ⟨q,l,_,v⟩
  exact ⟨p,hp,(value hp r).symm ▸ r⟩

theorem belongs (a : k.Inacc) (h : ∀ x b, assigns p x b → bit G x = b) : Gm G p := by
  by_contra v
  obtain ⟨q,hq,n⟩ := g.out.avoid (D := fun q => q ≤ p) (by fun_prop)
    (fun _ m e => v (m.up e))
  have c : Compatible q p := fun x _ _ l t => (value hq l).symm.trans (h x _ t)
  obtain ⟨r,u,w⟩ := c.extend a.uncountable
  exact n r u w

theorem all_bits [Small M A] (a : k.Inacc) {s : A → Prop} (d : Df M s)
    (l : num M s < k) {f : A → X} (df : Df M f) :
    ∃ p, Gm G p ∧ ∀ x, s x → assigns p (f x) (bit G (f x)) := by
  have : Fact (Df M s) := ⟨d⟩
  rw [num_sub] at l
  obtain ⟨p,m,g⟩ := simultaneous G a l (R := fun i q => active q (f i.val))
    (by fun_prop) (by
      intro i q
      by_cases v : active q (f i.val)
      · exact ⟨q,le_rfl,v⟩
      obtain ⟨r,u,h⟩ := assign a v True
      exact ⟨r,u,_,h⟩)
  refine ⟨p,m,?_⟩
  intro x hx
  obtain ⟨q,u,b,r⟩ := g ⟨x,hx⟩
  have v := le_iff.mp u (f x) _ r
  exact (value m v).symm ▸ v

end
end Puente.Cohen
