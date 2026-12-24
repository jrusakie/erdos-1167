import Certificado.TernasMag

/-! Transport the distinguished zero colour in the two opposite
directions. Mutual embeddings suffice, without any absoluteness
assumption on external sequences of integers. -/
namespace Puente
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M A B X P : Type} [SetModel M] [Cod M A] [Cod M B] [Cod M X] [Small M X]
  [Cod M P] [Small M P] [Preorder P] [DfOrder M P] {k : Ic M}

theorem Emb.pointed (u : Emb M A B) (a : A) (b : B) :
    ∃ f : A → B, Df M f ∧ Function.Injective f ∧ f a = b := by
  classical
  obtain ⟨f,d,j⟩ := u
  let t (x : B) := if x = f a then b else if x = b then f a else x
  have inv : Function.Involutive t := by
    intro x
    by_cases v : x = f a
    · subst x
      by_cases g : b = f a <;> simp [t,g]
    by_cases w : x = b
    · subst x; simp [t,v]
    simp [t,v,w]
  exact ⟨t ∘ f,by unfold t; fun_prop,inv.injective.comp j,by simp [t]⟩

theorem NoPairs.colours [LinearOrder X] {z : A} (n : NoPairs M X z) (u : Emb M A B) (b : B) :
    NoPairs M X b := by
  obtain ⟨g,d,j,e⟩ := u.pointed z b
  obtain ⟨F,f,p,q⟩ := n
  refine ⟨fun x y => g (F x y),d.comp f,?_,?_⟩
  · intro i ne x y w l m a t v
    exact p (F x y) (fun h => ne (a.symm.trans ((congrArg g h).trans e)))
      x y w l m rfl (j (t.trans a.symm)) (j (v.trans a.symm))
  intro R r h
  obtain ⟨x,y,u,w,t,s⟩ := q R r h
  exact ⟨x,y,u,w,t,fun m => s (j (m.trans e.symm))⟩

theorem Triples.colours [LinearOrder X] {z : A} (n : Triples k X z) (u : Emb M B A) (b : B) :
    Triples k X b := by
  obtain ⟨g,d,j,e⟩ := u.pointed b z
  intro F f s h
  have r : Symmetric3 (fun x y w => g (F x y w)) :=
    ⟨fun _ _ _ => congrArg g (s.swap _ _ _),fun _ _ _ => congrArg g (s.turn _ _ _)⟩
  obtain ⟨R,a,l,v⟩ := n _ (d.comp f) r (by
    intro x y w t u v l i p q r k
    have m := h x y w t u v l _ rfl (j (q.trans p.symm)) (j (r.trans p.symm)) (j (k.trans p.symm))
    exact p.symm.trans ((congrArg g m).trans e))
  exact ⟨R,a,l,fun x y w a b c u t => j ((v x y w a b c u t).trans e.symm)⟩

theorem lift_into_power (G : GenericFilter P) [Fact (Gen M G)] (s : Ic.mk M X ≤ k.exp) :
    Ic.mk (Ext M G) (Ck M G X) ≤ (target G k).exp := by
  have e : Ic.mk M (Fn M k.V Prop) = k.exp := by rw [← Ic.exp_mk,Ic.mk_V]
  obtain ⟨f,d,j⟩ := Ic.mk_le.mp (s.trans_eq e.symm)
  let R (x : Ck M G X) (b : Ck M G k.V) := f (dn x) (dn b)
  have w : Df (Ext M G) (fun z : Ck M G X × Ck M G k.V => R z.1 z.2) :=
    Df.rel₂ (S := fun x b => f x b) (by fun_prop)
  rw [target,Ic.exp_mk,Ic.mk_le]
  exact ⟨fun x => ⟨R x,w.sec x⟩,Df.lam w _,fun x y h => Ck.ext (j (Fn.ext' fun i =>
    congrFun (congrArg Fn.toFun h) (up i)))⟩

end
end Puente
