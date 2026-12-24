import Certificado.Nuevas

/-!
Comparison of extension cardinalities with checked ordinals. Only a
bounded initial segment is needed to absorb a smaller new type.
-/
namespace Puente
open Filter OAI.PartitionConsistency.ForcingQuotient
noncomputable section

variable {M A P B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  [Cod M P] [Small M P] [Preorder P] [DfOrder M P] {k : Ic M}
  (G : GenericFilter P) [hG : Fact (Gen M G)]

def target (k : Ic M) := Ic.mk (Ext M G) (Ck M G k.V)

theorem om_up : Emb (Ext M G) (Om (Ext M G)) (Ck M G (Om M)) := by
  let S (x : Ck M G (Om M)) : Ck M G (Om M) := up (Om.succ (dn x))
  have ds : Df (Ext M G) S :=
    Df.lift (G := G) (f := @Om.succ M _) (by fun_prop)
  obtain ⟨f,df,h0,hs⟩ := Om.rec_ex' (M := Ext M G) (up Om.zero : Ck M G (Om M))
    (F := fun _ x => S x) (by fun_prop)
  refine ⟨f,df,fun a => ?_⟩
  have g : ∀ a b, f a = f b → a = b := by
    refine Om.ind (p := fun a => ∀ b, f a = f b → a = b) (by fun_prop) ?_ ?_
    · intro b h
      rcases Om.cases b with rfl|⟨b,rfl⟩
      · rfl
      · rw [h0,hs] at h
        exact (Om.succ_ne_zero _ (congrArg dn h.symm)).elim
    · intro n ih b h
      rcases Om.cases b with rfl|⟨b,rfl⟩
      · rw [h0,hs] at h
        exact (Om.succ_ne_zero _ (congrArg dn h)).elim
      · rw [hs,hs] at h
        exact congrArg Om.succ (ih b (Ck.ext (Om.succ_inj (congrArg dn h))))
  exact fun b => g a b

theorem om_eq : Ic.mk (Ext M G) (Ck M G (Om M)) = Ic.omega (Ext M G) := by
  have e : Ic.mk (Ext M G) (Om (Ext M G)) = Ic.omega (Ext M G) := Ic.mk_el _
  rw [← e]
  exact le_antisymm (Ic.mk_le.mpr ck_om) (Ic.mk_le.mpr (om_up G))

theorem lifted_sub {p : A → Prop} [Fact (Df M p)]
    [Fact (Df (Ext M G) (fun x : Ck M G A => p (dn x)))] :
    Emb (Ext M G) {x : Ck M G A // p (dn x)} (Ck M G {x : A // p x}) := by
  let R (x : Ck M G A) (y : Ck M G {x : A // p x}) := (dn y).val = dn x
  have dr : Df (Ext M G) (fun z : Ck M G A × Ck M G {x : A // p x} => R z.1 z.2) :=
    Df.rel₂ (S := fun x (y : {x : A // p x}) => y.val = x) (by fun_prop)
  refine ⟨fun x => up ⟨dn x.val,x.property⟩,?_,fun a b e =>
    Subtype.ext (Ck.ext (congrArg (fun y : Ck M G {x : A // p x} => (dn y).val) e))⟩
  exact Df.of_unique (p := fun x y => R x.val y)
    (dr.comp (f := fun z : {x : Ck M G A // p (dn x)} × Ck M G {x : A // p x} => (z.1.val,z.2))
      (by fun_prop))
    fun _ _ => ⟨fun h => Ck.ext (Subtype.ext h),fun e => e.symm ▸ rfl⟩

theorem num_lift {p : A → Prop} (d : Df M p) :
    num (Ext M G) (fun x : Ck M G A => p (dn x)) ≤ Ic.mk (Ext M G) (Ck M G (El (compr (M := M) p))) := by
  have : Fact (Df M p) := ⟨d⟩
  have : Fact (Df (Ext M G) (fun x : Ck M G A => p (dn x))) := ⟨Df.pred d⟩
  rw [num_sub,Ic.mk_le]
  apply (lifted_sub (p := p) G).trans
  exact Emb.lift ⟨fun x => ⟨cd x.val,(cd_mem_compr d).mpr x.property⟩,by fun_prop,
    fun _ _ e => Subtype.ext (cd_inj.mp (congrArg (fun y : El (compr (M := M) p) => y.val) e))⟩

theorem target_covers {I : Type} [Cod (Ext M G) I] [Small (Ext M G) I] [w : Nonempty I]
    (l : Ic.mk (Ext M G) I < target G k) :
    ∃ b : k.V, Emb (Ext M G) I (Ck M G {x : k.V // x < b}) := by
  rw [target,Ic.mk_lt] at l
  obtain ⟨b,f,d,inj,e⟩ := (cmp ((IWO.wo (M := M) (α := k.V)).lift (G := G)) w.some).resolve_left l
  let p := fun x : k.V => x < dn b
  have : Fact (Df (Ext M G) (fun x : Ck M G k.V => p (dn x))) :=
    ⟨Df.pred (S := p) (by unfold p; fun_prop)⟩
  refine ⟨dn b,Emb.trans (β := {x : Ck M G k.V // p (dn x)}) ?_ (lifted_sub (p := p) G)⟩
  exact ⟨fun i => ⟨f i,e i⟩,by fun_prop,fun _ _ h => inj (congrArg Subtype.val h)⟩

end
end Puente
