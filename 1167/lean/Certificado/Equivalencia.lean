import Certificado.Doble

/-! Transport of all binary relations and cardinal comparisons on old sets. -/
namespace Puente.Prepare.Schedule
open Filter OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {c : Schedule M} {F : GenericFilter c.Low} [hF : Fact (Gen M F)] {U : GenericFilter c.Cond}
  [hU : Fact (Gen M U)] {H : GenericFilter (Upper F)} [hH : Fact (Gen (Ext M F) H)]

theorem joined :
    Df (Second H) (fun z : Twice H A × Twice H B =>
      (up (up (dn (dn z.1),dn (dn z.2))) : Twice H (A × B))) := by
  have g : Df (Ext M F) (fun z : Ck M F A × Ck M F B =>
      (up (dn z.1,dn z.2) : Ck M F (A × B))) := Df.pr₂
  exact (Df.lift (G := H) g).comp Df.pr₂

theorem separated :
    Df (Second H) (fun z : Twice H (A × B) =>
      ((up (up (dn (dn z)).1) : Twice H A),(up (up (dn (dn z)).2) : Twice H B))) :=
  (Df.lift (G := H) (Df.lift (G := F) (f := @Prod.fst A B) (by fun_prop))).pair
    (Df.lift (G := H) (Df.lift (G := F) (f := @Prod.snd A B) (by fun_prop)))

namespace Factor
variable (h : Factor U F H)
include h

theorem up_rel {R : Ck M U A → Ck M U B → Prop}
    (d : Df (Ext M U) (fun z : Ck M U A × Ck M U B => R z.1 z.2)) :
    Df (Second H) (fun z : Twice H A × Twice H B => R (down z.1) (down z.2)) :=
  (h.up_pred (Df.checked (R := R) d)).comp joined

theorem down_rel {R : Twice H A → Twice H B → Prop}
    (d : Df (Second H) (fun z : Twice H A × Twice H B => R z.1 z.2)) :
    Df (Ext M U) (fun z : Ck M U A × Ck M U B => R (across z.1) (across z.2)) :=
  (h.down_pred (d.comp separated)).unchecked

theorem down_map {f : Twice H A → Twice H B} (d : Df (Second H) f) :
    Df (Ext M U) (fun x : Ck M U A => (down (f (across x)) : Ck M U B)) :=
  Df.of_graph ((h.down_rel (R := fun x y => y = f x) (by fun_prop)).congrP fun z => by
    simp only [down,across,Ck.ext_iff])

theorem down_emb (w : Emb (Second H) (Twice H A) (Twice H B)) :
    Emb (Ext M U) (Ck M U A) (Ck M U B) := by
  obtain ⟨f,d,i⟩ := w
  refine ⟨_,h.down_map d,fun x y g => ?_⟩
  have a : f (across x) = f (across y) := congrArg (across (H := H)) g
  have b := i a
  simpa only [across,Ck.ext_iff] using b

omit h in
abbrev finalK (H : GenericFilter (Upper F)) [Fact (Gen (Ext M F) H)] := target H (target F c.k)

omit h in
theorem final_eq : finalK H = Ic.mk (Second H) (Twice H c.k.V) :=
  le_antisymm (lift_le H (Ic.mk_V (target F c.k)).le)
    (lift_le H (Ic.mk_V (target F c.k)).symm.le)

theorem noFold (e : NoFold U c.k) : NoFold H (target F c.k) := by
  intro I _ _ l
  obtain ⟨b,w⟩ := cover_any c.high.inf l
  refine lt_of_le_of_lt (lift_le H (Ic.mk_le.mpr w)) ?_
  change Ic.mk (Second H) (Twice H (Below b)) < finalK H
  rw [final_eq,Ic.mk_lt]
  exact fun g => Ic.mk_lt.mp (e _ (Ic.below_lt b)) (h.down_emb g)

omit h in
theorem cover_twice (e : NoFold F c.k) {I : Type} [Cod (Second H) I] [Small (Second H) I]
    (l : Ic.mk (Second H) I < finalK H) :
    ∃ b : c.k.V, Emb (Second H) I (Twice H (Below b)) := by
  obtain ⟨b,w⟩ := cover_any (e.upper c.high.uncountable).le l
  obtain ⟨a,g⟩ := cover_any c.high.inf (Ic.below_lt b)
  exact ⟨a,w.trans g.lift⟩

end Factor
end
end Puente.Prepare.Schedule
