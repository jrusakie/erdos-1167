import Certificado.Factor

/-! Recovering the single generic as a definable subset of a twice
checked set. Only sets, never a class of names, are quantified over. -/
namespace Puente.Prepare.Schedule
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {c : Schedule M} {F : GenericFilter c.Low} [hF : Fact (Gen M F)] {U : GenericFilter c.Cond}
  [hU : Fact (Gen M U)] {H : GenericFilter (Upper F)} [hH : Fact (Gen (Ext M F) H)]

abbrev Second {F : GenericFilter c.Low} [Fact (Gen M F)] (H : GenericFilter (Upper F)) :=
  Ext (Ext M F) H

abbrev Twice {F : GenericFilter c.Low} [Fact (Gen M F)] (H : GenericFilter (Upper F)) (A : Type) :=
  Ck (Ext M F) H (Ck M F A)

def down (x : Twice H A) : Ck M U A := up (dn (dn x))
def across (x : Ck M U A) : Twice H A := up (up (dn x))

structure Factor (U : GenericFilter c.Cond) (F : GenericFilter c.Low) [Fact (Gen M F)]
    (H : GenericFilter (Upper F)) : Prop where
  proj : Projects U F
  nf : NoFold F c.k
  onto : ∀ u, Gm H u ↔ ∃ p, ∃ g : Gm U p, eval nf p (proj.image g) ≤ u
  recover : ∀ p : c.Cond, Gm U p ↔ ∃ g : Gm F (cut p), Gm H (eval nf p g)

theorem Projects.factor (h : Projects U F) (e : NoFold F c.k) : Factor U F (h.upperFilter e) :=
  ⟨h,e,fun _ => Iff.rfl,h.recovers e⟩

namespace Factor
variable (h : Factor U F H)
include h

omit hU in
theorem gm : Df (Second H) (fun z : Twice H c.Cond => Gm U (dn (dn z))) := by
  let R (p : Ck M F c.Cond) (u : Upper F) := ∃ z : Legal F,
    z.val = p ∧ eval h.nf (dn z.val) z.property = u
  have d : Df (Ext M F) (fun z : Ck M F c.Cond × Upper F => R z.1 z.2) := by
    have e := eval_df h.nf
    unfold R
    refine Df.ex (Df.and (by fun_prop) (Df.eq ?_ (by fun_prop)))
    exact e.comp (f := fun z : (Ck M F c.Cond × Upper F) × Legal F => z.2) (by fun_prop)
  refine (Df.gen (G := H) (S := R) d).congrP fun z => ?_
  rw [h.recover]
  constructor
  · rintro ⟨g,w⟩
    exact ⟨_,w,⟨dn z,g⟩,rfl,rfl⟩
  · rintro ⟨_,w,⟨p,g⟩,rfl,rfl⟩
    exact ⟨_,w⟩

theorem up_pred {p : Ck M U A → Prop} (d : Df (Ext M U) p) :
    Df (Second H) (fun x : Twice H A => p (down x)) := by
  obtain ⟨R,_,w⟩ := exists_name d
  let S (x : Ck M F A) (q : Ck M F c.Cond) := R (dn x,dn q)
  have f : Df (Ext M F) (fun z : Ck M F A × Ck M F c.Cond => S z.1 z.2) :=
    Df.rel₂ (S := fun x q => R (x,q)) (by fun_prop)
  have g : Df (Second H) (fun z : Twice H A × Twice H c.Cond => S (dn z.1) (dn z.2)) :=
    Df.rel₂ (S := S) f
  refine (Df.ex (p := fun (x : Twice H A) (q : Twice H c.Cond) => Gm U (dn (dn q)) ∧ S (dn x) (dn q))
    (h.gm.comp (f := fun z : Twice H A × Twice H c.Cond => z.2)
    (by fun_prop) |>.and g)).congrP fun x => ?_
  exact (w _).trans ⟨fun ⟨q,a,b⟩ => ⟨up (up q),a,b⟩,fun ⟨_,a,b⟩ => ⟨_,a,b⟩⟩

theorem down_pred {p : Twice H A → Prop} (d : Df (Second H) p) :
    Df (Ext M U) (fun x : Ck M U A => p (across x)) := by
  obtain ⟨R,m,w⟩ := exists_name d
  let S (x : Ck M F A) (q : Ck M F c.Cond) := ∃ z : Legal F,
    z.val = q ∧ R (x,eval h.nf (dn z.val) z.property)
  have f : Df (Ext M F) (fun z : Ck M F A × Ck M F c.Cond => S z.1 z.2) := by
    have e := eval_df h.nf
    unfold S
    refine Df.ex (Df.and (by fun_prop) (Df.app (by fun_prop) (Df.pair (by fun_prop) ?_)))
    exact e.comp (f := fun z : (Ck M F A × Ck M F c.Cond) × Legal F => z.2) (by fun_prop)
  have g := h.proj.rel (R := S) f
  refine (Df.ex (p := fun (x : Ck M U A) (q : Ck M U c.Cond) =>
    Gm U (dn q) ∧ S (up (dn x)) (up (dn q)))
    ((Df.gm.comp (f := fun z : Ck M U A × Ck M U c.Cond => z.2)
      (by fun_prop)).and g)).congrP fun x => ?_
  refine (w _).trans ⟨?_,?_⟩
  · rintro ⟨u,hu,r⟩
    obtain ⟨q,hq,l⟩ := (h.onto u).mp hu
    exact ⟨up q,hq,⟨up q,h.proj.image hq⟩,rfl,m l r⟩
  · rintro ⟨q,hq,z,j,r⟩
    have y : z = (⟨up (dn q),h.proj.image hq⟩ : Legal F) := Subtype.ext j
    subst z
    exact ⟨_,(h.onto _).mpr ⟨_,hq,le_rfl⟩,r⟩

end Factor
end
end Puente.Prepare.Schedule
