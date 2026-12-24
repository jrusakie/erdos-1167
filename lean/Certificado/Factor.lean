import Certificado.Realizacion

/-!
The second filter is generic for the full intermediate-model Cohen
poset. Moreover the old generic can be recovered from the two filters.
-/
namespace Puente.Prepare.Schedule
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M : Type} [SetModel M] {c : Schedule M} {F : GenericFilter c.Low}
  [hF : Fact (Gen M F)] {U : GenericFilter c.Cond} [hU : Fact (Gen M U)]

namespace Projects
variable (h : Projects U F) (e : NoFold F c.k)

omit hU in
def upperFilter : GenericFilter (Upper F) where
  carrier := {u | ∃ p, ∃ g : Gm U p, eval e p (h.image g) ≤ u}
  lower' := by
    rintro u v l ⟨p,g,m⟩
    exact ⟨p,g,m.trans l⟩
  nonempty' := by
    obtain ⟨p,g⟩ := Gm.ne U
    exact ⟨_,p,g,le_rfl⟩
  directed' := by
    rintro u ⟨p,g,l⟩ v ⟨q,r,m⟩
    obtain ⟨s,w,a,b⟩ := g.dir r
    exact ⟨_,⟨s,w,le_rfl⟩,(eval_mono e _ _ a).trans l,(eval_mono e _ _ b).trans m⟩

omit hU in
theorem member {p : c.Cond} (g : Gm U p) :
    Gm (h.upperFilter e) (eval e p (h.image g)) := ⟨p,g,le_rfl⟩

theorem upper_gen [Countable M] : Gen (Ext M F) (h.upperFilter e) := by
  apply Gen.of_meet
  intro D d l
  let T (a : Ck M F c.Cond) := ∃ z : Legal F, z.val = a ∧ D (eval e (dn z.val) z.property)
  have f := eval_df e
  have dt : Df (Ext M F) T := by
    unfold T
    exact Df.ex (Df.and (by fun_prop) ((d.comp f).comp
      (f := fun z : Ck M F c.Cond × Legal F => z.2) (by fun_prop)))
  obtain ⟨q,g,z,a,m⟩ := h.quotient dt fun p hp => by
    obtain ⟨u,hu,w⟩ := l (eval e p hp)
    obtain ⟨q,t,v,j⟩ := complete_eval hu
    exact ⟨q,t,v,⟨up q,v⟩,rfl,show D (eval e q v) from j.symm ▸ w⟩
  refine ⟨_,h.member e g,?_⟩
  have t : z = (⟨up q,h.image g⟩ : Legal F) := Subtype.ext a
  subst z
  exact m

theorem recovers (p : c.Cond) : Gm U p ↔
    ∃ g : Gm F (cut p), Gm (h.upperFilter e) (eval e p g) := by
  refine ⟨fun g => ⟨_,h.member e g⟩,?_⟩
  rintro ⟨g,q,v,l⟩
  by_contra n
  obtain ⟨r,hr,w⟩ := hU.out.avoid (D := fun t => t ≤ p) (by fun_prop) fun _ a b => n (a.up b)
  obtain ⟨s,hs,sr,sq⟩ := hr.dir v
  obtain ⟨t,a,b⟩ := compatible_eval (eval_mono e (h.image v) (h.image hs) sq |>.trans l)
    (le_refl (eval e s (h.image hs)))
  exact w t (b.trans sr) a

end Projects
end
end Puente.Prepare.Schedule
