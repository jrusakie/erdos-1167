import Certificado.Equivalencia

/-!
The measure is itself coded in the second extension. This requires
uniformly testing the new subsets, not just testing a ground Boolean algebra.
-/
namespace Puente.Prepare.Schedule
open Filter OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {c : Schedule M} {F : GenericFilter c.Low} [hF : Fact (Gen M F)] {U : GenericFilter c.Cond}
  [hU : Fact (Gen M U)] {H : GenericFilter (Upper F)} [hH : Fact (Gen (Ext M F) H)]

namespace Factor
variable (h : Factor U F H) {D : Filter (Ck M U A)}
include h

theorem measure_df (s : Ultra (target U c.k) D) :
    Df (Second H) (fun p : Fn (Second H) (Twice H A) Prop =>
      ∀ᶠ a in Filter.map (across (H := H)) D, p a) := by
  let Z := Fn M (A × c.Cond) Prop
  let R (t : Ck M U Z) (x : Ck M U A) := ∃ q, Gm U q ∧ (dn t) (dn x,q)
  have f : Df (Ext M U) (fun z : Ck M U Z × Ck M U A => R z.1 z.2) :=
    Df.gen₂ (S := fun (t : Fn M (A × c.Cond) Prop) x q => t (x,q)) (by fun_prop)
  have g := h.up_rel (R := R) f
  have j := h.up_pred (s.eventually (p := R) f)
  have d : Df (Second H) (fun p : Fn (Second H) (Twice H A) Prop =>
      ∃ t : Twice H Z, (∀ᶠ x in D, R (down t) x) ∧
        ∀ x : Twice H A, R (down t) (down x) → p x) := by
    refine Df.ex (Df.and (j.comp Df.snd') (Df.all (Df.imp ?_ ?_)))
    · exact g.comp ((Df.snd Df.fst').pair Df.snd')
    · exact (Df.fst Df.fst').app Df.snd'
  refine d.congrP fun p => ⟨?_,?_⟩
  · intro l
    obtain ⟨T,_,w⟩ := exists_name (h.down_pred p.df)
    exact ⟨up (up T),(show ∀ᶠ x in D, p (across x) from l).mono
      (fun x z => (w (dn x)).mp z),fun x z => (w (dn (dn x))).mpr z⟩
  · rintro ⟨t,l,v⟩
    exact l.mono fun x z => v (across x) z

theorem ultra (e : NoFold U c.k) (s : Ultra (target U c.k) D) :
    Ultra (finalK H) (Filter.map (across (H := H)) D) := by
  let := s.ne
  refine ⟨inferInstance,h.measure_df s,fun _ d => s.split _ (h.down_pred d),?_⟩
  intro I _ _ l p d v
  rcases isEmpty_or_nonempty I with w|w
  · exact Eventually.of_forall fun _ i => (w.false i).elim
  obtain ⟨b,t⟩ := cover_twice h.nf l
  obtain ⟨g,dg,j⟩ := t.surj
  have a := s.meet (e _ (Ic.below_lt b)) (fun y x => p (g (across y)) (across x))
    (h.down_rel (R := fun y x => p (g y) x)
      (d.comp (f := fun z : Twice H (Below b) × Twice H A => (g z.1,z.2)) (by fun_prop)))
    (fun _ => v _)
  refine a.mono fun x r i => ?_
  obtain ⟨y,rfl⟩ := j i
  exact r (down y)

end Factor
end
end Puente.Prepare.Schedule
