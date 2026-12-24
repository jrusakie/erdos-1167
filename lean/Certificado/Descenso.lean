import Certificado.Proteccion

/-! Inaccessibility descends through a complete projection. The proof
uses only coded relations between old types, including for singularity. -/
namespace Puente
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section

variable {M A : Type} [SetModel M] [Cod M A] [Small M A] {k : Ic M}

theorem num_union {p q : A → Prop} (hi : Ic.omega M < k) (dp : Df M p) (dq : Df M q)
    (hp : num M p < k) (hq : num M q < k) : num M (fun x => p x ∨ q x) < k :=
  (num_or (le_max_left (Ic.omega M) (max (num M p) (num M q))) dp dq
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
    (max_lt hi (max_lt hp hq))

theorem num_single (x : A) : num M (fun y => y = x) ≤ Ic.omega M :=
  (bound_num (p := fun y => y = x) (by fun_prop) (Df.const (Om.zero (M := M)))
    (fun _ e _ g _ => e.trans g.symm)).trans_eq (Ic.mk_el _)

theorem Ic.le_small (hi : Ic.omega M < k) (x : k.V) : num M (fun y => y ≤ x) < k := by
  rw [num_eq (q := fun y => y < x ∨ y = x) fun _ => le_iff_lt_or_eq]
  exact num_union hi (by fun_prop) (by fun_prop) (Ic.V_lt x) ((num_single x).trans_lt hi)

end
end Puente
namespace Puente.Prepare.Schedule
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M B : Type} [SetModel M] [Cod M B] [Small M B] {c : Schedule M}
  {U : GenericFilter c.Cond} [Fact (Gen M U)] {F : GenericFilter c.Low} [Fact (Gen M F)]

namespace Projects

theorem limit' (h : Projects U F) (e : NoFold U c.k) (a : (target U c.k).Inacc)
    (l : Ic.mk M B < c.k) : (Ic.mk (Ext M F) (Ck M F B)).exp < target F c.k := by
  have b := a.limit _ (e B l)
  rw [Ic.exp_mk,target,Ic.mk_lt] at b ⊢
  rintro ⟨f,df,i⟩
  let R (x : Ck M U c.k.V) (y : Ck M U B) := f (up (dn x)) (up (dn y))
  have d : Df (Ext M U) (fun z : Ck M U c.k.V × Ck M U B => R z.1 z.2) :=
    h.rel (R := fun x y => f x y) (by fun_prop)
  refine b ⟨fun x => ⟨R x,d.sec x⟩,Df.lam d _,fun x y g => ?_⟩
  have w : f (up (dn x)) = f (up (dn y)) :=
    Fn.ext' fun z => congrArg (fun u : Fn (Ext M U) (Ck M U B) Prop => u (up (dn z))) g
  exact Ck.ext (congrArg (Ck.dn (M := M) (G := F)) (i w))

theorem regular (h : Projects U F) (e : NoFold U c.k) (a : (target U c.k).Inacc) :
    (target F c.k).Regular := by
  have hi := (h.noFold e).upper c.high.uncountable
  refine ⟨hi.le,le_antisymm (Ic.cf_le _) (le_of_not_gt ?_)⟩
  intro l
  obtain ⟨p,hp,w⟩ := (target F c.k).cof_set
  have : Fact (Df (Ext M F) p) := ⟨p.df⟩
  rw [num_sub] at w
  obtain ⟨b,f,d,i⟩ := cover_any c.high.inf (w.trans_lt l)
  obtain ⟨v,dv,j⟩ := Ic.mk_le.mp (show Ic.mk (Ext M F) (Ck M F c.k.V) ≤
    Ic.mk (Ext M F) (target F c.k).V from (Ic.mk_V _).symm.le)
  let R (z : Ck M F (Below b)) (x : Ck M F c.k.V) :=
    ∃ t : {t // p t}, f t = z ∧ v x ≤ t.val
  have dr : Df (Ext M F) (fun z : Ck M F (Below b) × Ck M F c.k.V => R z.1 z.2) := by
    unfold R; fun_prop
  have s (z : Ck M F (Below b)) : num (Ext M F) (R z) < target F c.k := by
    by_cases t : ∃ t, f t = z
    · obtain ⟨y,rfl⟩ := t
      refine (num_inj (dr.sec _) (q' := fun x => x ≤ y.val) (by fun_prop) dv ?_
        (fun _ _ _ _ g => j g)).trans_lt (Ic.le_small hi _)
      rintro x ⟨y',g,u⟩
      exact i g ▸ u
    · exact (num_empty (fun _ ⟨u,g,_⟩ => t ⟨u,g⟩) _).trans_lt hi
  have t := num_cover_lt (M := Ext M U) a.uncountable
    (p := fun _ : Ck M U (Below b) => True) (q := fun _ : Ck M U c.k.V => True)
    (by fun_prop) (by fun_prop) (R := fun z x => R (up (dn z)) (up (dn x)))
    (h.rel (R := R) dr) (by rw [num_all,a.eq]; exact e _ (Ic.below_lt b))
    (fun z _ => h.short e (dr.sec _) (s (up (dn z)))) (fun x _ => by
      obtain ⟨y,hy,r⟩ := hp (v (up (dn x)))
      exact ⟨up (dn (f ⟨y,hy⟩)),trivial,⟨y,hy⟩,rfl,r⟩)
  rw [num_all] at t
  exact lt_irrefl _ t

theorem high [Countable M] (h : Projects U F) (u : Super c.k) : (target F c.k).Inacc := by
  have e := protected_full U u
  have a := critical U u
  refine ⟨h.regular e a,(h.noFold e).upper c.high.uncountable,fun i l => ?_⟩
  obtain ⟨b,g⟩ := cover_any c.high.inf ((Ic.mk_V i).trans_lt l)
  exact (Ic.exp_mono ((Ic.mk_V i).symm.trans_le (Ic.mk_le.mpr g))).trans_lt
    (h.limit' e a (Ic.below_lt b))

end Projects
end
end Puente.Prepare.Schedule
