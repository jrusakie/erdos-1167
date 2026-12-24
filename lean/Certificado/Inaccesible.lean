import Certificado.Semillas

/-! No assumption that the interpreted natural numbers are standard. -/
namespace Puente
open Filter
noncomputable section
variable {M A B : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  {D : Filter A} {k : Ic M}

structure Ic.Inacc (k : Ic M) : Prop extends k.Regular where
  uncountable : omega M < k
  limit : ∀ i : Ic M, i < k → i.exp < k

namespace Ultra

theorem agree (u : Ultra k D) (lt : Ic.mk M B < k) {f : A → Fn M B Prop} (d : Df M f) :
    ∃ b, ∀ᶠ a in D, f a = b := by
  let g : Fn M B Prop := ⟨fun i => ∀ᶠ a in D, f a i,
    u.eventually (p := fun i a => f a i) (by fun_prop)⟩
  have h : ∀ᶠ a in D, ∀ i, f a i ↔ g i := by
    refine u.meet lt _ (by fun_prop) fun i => ?_
    rcases u.split (fun a => f a i) (by fun_prop) with he|he
    · exact he.mono fun _ ha => iff_of_true ha he
    · have h' : ¬g i := (u.neg (p := fun a => f a i) (by fun_prop)).mp he
      exact he.mono fun _ ha => iff_of_false ha h'
  exact ⟨g,h.mono fun _ ha => Fn.ext' fun i => propext (ha i)⟩

theorem inacc (u : Ultra k D) (h : Ic.omega M < k) {f : A → k.V} (df : Df M f)
    (tail : ∀ b, ∀ᶠ a in D, b < f a) : k.Inacc := by
  let := u.ne
  refine ⟨⟨h.le,le_antisymm k.cf_le (le_of_not_gt ?_)⟩,h,?_⟩
  · intro l
    obtain ⟨g,dg,cg⟩ := Ic.cofinal_map h.le
    have hg := u.meet ((Ic.mk_V k.cf).trans_lt l) (fun i a => g i < f a)
      (by fun_prop) fun i => tail (g i)
    obtain ⟨a,ha⟩ := hg.exists
    obtain ⟨i,hi⟩ := cg (f a)
    exact (ha i).not_ge hi
  · intro i hi
    have e : i.exp = Ic.mk M (Fn M i.V Prop) := by rw [← Ic.exp_mk,Ic.mk_V]
    rw [e,← Ic.mk_V k,Ic.mk_lt]
    rintro ⟨g,dg,inj⟩
    obtain ⟨b,hb⟩ := u.agree ((Ic.mk_V i).trans_lt hi) (dg.comp df)
    obtain ⟨a,ha⟩ := hb.exists
    obtain ⟨x,hx,l⟩ := (hb.and (tail (f a))).exists
    exact l.ne (inj (ha.trans hx.symm))

end Ultra

theorem Super.inacc (u : Super k) : k.Inacc := by
  obtain ⟨D,s⟩ := u.on k.V
  obtain ⟨_,df,_,tail⟩ := s.seed u.uncountable.le
  exact s.inacc u.uncountable df tail

namespace Ic.Inacc

theorem prod (h : k.Inacc) (a : Ic.mk M A < k) (b : Ic.mk M B < k) :
    Ic.mk M (A × B) < k :=
  (Ic.pair_le (le_max_left (Ic.omega M) (max (Ic.mk M A) (Ic.mk M B)))
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
    (max_lt h.uncountable (max_lt a b))

theorem fn (h : k.Inacc) (a : Ic.mk M A < k) (b : Ic.mk M B < k) :
    Ic.mk M (Fn M A B) < k :=
  (Ic.fn_le (le_max_left (Ic.omega M) (max (Ic.mk M A) (Ic.mk M B)))
    ((le_max_left _ _).trans (le_max_right _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (Ic.lt_exp _).le)).trans_lt
    (h.limit _ (max_lt h.uncountable (max_lt a b)))

end Ic.Inacc
end
end Puente
