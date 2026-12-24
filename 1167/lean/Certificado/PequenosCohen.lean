import Certificado.CerradoCohen

/-! Exact ground representations of small sets of old elements, even
when their *definition* uses extension parameters. -/
namespace Puente
open OAI.PartitionConsistency.ForcingQuotient
noncomputable section
variable {M A P X : Type} [SetModel M] [Cod M A] [Small M A] [Cod M X] [Small M X]
  [Cod M P] [Small M P] [Preorder P] [DfOrder M P] {k : Ic M}

theorem NoFold.small {G : GenericFilter P} [Fact (Gen M G)]
    (n : NoFold G k) {p : A → Prop} (d : Df M p) (h : num M p < k) :
    num (Ext M G) (fun x : Ck M G A => p (dn x)) < target G k :=
  (num_lift G d).trans_lt (n _ (by rw [Ic.mk_el]; exact h))

namespace Cohen
variable [Countable M] {G : GenericFilter (Cohen k X)} [Fact (Gen M G)]

theorem pull (a : k.Inacc) {p : Ck M G A → Prop} (d : Df (Ext M G) p)
    (l : num (Ext M G) p < target G k) :
    Df M (fun x => p (up x)) ∧ num M (fun x => p (up x)) < k := by
  by_cases e : ∃ x, p x
  · have : Fact (Df (Ext M G) p) := ⟨d⟩
    have : Nonempty {x // p x} := ⟨⟨_,e.choose_spec⟩⟩
    rw [num_sub] at l
    obtain ⟨b,h⟩ := cover_any a.inf l
    obtain ⟨f,df,s⟩ := h.surj
    let F (i : Below b) := dn (f (up i)).val
    have dF : Df M F := old (S := A) G a (Ic.below_lt b)
      ⟨fun i => (f i).val,by fun_prop⟩
    have dp : Df M (fun x => p (up x)) := by
      refine (show Df M (fun x => ∃ i, F i = x) by fun_prop).congrP ?_
      intro x
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := s ⟨up x,hx⟩
        exact ⟨dn i,congrArg (fun y => dn (Subtype.val y)) hi⟩
      rintro ⟨i,rfl⟩
      exact (f (up i)).property
    refine ⟨dp,(num_range (p := fun _ => True) (by fun_prop) dp dF ?_).trans_lt
      (num_all.trans_lt (Ic.below_lt b))⟩
    intro x hx
    obtain ⟨i,hi⟩ := s ⟨up x,hx⟩
    exact ⟨dn i,trivial,congrArg (fun y => dn (Subtype.val y)) hi⟩
  have eq : (fun x => p (up x)) = (fun _ => False) :=
    funext fun _ => propext (iff_false_intro (not_exists.mp e _))
  rw [eq]
  exact ⟨by fun_prop,(num_empty (fun _ => id) _).trans_lt a.uncountable⟩

end Cohen
end
end Puente
