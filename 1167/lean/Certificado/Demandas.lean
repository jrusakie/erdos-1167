import Certificado.Cruce

/-! Small requests for coordinates are coded in the ground model. -/
namespace Puente
open StdTypes Tuples
noncomputable section
variable {M A B Z : Type} [SetModel M] [Cod M A] [Small M A] [Cod M B] [Small M B]
  [Cod M Z] {k : Ic M}

theorem num_prod {p : A → Prop} {q : B → Prop} (a : k.Inacc)
    (d : Df M p) (e : Df M q) (l : num M p < k) (s : num M q < k) :
    num M (fun z : A × B => p z.1 ∧ q z.2) < k := by
  have : Fact (Df M p) := ⟨d⟩
  have : Fact (Df M q) := ⟨e⟩
  rw [num_sub] at l s
  refine (num_range (p := fun _ => True) (by fun_prop) (by fun_prop)
    (f := fun z : {x // p x} × {y // q y} => (z.1.val,z.2.val)) (by fun_prop) ?_).trans_lt
    (num_all.trans_lt (a.prod l s))
  exact fun z h => ⟨(⟨z.1,h.1⟩,⟨z.2,h.2⟩),trivial,rfl⟩

namespace Cohen

omit [Small M A] in
@[fun_prop] theorem within_df {t : Z → Triple A} {p : Z → A → Prop} (d : Df M t)
    (e : Df M (fun z : Z × A => p z.1 z.2)) :
    Df M (fun z => Within (p z) (t z)) :=
  Df.finite_all (p := fun z i => p z (t z i)) (fun _ =>
    e.comp (Df.id.pair (d.tuple_get (Df.const _))))

theorem num_within {p : A → Prop} (a : k.Inacc) (d : Df M p) (l : num M p < k) :
    num M (Within p) < k := by
  have : Fact (Df M p) := ⟨d⟩
  rw [num_sub] at l
  let v := max (Ic.omega M) (Ic.mk M {x // p x})
  have s : v < k := max_lt a.uncountable l
  refine (num_range (p := fun _ => True) (by fun_prop) (by fun_prop)
    (f := fun z : Triple {x // p x} => Subtype.val ∘ z)
    (Df.id.postcompose (by fun_prop)) ?_).trans_lt
    (num_all.trans_lt ((tuple_le (le_max_left _ _) (le_max_right _ _) 3).trans_lt s))
  exact fun t h => ⟨fun i => ⟨t i,h i⟩,trivial,rfl⟩

variable [LinearOrder A] [IWO M A]

omit [Small M A] [IWO M A] [LinearOrder A] in
@[fun_prop] theorem add_df {p : Z → A → Prop} {x y : Z → A} (d : Df M x) (e : Df M y)
    (f : Df M (fun z => p z (y z))) : Df M (fun z => add (p z) (x z) (y z)) := 
  Df.or (Df.eq e d) f

omit [IWO M A] [LinearOrder A] in
theorem num_add {p : A → Prop} (a : k.Inacc) (d : Df M p) (l : num M p < k) (x : A) :
    num M (add p x) < k :=
  num_union a.uncountable (by fun_prop) d ((num_single x).trans_lt a.uncountable) l

omit [Small M A] [IWO M A] in
@[fun_prop] theorem move_df {t : Z → Triple A} {x y : Z → A} (d : Df M x) (e : Df M y)
    (f : Df M t) : Df M (fun z => move (x z) (y z) (t z)) := by
  apply Df.tuple
  intro i
  have g : Df M (fun z => t z i) := f.tuple_get (Df.const _)
  simp only [move,Function.comp_apply,changeAt]
  fun_prop

abbrev Task (k : Ic M) (A : Type) := Triple A × k.V

def Demand (p : A → Prop) (b : k.V) (t : Task k A) := Within p t.1 ∧ t.2 < b

omit [IWO M A] [LinearOrder A] in
theorem num_demand {p : A → Prop} (a : k.Inacc) (d : Df M p) (l : num M p < k) (b : k.V) :
    num M (Demand p b) < k :=
  num_prod a (by fun_prop) (by fun_prop) (num_within a d l) (Ic.V_lt b)

end Cohen
end
end Puente
