import Certificado.Potencias

/-! Counting small internal subsets and their repetitions. -/
namespace Puente
open StdTypes Set
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] [Small M A] {v t : Ic M}

def Fits (v : Ic M) (D : A → Prop) (F : Fn M A Prop) :=
  num M F ≤ v ∧ ∀ x, F x → D x

theorem cover_code (hi : Ic.omega M ≤ v) {D : A → Prop} [d : Fact (Df M D)]
    (F : Fn M A Prop) (s : Fits v D F) (ne : ∃ x, F x) :
    ∃ g : Fn M v.V {x // D x}, ∀ x, F x ↔ ∃ i, (g i).val = x := by
  obtain ⟨j,hj⟩ := num_bound_V F.df hi s.1
  obtain ⟨a,ha⟩ := ne
  obtain ⟨g,dg,hg⟩ := choice (M := M)
    (R := fun i (y : {x // D x}) => F y.val ∧ ∀ x, F x → j x = i → y.val = x)
    (by fun_prop) (by
      intro i
      by_cases h : ∃ x, F x ∧ j x = i
      · obtain ⟨x,hx,rfl⟩ := h
        exact ⟨⟨x,s.2 _ hx⟩,hx,fun y hy e => hj _ hx _ hy e.symm⟩
      · exact ⟨⟨a,s.2 _ ha⟩,ha,fun x hx e => (h ⟨x,hx,e⟩).elim⟩)
  refine ⟨⟨g,dg⟩,fun x => ⟨fun hx => ⟨j x,(hg (j x)).2 x hx rfl⟩,?_⟩⟩
  rintro ⟨i,rfl⟩
  exact (hg i).1

theorem count_codes (hi : Ic.omega M ≤ v) {D : A → Prop} [d : Fact (Df M D)] :
    num M (Fits v D) ≤ (Ic.mk M (Fn M v.V {x // D x})).plus := by
  let G (g : Fn M v.V {x // D x}) : Fn M A Prop :=
    ⟨fun x => ∃ i, (g i).val = x,by fun_prop⟩
  have dg : Df M G := by unfold G; apply Df.lam; fun_prop
  let S (F : Fn M A Prop) := Fits v D F ∧ ∃ x, F x
  have dD := d.out
  have ds : Df M S := by unfold S Fits; fun_prop
  have small : num M S ≤ Ic.mk M (Fn M v.V {x // D x}) := by
    refine (num_range (p := fun _ => True) (by fun_prop) ds dg ?_).trans_eq num_all
    intro F h
    obtain ⟨g,hg⟩ := cover_code hi F h.1 h.2
    exact ⟨g,trivial,Fn.ext' (fun x => propext (hg x).symm)⟩
  refine (num_one_more (by unfold Fits; fun_prop) ds (⟨fun _ => False,by fun_prop⟩ : Fn M A Prop)
    ?_).trans (Ic.plus_mono small)
  intro F h
  by_cases ne : ∃ x, F x
  · exact .inr ⟨h,ne⟩
  · push Not at ne
    exact .inl (Fn.ext' fun x => propext (iff_false_intro (ne x)))

/-- The arithmetic input to the regular-domain lemma. -/
def ShortPowers (t v : Ic M) :=
  ∀ (X : Type) [Cod M X] [Small M X], Ic.mk M X < t → Ic.mk M (Fn M v.V X) < t

variable [Founded M]

theorem repetitions (reg : t.Regular) (hi : Ic.omega M ≤ v) (pow : ShortPowers t v)
    {F : t.V → Fn M A Prop} (df : Df M F) (small : ∀ i, num M (F i) ≤ v)
    (rare : ∀ c, num M (fun i => F i = c) < t)
    {D : A → Prop} (d : Df M D) (s : num M D < t) :
    num M (fun i => ∀ x, F i x → D x) < t := by
  have : Fact (Df M D) := ⟨d⟩
  have h := (count_codes hi (D := D)).trans_lt
    (Ic.plus_lt_infinite reg.inf (pow _ ((num_sub (p := D)).symm.trans_lt s)))
  exact num_cover_reg reg (by unfold Fits; fun_prop) (by fun_prop)
    (R := fun c i => F i = c) (by fun_prop) h (fun c _ => rare c)
    (fun i sub => ⟨F i,⟨small i,sub⟩,rfl⟩)

end
end Puente
