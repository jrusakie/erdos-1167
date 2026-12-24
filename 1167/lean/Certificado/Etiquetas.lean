import Certificado.Patrones

/-!
Each finite word of a fixed length can be recognized by a definable
prefix test. This permits arbitrary labelling of the finite patterns
without coding a nonstandard family of external functions.
-/
namespace Puente
open StdTypes Set
noncomputable section
variable {M A B Z : Type} [SetModel M] [Cod M A] [Cod M B] [Cod M Z]

theorem Df.finite_ex {I : Type} [Finite I] {p : Z → I → Prop}
    (d : ∀ i, Df M (fun z => p z i)) : Df M (fun z => ∃ i, p z i) := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have h (s : Finset I) : Df M (fun z => ∃ i ∈ s, p z i) := by
    induction s using Finset.induction_on with
    | empty => simp; fun_prop
    | @insert a s _ ih =>
      have da := d a
      simp only [Finset.exists_mem_insert]
      exact da.or ih
  simpa using h Finset.univ

theorem Df.finite_all {I : Type} [Finite I] {p : Z → I → Prop}
    (d : ∀ i, Df M (fun z => p z i)) : Df M (fun z => ∀ i, p z i) := by
  have h := (Df.finite_ex (p := fun z i => ¬ p z i) (fun i => (d i).not)).not
  simpa only [not_exists,not_not] using h

namespace Dlt

variable [StableOmega M]

theorem Indexed.label [Finite A] {l : Z → List A} (h : Indexed M l) (g : List A → B)
    {p : Z → Prop} [DecidablePred p] (dp : Df M p) {n : ℕ} (hl : ∀ z, p z → (l z).length = n)
    {f : Z → B} (df : Df M f) : Df M (fun z => if p z then g (l z) else f z) := by
  let R (z : Z) (b : B) := ∃ i : Fin n → A, List.ofFn i <+: l z ∧ b = g (List.ofFn i)
  have rel : Df M (fun z : Z × B => R z.1 z.2) := by
    refine Df.finite_ex (p := fun (z : Z × B) (i : Fin n → A) =>
      List.ofFn i <+: l z.1 ∧ z.2 = g (List.ofFn i)) fun i => ?_
    exact ((h.word (List.ofFn i)).comp (f := fun z : Z × B => z.1) (by fun_prop)).and (by fun_prop)
  refine Df.of_unique (p := fun z b => (p z ∧ R z b) ∨ (¬p z ∧ b = f z))
    (by fun_prop) fun z b => ?_
  by_cases hp : p z
  · simp only [hp,true_and,not_true,false_and,or_false,ite_true]
    constructor
    · rintro ⟨i,l',rfl⟩
      exact congrArg g (l'.eq_of_length (List.length_ofFn.trans (hl z hp).symm))
    · rintro rfl
      have ex : ∃ i : Fin n → A, List.ofFn i = l z := by
        rw [← hl z hp]
        exact ⟨_,List.ofFn_get _⟩
      obtain ⟨i,hi⟩ := ex
      exact ⟨i,by rw [hi],by rw [hi]⟩
  · simp [hp]

end Dlt
end
end Puente
