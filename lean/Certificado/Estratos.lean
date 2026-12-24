import Certificado.Puntos

/-! Local maximal families of measures. This is the double recursion
of SCAux in the original development, over internal well-orders. -/
namespace Puente.Mag
noncomputable section
variable {M A : Type} [SetModel M] [Cod M A] {k χ : Ic M}

abbrev Layers (k χ : Ic M) := Fn M (Point k) (χ.V × Family k χ)

def Level (f : Layers k χ) (i : χ.V) (V : Family k χ) (U : Weight k) : Prop :=
  Likes U (fun x => (f x).1 = i) ∧ ∀ j, j < i → ∀ X : Sub k,
    (V j X ↔ Likes U (fun x => (f x).2 j X))

def Good (f : Layers k χ) (x : Point k) (i : χ.V) (V : Family k χ) : Prop :=
  ∀ j, j < i → NM χ x (V j) ∧ Level f j V (V j)

def Last (f : Layers k χ) (x : Point k) (i : χ.V) (V : Family k χ) : Prop :=
  Good f x i V ∧ ¬∃ U, NM χ x U ∧ Level f i V U

def Ready (f : Layers k χ) :=
  ∀ x, Good f x (f x).1 (f x).2 ∧ ((∃ i V, Last f x i V) → Last f x (f x).1 (f x).2)

def AllLevels (f : Layers k χ) (x : Point k) (V : Family k χ) :=
  ∀ i, NM χ x (V i) ∧ Level f i V (V i)

section
variable {f g : Layers k χ} {x : Point k} {i : χ.V} {V : Family k χ} {U : Weight k}

theorem Level.replace (eq : ∀ y, y < x → f y = g y) (n : NM χ x U)
    (l : Level f i V U) : Level g i V U := by
  constructor
  · exact (n.valid.agree (by fun_prop) (by fun_prop) n.lt (fun y hy => by rw [eq y hy])).mp l.1
  intro j hj X
  exact (l.2 j hj X).trans (n.valid.agree (by fun_prop) (by fun_prop) n.lt
    (fun y hy => by rw [eq y hy]))

theorem Good.replace (eq : ∀ y, y < x → f y = g y) (h : Good f x i V) : Good g x i V :=
  fun j l => ⟨(h j l).1,(h j l).2.replace eq (h j l).1⟩

theorem Last.replace (eq : ∀ y, y < x → f y = g y) (h : Last f x i V) : Last g x i V :=
  ⟨h.1.replace eq,fun ⟨_,n,l⟩ => h.2 ⟨_,n,l.replace (fun y p => (eq y p).symm) n⟩⟩

end

def emptyWeight (k : Ic M) : Weight k := ⟨fun _ => False,by fun_prop⟩
def emptyFamily (k χ : Ic M) : Family k χ := ⟨fun _ => emptyWeight k,by fun_prop⟩

theorem layers (k : Ic M) (hi : Ic.omega M ≤ χ) : ∃ f : Layers k χ, Ready f := by
  have := χ.V_pos hi
  obtain ⟨m,_,hm⟩ := IWO.min (M := M) (p := fun _ : χ.V => True) (by fun_prop) ⟨this.some,trivial⟩
  let R (x : Point k) (f : Layers k χ) (v : χ.V × Family k χ) :=
    Good f x v.1 v.2 ∧ ((∃ i V, Last f x i V) → Last f x v.1 v.2)
  refine (IWO.wo (M := M) (α := Point k)).history (m,emptyFamily k χ)
    (R := R) (by unfold R Last Good Level; fun_prop) ?_ ?_
  · rintro x f g eq v ⟨a,b⟩
    refine ⟨a.replace eq,?_⟩
    rintro ⟨i,V,l⟩
    exact (b ⟨i,V,l.replace (fun y hy => (eq y hy).symm)⟩).replace eq
  · intro x f _
    by_cases h : ∃ i V, Last f x i V
    · obtain ⟨i,V,l⟩ := h
      exact ⟨(i,V),l.1,fun _ => l⟩
    exact ⟨(m,emptyFamily k χ),fun j l => (l.not_ge (hm _ trivial)).elim,fun e => (h e).elim⟩

theorem all_levels {f : Layers k χ} {x : Point k} (h : ¬∃ i V, Last f x i V) :
    ∃ V, AllLevels f x V := by
  refine (IWO.wo (M := M) (α := χ.V)).history (emptyWeight k)
    (R := fun i V U => NM χ x U ∧ Level f i V U) (by unfold Level; fun_prop) ?_ ?_
  · rintro i p q e U ⟨m,u,v⟩
    exact ⟨m,u,fun j l X => by rw [← e j l]; exact v _ l X⟩
  · intro i p r
    by_contra e
    exact h ⟨i,p,r,e⟩

end
end Puente.Mag
