import Erdos1167.Names
import Erdos1167.Coherent

/-!
# T4: Magidor's forcing, definitions

Magidor's forcing for a coherent sequence of normal ultrafilters, presented as the set of all pairs `(s, A)`:
`s` is the finite set of points already chosen, `A ⊇ s` is the set of the points that are still allowed.
The order is `(s', A') ≤ (s, A) ↔ s ⊆ s' ∧ A' ⊆ A`. A condition forces `s ⊆ C ⊆ A` for the generic club `C`.
An ordinal `α ≤ lam` is an element of `WithTop L`, and `lam` is `⊤`.
-/

open Cardinal Set
universe u
namespace Erdos1167

namespace CoherentSeq
variable {L I : Type u} [LinearOrder L] [LinearOrder I] (C : CoherentSeq L I)

/-- The order of an ordinal `≤ lam`. -/
abbrev O (α : WithTop L) : WithTop I := α.map C.o

/-- `A` has measure one for all measures on `α`; every `A` does if `α` has order `0`. -/
def Big (α : WithTop L) (A : Set L) : Prop := ∀ i : I, (i : WithTop I) < C.O α → A ∈ C.U α i

variable {C}

theorem Big.mono {α : WithTop L} {A B : Set L} (h : C.Big α A) (hAB : A ⊆ B) : C.Big α B :=
  fun i hi => Filter.mem_of_superset (h i hi) hAB

theorem Big.inter {α : WithTop L} {A B : Set L} (h : C.Big α A) (h' : C.Big α B) : C.Big α (A ∩ B) :=
  fun i hi => Filter.inter_mem (h i hi) (h' i hi)

theorem big_below (α : WithTop L) : C.Big α {γ : L | (γ : WithTop L) < α} := fun _ hi => C.below hi

theorem big_tail {α : WithTop L} {b : L} (hb : (b : WithTop L) < α) : C.Big α {γ : L | b < γ} :=
  fun _ hi => C.tail hi b hb

theorem big_order (α : WithTop L) : C.Big α {γ : L | (C.o γ : WithTop I) < C.O α} := by
  intro i hi
  filter_upwards [C.order hi] with γ hγ
  change C.o γ = i at hγ
  rw [mem_ofPred_eq, hγ]; exact hi

theorem big_iInter {α : WithTop L} {ι : Type u} (hι : (∃ i : I, (i : WithTop I) < C.O α) → #ι < cardBelow α)
    {A : ι → Set L} (hA : ∀ j, C.Big α (A j)) : C.Big α (⋂ j, A j) := by
  intro i hi
  have := C.complete hi
  exact (Filter.cardinal_iInter_mem (hι ⟨i, hi⟩)).2 fun j => hA j i hi

theorem big_diag {α : WithTop L} {B : L → Set L} (hB : ∀ b : L, (b : WithTop L) < α → C.Big α (B b)) :
    C.Big α {γ : L | ∀ b < γ, γ ∈ B b} :=
  fun i hi => C.normal hi B fun b hb => hB b hb i hi

/-- If `A` has measure one on `α`, then `A ∩ γ` has measure one on `γ`, for almost all `γ < α`. -/
theorem Big.reflect {α : WithTop L} {A : Set L} (h : C.Big α A) :
    C.Big α {γ : L | C.Big (γ : WithTop L) A} := by
  intro i hi
  have hI : #{j : I // j < i} < cardBelow α :=
    (mk_subtype_le _).trans_lt ((cantor _).trans (C.large hi))
  have hc := C.complete hi
  have h1 : ∀ᶠ γ : L in (C.U α i : Filter L), ∀ j : {j : I // j < i}, A ∈ C.U (γ : WithTop L) j.1 :=
    (Filter.eventually_cardinal_forall hI).2 fun j =>
      (C.coherent j.2 hi A).1 (h j.1 ((WithTop.coe_lt_coe.2 j.2).trans hi))
  filter_upwards [h1, C.order hi] with γ h2 h3 j hj
  change C.o γ = i at h3
  have : j < i := by simpa [CoherentSeq.O, h3] using hj
  exact h2 ⟨j, this⟩

/-! ### Conditions -/

variable (C)

/-- `β` is the next element of `s ∪ {α}` above `γ`. -/
def Next (s : Finset L) (α : WithTop L) (γ : L) (β : WithTop L) : Prop :=
  (β = α ∨ ∃ b ∈ s, β = (b : WithTop L)) ∧ (γ : WithTop L) < β ∧ ∀ b ∈ s, γ < b → β ≤ (b : WithTop L)

/-- `(s, A)` is a condition of Magidor's forcing at `α`: `s ⊆ A ⊆ α`, the set `A` has measure one at `α` and
at all points of `s`, and a point of `A ∖ s` has smaller order than the next element of `s ∪ {α}`. -/
structure Adm (α : WithTop L) (s : Finset L) (A : Set L) : Prop where
  sub : (s : Set L) ⊆ A
  lt : ∀ γ ∈ A, (γ : WithTop L) < α
  big : C.Big α A
  big' : ∀ b ∈ s, C.Big (b : WithTop L) A
  ord : ∀ γ ∈ A, γ ∉ s → ∃ β, Next s α γ β ∧ (C.o γ : WithTop I) < C.O β

/-- Magidor's forcing at `α`. A lower part with largest point `a` is given by a condition at `a`. -/
@[ext] structure Cnd (α : WithTop L) where
  s : Finset L
  A : Set L
  adm : C.Adm α s A

instance (α : WithTop L) : Preorder (C.Cnd α) where
  le p q := q.s ⊆ p.s ∧ p.A ⊆ q.A
  le_refl p := ⟨Finset.Subset.refl _, Subset.rfl⟩
  le_trans p q r h h' := ⟨h'.1.trans h.1, h.2.trans h'.2⟩

end CoherentSeq
end Erdos1167
