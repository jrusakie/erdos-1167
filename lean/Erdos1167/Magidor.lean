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
  rw [hγ]; exact hi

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

variable {C}

theorem Cnd.le_def {α : WithTop L} {p q : C.Cnd α} : p ≤ q ↔ q.s ⊆ p.s ∧ p.A ⊆ q.A := Iff.rfl

/-! ### Cutting a condition at one of its points, and gluing -/

/-- The part of `p` below its point `a`. -/
def Cnd.low {α : WithTop L} (p : C.Cnd α) (a : L) (ha : a ∈ p.s) : C.Cnd (a : WithTop L) where
  s := p.s.filter (· < a)
  A := {γ ∈ p.A | γ < a}
  adm := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro γ hγ
      rw [Finset.coe_filter] at hγ
      exact ⟨p.adm.sub hγ.1, hγ.2⟩
    · exact fun γ hγ => WithTop.coe_lt_coe.2 hγ.2
    · exact ((p.adm.big' a ha).inter (big_below _)).mono fun γ hγ => ⟨hγ.1, WithTop.coe_lt_coe.1 hγ.2⟩
    · intro b hb
      rw [Finset.mem_filter] at hb
      exact ((p.adm.big' b hb.1).inter (big_below _)).mono fun γ hγ =>
        ⟨hγ.1, (WithTop.coe_lt_coe.1 hγ.2).trans hb.2⟩
    · rintro γ ⟨hγ, hγa⟩ hγs
      have hγs' : γ ∉ p.s := fun h => hγs (Finset.mem_filter.2 ⟨h, hγa⟩)
      obtain ⟨β, ⟨h1, h2, h3⟩, h4⟩ := p.adm.ord γ hγ hγs'
      have hβ : β ≤ (a : WithTop L) := h3 a ha hγa
      refine ⟨β, ⟨?_, h2, fun b hb hγb => h3 b (Finset.mem_filter.1 hb).1 hγb⟩, h4⟩
      rcases h1 with rfl | ⟨b, hb, rfl⟩
      · exact absurd (p.adm.lt a (p.adm.sub ha)) (not_lt.2 hβ)
      · rcases (WithTop.coe_le_coe.1 hβ).eq_or_lt with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨b, Finset.mem_filter.2 ⟨hb, hlt⟩, rfl⟩

/-- The part of `p` above `a`. -/
def Cnd.up {α : WithTop L} (p : C.Cnd α) (a : L) (ha : (a : WithTop L) < α) : C.Cnd α where
  s := p.s.filter (a < ·)
  A := {γ ∈ p.A | a < γ}
  adm := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro γ hγ
      rw [Finset.coe_filter] at hγ
      exact ⟨p.adm.sub hγ.1, hγ.2⟩
    · exact fun γ hγ => p.adm.lt γ hγ.1
    · exact (p.adm.big.inter (big_tail ha)).mono fun γ hγ => hγ
    · intro b hb
      rw [Finset.mem_filter] at hb
      exact ((p.adm.big' b hb.1).inter (big_tail (WithTop.coe_lt_coe.2 hb.2))).mono fun γ hγ => hγ
    · rintro γ ⟨hγ, hγa⟩ hγs
      have hγs' : γ ∉ p.s := fun h => hγs (Finset.mem_filter.2 ⟨h, hγa⟩)
      obtain ⟨β, ⟨h1, h2, h3⟩, h4⟩ := p.adm.ord γ hγ hγs'
      refine ⟨β, ⟨?_, h2, fun b hb hγb => h3 b (Finset.mem_filter.1 hb).1 hγb⟩, h4⟩
      rcases h1 with rfl | ⟨b, hb, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨b, Finset.mem_filter.2 ⟨hb, hγa.trans (WithTop.coe_lt_coe.1 h2)⟩, rfl⟩

variable (C) in
/-- The condition with no points and with the measure one set `X`, above `a`. -/
def top {α : WithTop L} (a : L) (ha : (a : WithTop L) < α) (X : Set L) (hX : C.Big α X) : C.Cnd α where
  s := ∅
  A := {γ ∈ X | a < γ ∧ (γ : WithTop L) < α ∧ (C.o γ : WithTop I) < C.O α}
  adm := by
    refine ⟨by simp, fun γ hγ => hγ.2.2.1, ?_, by simp, ?_⟩
    · exact (hX.inter ((big_tail ha).inter ((big_below α).inter (big_order α)))).mono fun γ hγ => hγ
    · exact fun γ hγ _ => ⟨α, ⟨Or.inl rfl, hγ.2.2.1, by simp⟩, hγ.2.2.2⟩

/-- `q` below `a`, then `a`, then `u` above `a`. -/
def join {α : WithTop L} {a : L} (ha : (a : WithTop L) < α) (q : C.Cnd (a : WithTop L)) (u : C.Cnd α)
    (hu : ∀ γ ∈ u.A, a < γ) : C.Cnd α where
  s := insert a (q.s ∪ u.s)
  A := insert a (q.A ∪ u.A)
  adm := by
    have hq : ∀ γ ∈ q.A, γ < a := fun γ hγ => WithTop.coe_lt_coe.1 (q.adm.lt γ hγ)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert, Finset.coe_union]
      exact insert_subset_insert (union_subset_union q.adm.sub u.adm.sub)
    · rintro γ (rfl | hγ | hγ)
      · exact ha
      · exact (q.adm.lt γ hγ).trans ha
      · exact u.adm.lt γ hγ
    · exact u.adm.big.mono fun γ hγ => Or.inr (Or.inr hγ)
    · intro b hb
      rw [Finset.mem_insert, Finset.mem_union] at hb
      rcases hb with rfl | hb | hb
      · exact q.adm.big.mono fun γ hγ => Or.inr (Or.inl hγ)
      · exact (q.adm.big' b hb).mono fun γ hγ => Or.inr (Or.inl hγ)
      · exact (u.adm.big' b hb).mono fun γ hγ => Or.inr (Or.inr hγ)
    · intro γ hγ hγs
      rw [Finset.mem_insert, Finset.mem_union, not_or, not_or] at hγs
      rcases hγ with rfl | hγ | hγ
      · exact absurd rfl hγs.1
      · obtain ⟨β, ⟨h1, h2, h3⟩, h4⟩ := q.adm.ord γ hγ hγs.2.1
        have hβ : β ≤ (a : WithTop L) := by
          rcases h1 with rfl | ⟨b, hb, rfl⟩
          · exact le_rfl
          · exact (q.adm.lt b (q.adm.sub hb)).le
        refine ⟨β, ⟨?_, h2, ?_⟩, h4⟩
        · rcases h1 with rfl | ⟨b, hb, rfl⟩
          · exact Or.inr ⟨a, by simp, rfl⟩
          · exact Or.inr ⟨b, by simp [hb], rfl⟩
        · intro b hb hγb
          rw [Finset.mem_insert, Finset.mem_union] at hb
          rcases hb with rfl | hb | hb
          · exact hβ
          · exact h3 b hb hγb
          · exact hβ.trans (WithTop.coe_le_coe.2 (hu b (u.adm.sub hb)).le)
      · obtain ⟨β, ⟨h1, h2, h3⟩, h4⟩ := u.adm.ord γ hγ hγs.2.2
        refine ⟨β, ⟨?_, h2, ?_⟩, h4⟩
        · rcases h1 with rfl | ⟨b, hb, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨b, by simp [hb], rfl⟩
        · intro b hb hγb
          rw [Finset.mem_insert, Finset.mem_union] at hb
          rcases hb with rfl | hb | hb
          · exact absurd hγb (hu γ hγ).asymm
          · exact absurd (hγb.trans (hq b (q.adm.sub hb))) (hu γ hγ).asymm
          · exact h3 b hb hγb

theorem top_gt {α : WithTop L} {a : L} {ha : (a : WithTop L) < α} {X : Set L} {hX : C.Big α X} :
    ∀ γ ∈ (C.top a ha X hX).A, a < γ := fun _ hγ => hγ.2.1

theorem up_gt {α : WithTop L} {p : C.Cnd α} {a : L} {ha : (a : WithTop L) < α} :
    ∀ γ ∈ (p.up a ha).A, a < γ := fun _ hγ => hγ.2

/-- The conditions with the point `a` form a product. -/
theorem le_join_iff {α : WithTop L} {a : L} {ha : (a : WithTop L) < α} {q : C.Cnd (a : WithTop L)}
    {u : C.Cnd α} {hu : ∀ γ ∈ u.A, a < γ} {p : C.Cnd α} :
    p ≤ join ha q u hu ↔ ∃ h : a ∈ p.s, p.low a h ≤ q ∧ p.up a ha ≤ u := by
  have hq : ∀ γ ∈ q.A, γ < a := fun γ hγ => WithTop.coe_lt_coe.1 (q.adm.lt γ hγ)
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : insert a (q.s ∪ u.s) ⊆ p.s := h1
    have h2' : p.A ⊆ insert a (q.A ∪ u.A) := h2
    refine ⟨h1' (Finset.mem_insert_self _ _), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro b hb
      exact Finset.mem_filter.2 ⟨h1' (by simp [hb]), hq b (q.adm.sub hb)⟩
    · rintro γ ⟨hγ, hγa⟩
      rcases h2' hγ with rfl | h | h
      · exact absurd hγa (lt_irrefl _)
      · exact h
      · exact absurd hγa (hu γ h).asymm
    · intro b hb
      exact Finset.mem_filter.2 ⟨h1' (by simp [hb]), hu b (u.adm.sub hb)⟩
    · rintro γ ⟨hγ, hγa⟩
      rcases h2' hγ with rfl | h | h
      · exact absurd hγa (lt_irrefl _)
      · exact absurd hγa (hq γ h).asymm
      · exact h
  · rintro ⟨h, ⟨h1, h2⟩, h3, h4⟩
    refine ⟨?_, ?_⟩
    · intro b hb
      change b ∈ insert a (q.s ∪ u.s) at hb
      rw [Finset.mem_insert, Finset.mem_union] at hb
      rcases hb with rfl | hb | hb
      · exact h
      · exact (Finset.mem_filter.1 (h1 hb)).1
      · exact (Finset.mem_filter.1 (h3 hb)).1
    · intro γ hγ
      rcases lt_trichotomy γ a with hlt | rfl | hlt
      · exact Or.inr (Or.inl (h2 ⟨hγ, hlt⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (h4 ⟨hγ, hlt⟩))

end CoherentSeq
end Erdos1167
