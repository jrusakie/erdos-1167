import Erdos1167.Names

/-!
# A forcing relation for statements about new functions

`Fm V` is a small language. Its atomic formulas are `f x = s`, where `f` is a (new) function between ground-model sets, and `chk a`, where `a` is a
statement about ground-model objects. There are quantifiers over the elements of ground-model sets (`all`, `ex`) and over functions between ground-model
sets (`allF`, `exF`). `V X S` is the type of the objects over which the variables for functions from `X` to `S` range.

* `Fm.holds`: the usual truth value; the variables are functions.
* `Fm.forced`: the usual definition of `p ⊩ φ`; the variables are families of names. It is a definition in the ground model, by recursion on `φ`.
* `Fm.truth`: the truth lemma. If `G` is a filter that meets the dense sets in the explicit list `φ.sets`, and if the functions are exactly the evaluations of
  the names, then `φ` holds if and only if some `p ∈ G` forces it. More precisely, there are two formulas, one with names and one with functions, and the relation `Rel` says that they correspond.
-/

open Set
universe u
namespace Erdos1167

inductive Fm (V : Type u → Type u → Type u) : Type (u + 1)
  /-- `f x = s` -/
  | eq {X S : Type u} (f : V X S) (x : X) (s : S) : Fm V
  /-- a statement about the ground model -/
  | chk (a : Prop) : Fm V
  | and (φ ψ : Fm V) : Fm V
  | or (φ ψ : Fm V) : Fm V
  | imp (φ ψ : Fm V) : Fm V
  | all {ι : Type u} (φ : ι → Fm V) : Fm V
  | ex {ι : Type u} (φ : ι → Fm V) : Fm V
  | allF {X S : Type u} (φ : V X S → Fm V) : Fm V
  | exF {X S : Type u} (φ : V X S → Fm V) : Fm V

namespace Fm

/-- The variables are functions. -/
abbrev Fn (X S : Type u) : Type u := X → S

/-- The variables are families of names. -/
abbrev Nm (P : Type u) [Preorder P] (X S : Type u) : Type u := X → PName P S

variable {V : Type u → Type u → Type u}

/-- Negation. -/
def neg (φ : Fm V) : Fm V := imp φ (chk False)

/-- Truth. -/
def holds : Fm Fn → Prop
  | eq f x s => f x = s
  | chk a => a
  | and φ ψ => φ.holds ∧ ψ.holds
  | or φ ψ => φ.holds ∨ ψ.holds
  | imp φ ψ => φ.holds → ψ.holds
  | all φ => ∀ i, (φ i).holds
  | ex φ => ∃ i, (φ i).holds
  | allF φ => ∀ f, (φ f).holds
  | exF φ => ∃ f, (φ f).holds

@[simp] theorem holds_neg {φ : Fm Fn} : (neg φ).holds ↔ ¬ φ.holds := Iff.rfl

variable {P : Type u} [Preorder P]

/-- The forcing relation `p ⊩ φ`. The map `nm` gives the names that belong to the variables. -/
def forced (nm : ∀ X S, V X S → X → PName P S) : Fm V → P → Prop
  | eq f x s => fun p => (nm _ _ f x).Val p s
  | chk a => fun _ => a
  | and φ ψ => fun p => φ.forced nm p ∧ ψ.forced nm p
  | or φ ψ => fun p => ∀ q ≤ p, ∃ r ≤ q, φ.forced nm r ∨ ψ.forced nm r
  | imp φ ψ => fun p => ∀ q ≤ p, φ.forced nm q → ψ.forced nm q
  | all φ => fun p => ∀ i, (φ i).forced nm p
  | ex φ => fun p => ∀ q ≤ p, ∃ r ≤ q, ∃ i, (φ i).forced nm r
  | allF φ => fun p => ∀ f, (φ f).forced nm p
  | exF φ => fun p => ∀ q ≤ p, ∃ r ≤ q, ∃ f, (φ f).forced nm r

section
variable {nm : ∀ X S, V X S → X → PName P S}

theorem forced.mono {φ : Fm V} : ∀ {p q : P}, φ.forced nm p → q ≤ p → φ.forced nm q := by
  induction φ with
  | eq f x s => exact fun h hq => PName.Val.mono h hq
  | chk a => exact fun h _ => h
  | and φ ψ h1 h2 => exact fun h hq => ⟨h1 h.1 hq, h2 h.2 hq⟩
  | or φ ψ h1 h2 => exact fun h hq r hr => h r (hr.trans hq)
  | imp φ ψ h1 h2 => exact fun h hq r hr => h r (hr.trans hq)
  | all φ ih => exact fun h hq i => ih i (h i) hq
  | ex φ ih => exact fun h hq r hr => h r (hr.trans hq)
  | allF φ ih => exact fun h hq i => ih i (h i) hq
  | exF φ ih => exact fun h hq r hr => h r (hr.trans hq)

/-- If the conditions that force `φ` are dense below `p`, then `p` forces `φ`. -/
theorem forced_of_dense {φ : Fm V} : ∀ {p : P}, (∀ q ≤ p, ∃ r ≤ q, φ.forced nm r) → φ.forced nm p := by
  induction φ with
  | eq f x s =>
    intro p h q hq s' hs'
    obtain ⟨r, hr, h1⟩ := h q hq
    exact h1 r le_rfl s' (PName.mono _ hr hs')
  | chk a => exact fun {p} h => (h p le_rfl).choose_spec.2
  | and φ ψ h1 h2 =>
    exact fun h => ⟨h1 fun q hq => (h q hq).imp fun r hr => ⟨hr.1, hr.2.1⟩, h2 fun q hq => (h q hq).imp fun r hr => ⟨hr.1, hr.2.2⟩⟩
  | or φ ψ h1 h2 =>
    intro p h q hq
    obtain ⟨r, hr, h1⟩ := h q hq
    obtain ⟨r', hr', h2⟩ := h1 r le_rfl
    exact ⟨r', hr'.trans hr, h2⟩
  | imp φ ψ h1 h2 =>
    intro p h q hq hφ
    refine h2 fun q' hq' => ?_
    obtain ⟨r, hr, h3⟩ := h q' (hq'.trans hq)
    exact ⟨r, hr, h3 r le_rfl (hφ.mono (hr.trans hq'))⟩
  | all φ ih => exact fun h i => ih i fun q hq => (h q hq).imp fun r hr => ⟨hr.1, hr.2 i⟩
  | ex φ ih =>
    intro p h q hq
    obtain ⟨r, hr, h1⟩ := h q hq
    obtain ⟨r', hr', h2⟩ := h1 r le_rfl
    exact ⟨r', hr'.trans hr, h2⟩
  | allF φ ih => exact fun h i => ih i fun q hq => (h q hq).imp fun r hr => ⟨hr.1, hr.2 i⟩
  | exF φ ih =>
    intro p h q hq
    obtain ⟨r, hr, h1⟩ := h q hq
    obtain ⟨r', hr', h2⟩ := h1 r le_rfl
    exact ⟨r', hr'.trans hr, h2⟩

theorem forced_neg {φ : Fm V} {p : P} : (neg φ).forced nm p ↔ ∀ q ≤ p, ¬ φ.forced nm q := Iff.rfl

theorem forced_ex_of {ι : Type u} {φ : ι → Fm V} {p : P} (i : ι) (h : (φ i).forced nm p) : (ex φ).forced nm p :=
  fun q hq => ⟨q, le_rfl, i, h.mono hq⟩

theorem forced_exF_of {X S : Type u} {φ : V X S → Fm V} {p : P} (f : V X S) (h : (φ f).forced nm p) : (exF φ).forced nm p :=
  fun q hq => ⟨q, le_rfl, f, h.mono hq⟩

/-- `p` decides `φ`, or no extension of `p` forces `φ`: the sets of conditions that a generic filter has to meet. They are defined from `P`, the names, and `φ`. -/
def sets (nm : ∀ X S, V X S → X → PName P S) : Fm V → Set (Set P)
  | eq _ _ _ => ∅
  | chk _ => ∅
  | and φ ψ => φ.sets nm ∪ ψ.sets nm
  | or φ ψ => insert {p | (φ.forced nm p ∨ ψ.forced nm p) ∨ ∀ q ≤ p, ¬ (φ.forced nm q ∨ ψ.forced nm q)} (φ.sets nm ∪ ψ.sets nm)
  | imp φ ψ => insert {p | (imp φ ψ).forced nm p ∨ (φ.forced nm p ∧ ∀ q ≤ p, ¬ ψ.forced nm q)} (φ.sets nm ∪ ψ.sets nm)
  | all φ => insert {p | (all φ).forced nm p ∨ ∃ i, ∀ q ≤ p, ¬ (φ i).forced nm q} (⋃ i, (φ i).sets nm)
  | ex φ => insert {p | (∃ i, (φ i).forced nm p) ∨ ∀ q ≤ p, ¬ ∃ i, (φ i).forced nm q} (⋃ i, (φ i).sets nm)
  | allF φ => insert {p | (allF φ).forced nm p ∨ ∃ f, ∀ q ≤ p, ¬ (φ f).forced nm q} (⋃ f, (φ f).sets nm)
  | exF φ => insert {p | (∃ f, (φ f).forced nm p) ∨ ∀ q ≤ p, ¬ ∃ f, (φ f).forced nm q} (⋃ f, (φ f).sets nm)

theorem dense_or_not (A : P → Prop) (p : P) : ∃ q ≤ p, A q ∨ ∀ r ≤ q, ¬ A r := by
  by_cases h : ∃ q ≤ p, A q
  · obtain ⟨q, hq, h⟩ := h
    exact ⟨q, hq, Or.inl h⟩
  · exact ⟨p, le_rfl, Or.inr fun r hr hA => h ⟨r, hr, hA⟩⟩

/-- All sets in the list are dense. -/
theorem dense_sets {φ : Fm V} : ∀ D ∈ φ.sets nm, ∀ p, ∃ q ≤ p, q ∈ D := by
  have hall : ∀ {J : Type u} (φ : J → Fm V) (p : P), ∃ q ≤ p, (∀ i, (φ i).forced nm q) ∨ ∃ i, ∀ r ≤ q, ¬ (φ i).forced nm r := by
    intro J φ p
    by_cases h : ∀ i, (φ i).forced nm p
    · exact ⟨p, le_rfl, Or.inl h⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      by_contra hcon
      push Not at hcon
      exact hi (forced_of_dense fun q hq => (hcon q hq).2 i)
  induction φ with
  | eq => exact fun D hD => absurd hD (notMem_empty D)
  | chk => exact fun D hD => absurd hD (notMem_empty D)
  | and φ ψ h1 h2 => exact fun D hD => hD.elim (h1 D) (h2 D)
  | or φ ψ h1 h2 =>
    rintro D (rfl | hD)
    · exact dense_or_not _
    · exact hD.elim (h1 D) (h2 D)
  | imp φ ψ h1 h2 =>
    rintro D (rfl | hD)
    · intro p
      by_cases h : (imp φ ψ).forced nm p
      · exact ⟨p, le_rfl, Or.inl h⟩
      · have h' : ∃ q ≤ p, φ.forced nm q ∧ ¬ ψ.forced nm q := by
          by_contra hcon
          push Not at hcon
          exact h fun q hq hφ => hcon q hq hφ
        obtain ⟨q, hq, hφ, hψ⟩ := h'
        by_contra hcon
        push Not at hcon
        refine hψ (forced_of_dense fun r hr => ?_)
        by_contra hno
        push Not at hno
        exact hcon r (hr.trans hq) (Or.inr ⟨hφ.mono hr, hno⟩)
    · exact hD.elim (h1 D) (h2 D)
  | all φ ih =>
    rintro D (rfl | hD)
    · exact hall φ
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hD
      exact ih i D hi
  | ex φ ih =>
    rintro D (rfl | hD)
    · exact dense_or_not _
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hD
      exact ih i D hi
  | allF φ ih =>
    rintro D (rfl | hD)
    · exact hall φ
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hD
      exact ih i D hi
  | exF φ ih =>
    rintro D (rfl | hD)
    · exact dense_or_not _
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hD
      exact ih i D hi

end

/-- Two formulas have the same shape, and corresponding variables are related by `R`. -/
inductive Rel {V V' : Type u → Type u → Type u} (R : ∀ X S, V X S → V' X S → Prop) : Fm V → Fm V' → Prop
  | eq {X S : Type u} {f : V X S} {f' : V' X S} (x : X) (s : S) : R X S f f' → Rel R (eq f x s) (eq f' x s)
  | chk (a : Prop) : Rel R (chk a) (chk a)
  | and {φ ψ φ' ψ'} : Rel R φ φ' → Rel R ψ ψ' → Rel R (and φ ψ) (and φ' ψ')
  | or {φ ψ φ' ψ'} : Rel R φ φ' → Rel R ψ ψ' → Rel R (or φ ψ) (or φ' ψ')
  | imp {φ ψ φ' ψ'} : Rel R φ φ' → Rel R ψ ψ' → Rel R (imp φ ψ) (imp φ' ψ')
  | all {ι : Type u} {φ : ι → Fm V} {φ' : ι → Fm V'} : (∀ i, Rel R (φ i) (φ' i)) → Rel R (all φ) (all φ')
  | ex {ι : Type u} {φ : ι → Fm V} {φ' : ι → Fm V'} : (∀ i, Rel R (φ i) (φ' i)) → Rel R (ex φ) (ex φ')
  | allF {X S : Type u} {φ : V X S → Fm V} {φ' : V' X S → Fm V'} : (∀ f f', R X S f f' → Rel R (φ f) (φ' f')) → Rel R (allF φ) (allF φ')
  | exF {X S : Type u} {φ : V X S → Fm V} {φ' : V' X S → Fm V'} : (∀ f f', R X S f f' → Rel R (φ f) (φ' f')) → Rel R (exF φ) (exF φ')

theorem Rel.neg {V V' : Type u → Type u → Type u} {R : ∀ X S, V X S → V' X S → Prop} {φ : Fm V} {φ' : Fm V'} (h : Rel R φ φ') :
    Rel R (neg φ) (neg φ') := h.imp (.chk _)

/-- A closed formula: a formula for every choice of the variables, given in a uniform way. -/
structure Closed where
  fm : ∀ V : Type u → Type u → Type u, Fm V
  uniform : ∀ {V V' : Type u → Type u → Type u} (R : ∀ X S, V X S → V' X S → Prop), Rel R (fm V) (fm V')

/-- The set `𝒩 X S` of names, for all `X` and `S`, and the filter `G`: the evaluations of the names are exactly the functions. -/
structure Evaluates (G : Set P) (𝒩 : ∀ X S : Type u, Set (X → PName P S)) : Prop where
  /-- every name in `𝒩` has an evaluation -/
  total : ∀ X S, ∀ c ∈ 𝒩 X S, ∃ f : X → S, ∀ x, ∃ q ∈ G, (c x).forces q (f x)
  /-- every function is the evaluation of a name in `𝒩` -/
  onto : ∀ X S, ∀ f : X → S, ∃ c ∈ 𝒩 X S, ∀ x, ∃ q ∈ G, (c x).forces q (f x)

/-- The variables range over the names in `𝒩`. -/
abbrev Sub (𝒩 : ∀ X S : Type u, Set (X → PName P S)) (X S : Type u) : Type u := {c // c ∈ 𝒩 X S}

/-- The names that belong to the variables. -/
abbrev subNm (𝒩 : ∀ X S : Type u, Set (X → PName P S)) : ∀ X S, Sub 𝒩 X S → X → PName P S := fun _ _ c => c.1

/-- **The truth lemma.** `G` is a filter that meets the dense sets in the list `φ.sets`; the names in `φ` and the functions in `φ'` correspond by evaluation. -/
theorem truth {G : Set P} {𝒩 : ∀ X S : Type u, Set (X → PName P S)} (hne : G.Nonempty) (dir : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q)
    (hev : Evaluates G 𝒩) {φ : Fm (Sub 𝒩)} {φ' : Fm Fn}
    (hrel : Rel (fun X S (c : Sub 𝒩 X S) (f : X → S) => ∀ x, ∃ q ∈ G, (c.1 x).forces q (f x)) φ φ')
    (hG : ∀ D ∈ φ.sets (subNm 𝒩), ∃ p ∈ G, p ∈ D) : φ'.holds ↔ ∃ p ∈ G, φ.forced (subNm 𝒩) p := by
  have hR : ∀ {X S : Type u} (c : Sub 𝒩 X S), ∃ f : X → S, ∀ x, ∃ q ∈ G, (c.1 x).forces q (f x) := fun c => hev.total _ _ c.1 c.2
  have hL : ∀ {X S : Type u} (f : X → S), ∃ c : Sub 𝒩 X S, ∀ x, ∃ q ∈ G, (c.1 x).forces q (f x) := fun f => by
    obtain ⟨c, hc, h⟩ := hev.onto _ _ f
    exact ⟨⟨c, hc⟩, h⟩
  induction hrel with
  | @eq X S c f x s h =>
    obtain ⟨q, hq, hf⟩ := h x
    constructor
    · intro (hs : f x = s)
      exact ⟨q, hq, hs ▸ PName.val_of_forces hf⟩
    · rintro ⟨p, hp, hv⟩
      obtain ⟨r, -, h1, h2⟩ := dir p hp q hq
      exact hv r h1 _ (PName.mono _ h2 hf)
  | chk a => exact ⟨fun h => hne.imp fun p hp => ⟨hp, h⟩, fun ⟨_, _, h⟩ => h⟩
  | @and φ ψ φ' ψ' _ _ ih1 ih2 =>
    have h1 := ih1 fun D hD => hG D (Or.inl hD)
    have h2 := ih2 fun D hD => hG D (Or.inr hD)
    constructor
    · rintro ⟨a, b⟩
      obtain ⟨p, hp, hp'⟩ := h1.1 a
      obtain ⟨q, hq, hq'⟩ := h2.1 b
      obtain ⟨r, hr, h3, h4⟩ := dir p hp q hq
      exact ⟨r, hr, hp'.mono h3, hq'.mono h4⟩
    · rintro ⟨p, hp, a, b⟩
      exact ⟨h1.2 ⟨p, hp, a⟩, h2.2 ⟨p, hp, b⟩⟩
  | @or φ ψ φ' ψ' _ _ ih1 ih2 =>
    have h1 := ih1 fun D hD => hG D (Or.inr (Or.inl hD))
    have h2 := ih2 fun D hD => hG D (Or.inr (Or.inr hD))
    constructor
    · rintro (a | b)
      · obtain ⟨p, hp, hp'⟩ := h1.1 a
        exact ⟨p, hp, fun q hq => ⟨q, le_rfl, Or.inl (hp'.mono hq)⟩⟩
      · obtain ⟨p, hp, hp'⟩ := h2.1 b
        exact ⟨p, hp, fun q hq => ⟨q, le_rfl, Or.inr (hp'.mono hq)⟩⟩
    · rintro ⟨p, hp, h⟩
      obtain ⟨q, hq, hD⟩ := hG _ (Or.inl rfl)
      rcases hD with (a | b) | hno
      · exact Or.inl (h1.2 ⟨q, hq, a⟩)
      · exact Or.inr (h2.2 ⟨q, hq, b⟩)
      · obtain ⟨r, -, h3, h4⟩ := dir p hp q hq
        obtain ⟨r', hr', h5⟩ := h r h3
        exact absurd h5 (hno r' (hr'.trans h4))
  | @imp φ ψ φ' ψ' _ _ ih1 ih2 =>
    have h1 := ih1 fun D hD => hG D (Or.inr (Or.inl hD))
    have h2 := ih2 fun D hD => hG D (Or.inr (Or.inr hD))
    constructor
    · intro h
      obtain ⟨q, hq, hD⟩ := hG _ (Or.inl rfl)
      rcases hD with a | ⟨a, hno⟩
      · exact ⟨q, hq, a⟩
      · obtain ⟨p, hp, hp'⟩ := h2.1 (h (h1.2 ⟨q, hq, a⟩))
        obtain ⟨r, -, h3, h4⟩ := dir p hp q hq
        exact absurd (hp'.mono h3) (hno r h4)
    · rintro ⟨p, hp, h⟩ a
      obtain ⟨q, hq, hq'⟩ := h1.1 a
      obtain ⟨r, hr, h3, h4⟩ := dir p hp q hq
      exact h2.2 ⟨r, hr, h r h3 (hq'.mono h4)⟩
  | @all ι φ φ' _ ih =>
    have h1 := fun i => ih i fun D hD => hG D (Or.inr (mem_iUnion.2 ⟨i, hD⟩))
    constructor
    · intro h
      obtain ⟨q, hq, hD⟩ := hG _ (Or.inl rfl)
      rcases hD with a | ⟨i, hno⟩
      · exact ⟨q, hq, a⟩
      · obtain ⟨p, hp, hp'⟩ := (h1 i).1 (h i)
        obtain ⟨r, -, h3, h4⟩ := dir p hp q hq
        exact absurd (hp'.mono h3) (hno r h4)
    · exact fun ⟨p, hp, h⟩ i => (h1 i).2 ⟨p, hp, h i⟩
  | @ex ι φ φ' _ ih =>
    have h1 := fun i => ih i fun D hD => hG D (Or.inr (mem_iUnion.2 ⟨i, hD⟩))
    constructor
    · rintro ⟨i, h⟩
      obtain ⟨p, hp, hp'⟩ := (h1 i).1 h
      exact ⟨p, hp, forced_ex_of i hp'⟩
    · rintro ⟨p, hp, h⟩
      obtain ⟨q, hq, hD⟩ := hG _ (Or.inl rfl)
      rcases hD with ⟨i, a⟩ | hno
      · exact ⟨i, (h1 i).2 ⟨q, hq, a⟩⟩
      · obtain ⟨r, -, h3, h4⟩ := dir p hp q hq
        obtain ⟨r', hr', h5⟩ := h r h3
        exact absurd h5 (hno r' (hr'.trans h4))
  | @allF X S φ φ' _ ih =>
    have h1 := fun c f h => ih c f h fun D hD => hG D (Or.inr (mem_iUnion.2 ⟨c, hD⟩))
    constructor
    · intro h
      obtain ⟨q, hq, hD⟩ := hG _ (Or.inl rfl)
      rcases hD with a | ⟨c, hno⟩
      · exact ⟨q, hq, a⟩
      · obtain ⟨f, hf⟩ := hR c
        obtain ⟨p, hp, hp'⟩ := (h1 c f hf).1 (h f)
        obtain ⟨r, -, h3, h4⟩ := dir p hp q hq
        exact absurd (hp'.mono h3) (hno r h4)
    · intro ⟨p, hp, h⟩ f
      obtain ⟨c, hc⟩ := hL f
      exact (h1 c f hc).2 ⟨p, hp, h c⟩
  | @exF X S φ φ' _ ih =>
    have h1 := fun c f h => ih c f h fun D hD => hG D (Or.inr (mem_iUnion.2 ⟨c, hD⟩))
    constructor
    · rintro ⟨f, h⟩
      obtain ⟨c, hc⟩ := hL f
      obtain ⟨p, hp, hp'⟩ := (h1 c f hc).1 h
      exact ⟨p, hp, forced_exF_of c hp'⟩
    · rintro ⟨p, hp, h⟩
      obtain ⟨q, hq, hD⟩ := hG _ (Or.inl rfl)
      rcases hD with ⟨c, a⟩ | hno
      · obtain ⟨f, hf⟩ := hR c
        exact ⟨f, (h1 c f hf).2 ⟨q, hq, a⟩⟩
      · obtain ⟨r, -, h3, h4⟩ := dir p hp q hq
        obtain ⟨r', hr', h5⟩ := h r h3
        exact absurd h5 (hno r' (hr'.trans h4))

/-- **Transfer.** Let `Φ` be a closed formula that is forced by every condition, where the variables range over the names in `𝒩`. If the functions of the
universe are exactly the evaluations of the names in `𝒩`, and the filter `G` meets the sets in the list `(Φ.fm _).sets`, then `Φ` holds. -/
theorem Closed.transfer (Φ : Closed.{u}) {G : Set P} {𝒩 : ∀ X S : Type u, Set (X → PName P S)} (hne : G.Nonempty)
    (dir : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q) (hev : Evaluates G 𝒩)
    (hG : ∀ D ∈ (Φ.fm (Sub 𝒩)).sets (subNm 𝒩), ∃ p ∈ G, p ∈ D) (h : ∀ p, (Φ.fm (Sub 𝒩)).forced (subNm 𝒩) p) : (Φ.fm Fn).holds := by
  obtain ⟨p, hp⟩ := hne
  exact (truth ⟨p, hp⟩ dir hev (Φ.uniform _) hG).2 ⟨p, hp, h p⟩

/-- Every condition forces `Φ`; the variables range over all names. This is the statement that is proved in the ground model. -/
def Closed.Forced (Φ : Closed.{u}) (P : Type u) [Preorder P] : Prop := ∀ p : P, (Φ.fm (Nm P)).forced (fun _ _ c => c) p

/-- `Φ` is true; the variables range over all functions. This is the statement that is used in the extension. -/
def Closed.Holds (Φ : Closed.{u}) : Prop := (Φ.fm Fn).holds

/-- A filter that meets countably many given dense sets exists below every condition. -/
theorem exists_filter (𝒟 : ℕ → Set P) (h𝒟 : ∀ n p, ∃ q ≤ p, q ∈ 𝒟 n) (p : P) :
    ∃ G : Set P, p ∈ G ∧ (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q) ∧ ∀ n, ∃ q ∈ G, q ∈ 𝒟 n := by
  choose st hst1 hst2 using h𝒟
  let s : ℕ → P := fun n => n.rec p st
  have hs : Antitone s := antitone_nat_of_succ_le fun n => hst1 n (s n)
  refine ⟨range s, ⟨0, rfl⟩, ?_, fun n => ⟨s (n + 1), ⟨n + 1, rfl⟩, hst2 n (s n)⟩⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  exact ⟨s (max m n), ⟨_, rfl⟩, hs (le_max_left _ _), hs (le_max_right _ _)⟩

end Fm

/-! ### Some names -/

namespace PName
variable {P : Type u} [Preorder P] {S T : Type u}

theorem exists_forces {τ : PName P S} {p : P} {s : S} (h : τ.Val p s) : ∃ q ≤ p, τ.forces q s := by
  obtain ⟨q, hq, s', hs'⟩ := τ.dense p
  exact ⟨q, hq, h q hq s' hs' ▸ hs'⟩

/-- The name of an element of the ground model. -/
def check (P : Type u) [Preorder P] (s : S) : PName P S where
  forces _ s' := s' = s
  mono _ h := h
  func h h' := h.trans h'.symm
  dense p := ⟨p, le_rfl, s, rfl⟩

theorem check_val {s s' : S} {p : P} : (check P s).Val p s' ↔ s = s' := ⟨fun h => h p le_rfl s rfl, fun h _ _ _ hs => hs.trans h⟩

/-- The image of a name under a function of the ground model. -/
def map (g : S → T) (τ : PName P S) : PName P T where
  forces p t := ∃ s, τ.forces p s ∧ g s = t
  mono h := fun ⟨s, hs, ht⟩ => ⟨s, τ.mono h hs, ht⟩
  func := by
    rintro p _ _ ⟨s, hs, rfl⟩ ⟨s', hs', rfl⟩
    rw [τ.func hs hs']
  dense p := by
    obtain ⟨q, hq, s, hs⟩ := τ.dense p
    exact ⟨q, hq, g s, s, hs, rfl⟩

/-- The two truth values. -/
abbrev Bit : Type u := ULift.{u} Bool

abbrev tt : Bit.{u} := ⟨true⟩

/-- The name of the truth value of a property that persists under extensions. -/
def ofPred (A : P → Prop) (hA : ∀ {p q}, q ≤ p → A p → A q) : PName P Bit.{u} where
  forces p b := if b.down then A p else ∀ q ≤ p, ¬ A q
  mono := by
    rintro p q ⟨b⟩ h hb
    cases b with
    | true => exact hA h hb
    | false => exact fun r hr => hb r (hr.trans h)
  func := by
    rintro p ⟨b⟩ ⟨b'⟩ hb hb'
    cases b <;> cases b'
    · rfl
    · exact absurd hb' (hb p le_rfl)
    · exact absurd hb (hb' p le_rfl)
    · rfl
  dense p := by
    obtain ⟨q, hq, h | h⟩ := Fm.dense_or_not A p
    · exact ⟨q, hq, ⟨true⟩, h⟩
    · exact ⟨q, hq, ⟨false⟩, h⟩

theorem ofPred_val {A : P → Prop} {hA : ∀ {p q}, q ≤ p → A p → A q} {p : P} : (ofPred A hA).Val p tt ↔ ∀ q ≤ p, ∃ r ≤ q, A r := by
  constructor
  · intro h q hq
    obtain ⟨r, hr, h1⟩ := exists_forces (h.mono hq)
    exact ⟨r, hr, h1⟩
  · rintro h q hq ⟨b⟩ hb
    cases b with
    | true => rfl
    | false =>
      obtain ⟨r, hr, h1⟩ := h q hq
      exact absurd h1 (hb r hr)

theorem ofPred_val_of {A : P → Prop} {hA : ∀ {p q}, q ≤ p → A p → A q} {p : P} (h : A p) : (ofPred A hA).Val p tt :=
  ofPred_val.2 fun q hq => ⟨q, le_rfl, hA hq h⟩

end PName
end Erdos1167
