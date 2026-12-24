import Erdos1167.Basic
import Erdos1167.Coherent

/-!
# Supercompact cardinals

If `lam = #L` is supercompact up to `2 ^ #K`, then every proper `lam`-complete filter on `K` extends to a `lam`-complete ultrafilter. If `lam` is
supercompact up to `2 ^ lam`, regular, uncountable and a strong limit, then it carries coherent sequences of normal ultrafilters of every length `I`, where `I` is a nonempty
well-order with `2 ^ #I < lam`.
-/

open Cardinal Set Filter
universe u
namespace Erdos1167

/-- `lam = #L` is `ρ`-supercompact: for every `X` of size at most `ρ` there is a normal fine measure on `P_lam(X)`, the set of the subsets of `X` of
size `< lam` (Solovay–Reinhardt's characterization). `lam` is supercompact if this holds for all `ρ`. -/
def SupercompactUpTo (ρ : Cardinal.{u}) (L : Type u) : Prop :=
  ∀ X : Type u, #X ≤ ρ → ∃ D : Ultrafilter (Set X), CardinalInterFilter (D : Filter (Set X)) #L ∧
    (∀ᶠ x : Set X in (D : Filter (Set X)), #x < #L) ∧ (∀ a : X, ∀ᶠ x in (D : Filter (Set X)), a ∈ x) ∧
    ∀ B : X → Set (Set X), (∀ a, B a ∈ D) → ∀ᶠ x in (D : Filter (Set X)), ∀ a ∈ x, x ∈ B a

/-- Supercompact cardinals are strongly compact, for filters on `α`. -/
theorem SupercompactUpTo.stronglyCompactOn {ρ : Cardinal.{u}} {L α : Type u} (h : SupercompactUpTo ρ L) (hα : 2 ^ #α ≤ ρ) :
    StronglyCompactOn α L := by
  intro G hG hGc
  obtain ⟨D, hDc, hDs, hDf, -⟩ := h {s : Set α // s ∈ G} ((mk_subtype_le _).trans (mk_set.trans_le hα))
  -- a point in the intersection of all the sets in `x`
  have hp : ∀ x : Set {s : Set α // s ∈ G}, ∃ a : α, #x < #L → ∀ s ∈ x, a ∈ s.1 := by
    intro x
    by_cases hx : #x < #L
    · have hmem : ⋂₀ (Subtype.val '' x) ∈ G := by
        refine CardinalInterFilter.cardinal_sInter_mem _ (mk_image_le.trans_lt hx) ?_
        rintro _ ⟨s, -, rfl⟩
        exact s.2
      obtain ⟨a, ha⟩ := hG.nonempty_of_mem hmem
      exact ⟨a, fun _ s hs => ha _ ⟨s, hs, rfl⟩⟩
    · obtain ⟨a⟩ := hG.nonempty
      exact ⟨a, fun h => absurd h hx⟩
  choose p hp using hp
  refine ⟨D.map p, fun s hs => ?_, ⟨fun S hS hSU => ?_⟩⟩
  · have : ∀ᶠ x in (D : Filter _), p x ∈ s := by
      filter_upwards [hDs, hDf ⟨s, hs⟩] with x hx hsx using hp x hx _ hsx
    exact this
  · have : ∀ᶠ x in (D : Filter _), ∀ s : S, p x ∈ s.1 :=
      (eventually_cardinal_forall hS).2 fun s => hSU s.1 s.2
    exact this.mono fun x hx s hs => hx ⟨s, hs⟩

namespace SCAux

/-! ### Cardinalities of initial segments -/

section Card

/-- Every cardinal below the size of a well-order is the size of an initial segment. -/
theorem exists_card_Iio {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : Cardinal.{u}} (hc : c < #A) :
    ∃ b : A, #(Iio b) = c := by
  have h : c.ord < Ordinal.type (α := A) (· < ·) := (ord_lt_ord.2 hc).trans_le (ord_le_type _)
  refine ⟨Ordinal.enum (α := A) (· < ·) ⟨c.ord, h⟩, ?_⟩
  have h2 := Ordinal.card_typein (r := ((· < ·) : A → A → Prop)) (Ordinal.enum (α := A) (· < ·) ⟨c.ord, h⟩)
  rw [Ordinal.typein_enum, card_ord] at h2
  exact h2.symm

variable {L : Type u} [LinearOrder L]

theorem cardBelow_top : cardBelow (⊤ : WithTop L) = #L :=
  mk_congr (Equiv.subtypeUnivEquiv fun x => WithTop.coe_lt_top x)

theorem cardBelow_coe (a : L) : cardBelow (a : WithTop L) = #(Iio a) :=
  mk_congr (Equiv.subtypeEquivRight fun _ => WithTop.coe_lt_coe)

/-- Every cardinal below the ordinal `α ≤ lam` is the size of an initial segment given by some `b < α`. -/
theorem exists_card_Iio_lt [WellFoundedLT L] (α : WithTop L) {c : Cardinal.{u}} (hc : c < cardBelow α) :
    ∃ b : L, (b : WithTop L) < α ∧ #(Iio b) = c := by
  obtain ⟨b, hb⟩ := exists_card_Iio hc
  refine ⟨b.1, b.2, ?_⟩
  rw [← hb]
  exact mk_congr ⟨fun x => ⟨⟨x.1, (WithTop.coe_lt_coe.2 x.2).trans b.2⟩, x.2⟩, fun x => ⟨x.1.1, x.2⟩,
    fun _ => rfl, fun _ => rfl⟩

end Card

/-! ### Normal measures and levels -/

/-- `W` is a normal measure at `α ≤ lam`, and `α` is a strong limit above `2 ^ #I`. -/
structure NM (I : Type u) {L : Type u} [LinearOrder L] (α : WithTop L) (W : Ultrafilter L) : Prop where
  below : {γ : L | (γ : WithTop L) < α} ∈ W
  tail : ∀ b : L, (b : WithTop L) < α → {γ : L | b < γ} ∈ W
  normal : ∀ B : L → Set L, (∀ b : L, (b : WithTop L) < α → B b ∈ W) →
    {γ : L | ∀ b < γ, γ ∈ B b} ∈ W
  strong : ∀ c < cardBelow α, 2 ^ c < cardBelow α
  large : 2 ^ #I < cardBelow α

/-- A normal measure at `α` is `α`-complete. -/
theorem NM.complete {I L : Type u} [LinearOrder L] [WellFoundedLT L] {α : WithTop L} {W : Ultrafilter L}
    (h : NM I α W) : CardinalInterFilter (W : Filter L) (cardBelow α) := by
  refine ⟨fun S hS hSW => ?_⟩
  obtain ⟨b, hb, hbS⟩ := exists_card_Iio_lt α hS
  obtain ⟨e⟩ := Cardinal.eq.1 hbS
  have h1 := h.normal (fun a => {γ | ∀ ha : a < b, γ ∈ (e ⟨a, ha⟩).1}) fun a _ => by
    by_cases ha : a < b
    · exact mem_of_superset (hSW _ (e ⟨a, ha⟩).2) fun γ hγ _ => hγ
    · exact mem_of_superset univ_mem fun γ _ h => absurd h ha
  filter_upwards [h1, h.tail b hb] with γ h1 h2 s hs
  have := h1 (e.symm ⟨s, hs⟩).1 (lt_trans (e.symm ⟨s, hs⟩).2 h2) (e.symm ⟨s, hs⟩).2
  simpa using this

/-- An ultrafilter that contains `Iio γ` does not distinguish sets that agree below `γ`. -/
theorem mem_iff_of_agree {L : Type u} [LinearOrder L] {W : Ultrafilter L} {γ : L}
    (hγ : {δ : L | (δ : WithTop L) < γ} ∈ W) {Z Z' : Set L} (h : ∀ δ < γ, (δ ∈ Z ↔ δ ∈ Z')) :
    Z ∈ W ↔ Z' ∈ W :=
  Filter.congr_sets (mem_of_superset hγ fun δ hδ => h δ (WithTop.coe_lt_coe.1 hδ))

section Lev
variable {L I : Type u} [LinearOrder I]

/-- `W` sits at level `i` over the family `V`. -/
def Lev (o : L → I) (U : L → I → Ultrafilter L) (i : I) (V : I → Ultrafilter L) (W : Ultrafilter L) : Prop :=
  {γ | o γ = i} ∈ W ∧ ∀ j < i, ∀ X : Set L, (X ∈ V j ↔ {γ | X ∈ U γ j} ∈ W)

/-- `Lev o U i V W` depends only on `V j` for `j < i`. -/
theorem Lev.congr_left {o : L → I} {U : L → I → Ultrafilter L} {i : I} {V V' : I → Ultrafilter L}
    {W : Ultrafilter L} (h : ∀ j < i, V j = V' j) (hW : Lev o U i V W) : Lev o U i V' W :=
  ⟨hW.1, fun j hj X => by rw [← h j hj]; exact hW.2 j hj X⟩

variable [LinearOrder L]

/-- `Lev o U i V W` depends only on `o` and `U` below `γ`, if `W` contains `Iio γ`. -/
theorem Lev.congr_right {o o' : L → I} {U U' : L → I → Ultrafilter L} {i : I} {V : I → Ultrafilter L}
    {W : Ultrafilter L} {γ : L} (h : ∀ δ < γ, o δ = o' δ ∧ U δ = U' δ)
    (hγ : {δ : L | (δ : WithTop L) < γ} ∈ W) (hW : Lev o U i V W) : Lev o' U' i V W := by
  refine ⟨?_, fun j hj X => (hW.2 j hj X).trans ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · filter_upwards [hW.1, hγ] with δ h1 h2
    exact (h δ (WithTop.coe_lt_coe.1 h2)).1.symm.trans h1
  · filter_upwards [h1, hγ] with δ h1 h2
    have := (h δ (WithTop.coe_lt_coe.1 h2)).2
    simpa [← this] using h1
  · filter_upwards [h1, hγ] with δ h1 h2
    have := (h δ (WithTop.coe_lt_coe.1 h2)).2
    simpa [this] using h1

/-- The pair `(i, V)` is good at `γ`: `V j`, `j < i`, are normal measures at `γ`, and `V j` sits at level `j`. -/
def Good (o : L → I) (U : L → I → Ultrafilter L) (γ : L) (i : I) (V : I → Ultrafilter L) : Prop :=
  ∀ j < i, NM I (γ : WithTop L) (V j) ∧ Lev o U j V (V j)

/-- A good pair is maximal if no normal measure at `γ` sits at level `i` over `V`. -/
def MaxGood (o : L → I) (U : L → I → Ultrafilter L) (γ : L) (i : I) (V : I → Ultrafilter L) : Prop :=
  Good o U γ i V ∧ ¬ ∃ W, NM I (γ : WithTop L) W ∧ Lev o U i V W

variable {o o' : L → I} {U U' : L → I → Ultrafilter L} {γ : L} {i : I} {V : I → Ultrafilter L}

theorem Good.congr (h : ∀ δ < γ, o δ = o' δ ∧ U δ = U' δ) (hg : Good o U γ i V) : Good o' U' γ i V :=
  fun j hj => ⟨(hg j hj).1, (hg j hj).2.congr_right h (hg j hj).1.below⟩

theorem MaxGood.congr (h : ∀ δ < γ, o δ = o' δ ∧ U δ = U' δ) (hg : MaxGood o U γ i V) :
    MaxGood o' U' γ i V :=
  ⟨hg.1.congr h, fun ⟨W, hW, hL⟩ =>
    hg.2 ⟨W, hW, hL.congr_right (fun δ hδ => ⟨(h δ hδ).1.symm, (h δ hδ).2.symm⟩) hW.below⟩⟩

end Lev

/-! ### The recursion -/

/-- Recursion on a well-order `J`: if `R j f b` depends only on `f` below `j`, and there is always a `b` for the next
step, then there is an `f` with `R j f (f j)` for all `j`. -/
theorem exists_rec {J : Type u} {β : Type*} [LinearOrder J] [WellFoundedLT J] [Nonempty β]
    (R : J → (J → β) → β → Prop) (hR : ∀ j f f' b, (∀ i < j, f i = f' i) → R j f b → R j f' b)
    (h : ∀ j f, (∀ i < j, R i f (f i)) → ∃ b, R j f b) : ∃ f : J → β, ∀ j, R j f (f j) := by
  have hb : ∀ j f, ∃ b, (∃ b, R j f b) → R j f b := fun j f => by
    by_cases hj : ∃ b, R j f b
    · exact hj.imp fun b hb _ => hb
    · exact ⟨Classical.arbitrary β, fun h => absurd h hj⟩
  choose b hb using hb
  have hwf : WellFounded (fun i j : J => i < j) := wellFounded_lt
  let f : J → β := hwf.fix fun j ih =>
    b j fun i => if hi : i < j then ih i hi else Classical.arbitrary β
  have hf : ∀ j, f j = b j fun i => if i < j then f i else Classical.arbitrary β := fun j => by
    simp only [f]
    rw [hwf.fix_eq]
    simp only [dite_eq_ite]
  refine ⟨f, fun j => ?_⟩
  induction j using hwf.induction with
  | _ j ih =>
    obtain ⟨c, hc⟩ := h j f ih
    have h1 := hb j (fun i => if i < j then f i else Classical.arbitrary β)
      ⟨c, hR j f _ c (fun i hi => by simp [hi]) hc⟩
    rw [← hf] at h1
    exact hR j _ f _ (fun i hi => by simp [hi]) h1

section Rec
variable {L I : Type u} [LinearOrder L] [LinearOrder I] [WellFoundedLT I]

/-- At every `γ : L` we take a maximal good pair, if there is one. -/
theorem exists_levels [WellFoundedLT L] [Nonempty I] : ∃ (o : L → I) (U : L → I → Ultrafilter L),
    ∀ γ, Good o U γ (o γ) (U γ) ∧ ((∃ i V, MaxGood o U γ i V) → MaxGood o U γ (o γ) (U γ)) := by
  rcases isEmpty_or_nonempty L with hL | hL
  · exact ⟨fun γ => isEmptyElim γ, fun γ => isEmptyElim γ, fun γ => isEmptyElim γ⟩
  obtain ⟨m, -, hm⟩ := (wellFounded_lt (α := I)).has_min univ univ_nonempty
  obtain ⟨f, hf⟩ := exists_rec (J := L) (β := I × (I → Ultrafilter L))
    (fun γ f p => Good (fun δ => (f δ).1) (fun δ => (f δ).2) γ p.1 p.2 ∧
      ((∃ i V, MaxGood (fun δ => (f δ).1) (fun δ => (f δ).2) γ i V) →
        MaxGood (fun δ => (f δ).1) (fun δ => (f δ).2) γ p.1 p.2)) (by
      rintro γ f f' p h ⟨h1, h2⟩
      have h' : ∀ δ < γ, (f δ).1 = (f' δ).1 ∧ (f δ).2 = (f' δ).2 := fun δ hδ => by
        rw [h δ hδ]; exact ⟨rfl, rfl⟩
      exact ⟨h1.congr h', fun ⟨i, V, hV⟩ =>
        (h2 ⟨i, V, hV.congr fun δ hδ => ⟨(h' δ hδ).1.symm, (h' δ hδ).2.symm⟩⟩).congr h'⟩) (by
      intro γ f _
      by_cases h : ∃ i V, MaxGood (fun δ => (f δ).1) (fun δ => (f δ).2) γ i V
      · obtain ⟨i, V, hV⟩ := h
        exact ⟨(i, V), hV.1, fun _ => hV⟩
      · exact ⟨(m, fun _ => pure γ), fun j hj => absurd hj (hm j (mem_univ j)), fun h' => absurd h' h⟩)
  exact ⟨fun δ => (f δ).1, fun δ => (f δ).2, hf⟩

/-- If there is no maximal good pair at `γ`, then there are measures at `γ` for all levels `i : I`. -/
theorem exists_family {o : L → I} {U : L → I → Ultrafilter L} {γ : L} (h : ¬ ∃ i V, MaxGood o U γ i V) :
    ∃ V : I → Ultrafilter L, ∀ i, NM I (γ : WithTop L) (V i) ∧ Lev o U i V (V i) := by
  have : Nonempty (Ultrafilter L) := ⟨pure γ⟩
  refine exists_rec (J := I) (β := Ultrafilter L) (fun i V W => NM I (γ : WithTop L) W ∧ Lev o U i V W) ?_ ?_
  · rintro i V V' W h ⟨h1, h2⟩
    exact ⟨h1, h2.congr_left h⟩
  · intro i V hi
    by_contra hcon
    exact h ⟨i, V, hi, hcon⟩

omit [WellFoundedLT I] in
/-- The levels on `L` and a family at the top make a coherent sequence. -/
theorem coherentSeq_of [WellFoundedLT L] {o : L → I} {U : L → I → Ultrafilter L}
    {V : I → Ultrafilter L} (hU : ∀ γ, Good o U γ (o γ) (U γ))
    (hV : ∀ i, NM I (⊤ : WithTop L) (V i) ∧ Lev o U i V (V i)) : Nonempty (CoherentSeq L I) := by
  let U' : WithTop L → I → Ultrafilter L := fun α => WithTop.recTopCoe V U α
  have key : ∀ {α : WithTop L} {i : I}, (i : WithTop I) < α.map o →
      NM I α (U' α i) ∧ Lev o U i (U' α) (U' α i) := by
    intro α i hi
    induction α using WithTop.recTopCoe with
    | top => exact hV i
    | coe γ => exact hU γ i (WithTop.coe_lt_coe.1 hi)
  exact ⟨{
    o := o
    U := U'
    below := fun h => (key h).1.below
    tail := fun h => (key h).1.tail
    complete := fun h => (key h).1.complete
    normal := fun h => (key h).1.normal
    order := fun h => (key h).2.1
    coherent := fun hji hi X => (key hi).2.2 _ hji X
    strong := fun h => (key h).1.strong
    large := fun h => (key h).1.large }⟩

end Rec

/-! ### The measure on `P_lam (L ⊕ Set L)` -/

/-- For an ultrafilter, every property holds almost everywhere or fails almost everywhere. -/
theorem eventually_iff_eventually {S : Type*} (D : Ultrafilter S) (p : S → Prop) :
    ∀ᶠ x in (D : Filter S), (p x ↔ ∀ᶠ y in (D : Filter S), p y) := by
  rcases D.em p with h | h
  · exact h.mono fun x hx => iff_of_true hx h
  · exact h.mono fun x hx => iff_of_false hx (Ultrafilter.eventually_not.1 h)

/-- To prove a property of almost all `x` and all `z`, it is enough to consider choice functions `x ↦ z`. -/
theorem eventually_forall_of_sections {S β : Type*} [Nonempty β] {F : Filter S} {P : S → β → Prop}
    (h : ∀ Z : S → β, ∀ᶠ x in F, P x (Z x)) : ∀ᶠ x in F, ∀ z, P x z := by
  have : ∀ x, ∃ z, (P x z → ∀ z, P x z) := fun x => by
    by_cases hx : ∀ z, P x z
    · exact ⟨Classical.arbitrary β, fun _ => hx⟩
    · obtain ⟨z, hz⟩ := not_forall.1 hx
      exact ⟨z, fun h => absurd h hz⟩
  choose Z hZ using this
  exact (h Z).mono fun x hx => hZ x hx

/-- What we use of a normal fine measure `D` on `P_lam (L ⊕ Set L)`: `k x` is the ordinal `x ∩ lam`, and `E x` is the
set of all `Y ⊆ lam` that belong to `x`. -/
structure MSys (L : Type u) [LinearOrder L] where
  S : Type u
  D : Ultrafilter S
  k : S → L
  E : S → Set (Set L)
  complete : CardinalInterFilter (D : Filter S) #L
  lt_k : ∀ b, ∀ᶠ x in (D : Filter S), b < k x
  mem_E : ∀ Y, ∀ᶠ x in (D : Filter S), Y ∈ E x
  normal_lt : ∀ P : L → S → Prop, (∀ b, ∀ᶠ x in (D : Filter S), P b x) →
    ∀ᶠ x in (D : Filter S), ∀ b < k x, P b x
  normal_mem : ∀ P : Set L → S → Prop, (∀ Y, ∀ᶠ x in (D : Filter S), P Y x) →
    ∀ᶠ x in (D : Filter S), ∀ Y ∈ E x, P Y x

/-- If `lam` is supercompact up to `2 ^ lam`, then such a system exists. -/
theorem exists_mSys {ρ : Cardinal.{u}} {L : Type u} [LinearOrder L] [WellFoundedLT L] (hsc : SupercompactUpTo ρ L) (hρ : 2 ^ #L ≤ ρ)
    (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L) : Nonempty (MSys L) := by
  obtain ⟨D, hC, hs, hF, hN⟩ := hsc (L ⊕ Set L) (by
    rw [mk_sum, lift_id, lift_id, mk_set]
    exact (add_le_of_le (hω.le.trans (cantor _).le) (cantor _).le le_rfl).trans hρ)
  -- `x ∩ lam` is a proper initial segment
  have hk : ∀ᶠ x : Set (L ⊕ Set L) in (D : Filter _), ∃ k : L, ∀ b, b < k ↔ Sum.inl b ∈ x := by
    have h1 : ∀ a : L, ∀ᶠ x : Set (L ⊕ Set L) in (D : Filter _), ∀ b : Iio a, Sum.inl b.1 ∈ x := fun a =>
      (eventually_cardinal_forall (hLi a)).2 fun b => hF _
    have h2 := hN (Sum.elim (fun a => {x | ∀ b : Iio a, Sum.inl b.1 ∈ x}) fun _ => univ) (by
      rintro (a | Y)
      exacts [h1 a, univ_mem])
    filter_upwards [hs, h2] with x hx h2
    have hne : {b : L | Sum.inl b ∉ x}.Nonempty := by
      by_contra hcon
      have hall : ∀ b : L, Sum.inl b ∈ x := fun b => by
        by_contra hb
        exact hcon ⟨b, hb⟩
      have : #L ≤ #x := mk_le_of_injective (f := fun b => (⟨Sum.inl b, hall b⟩ : x)) fun b b' h => by
        simpa using h
      exact absurd hx (not_lt.2 this)
    obtain ⟨k, hk, hmin⟩ := (wellFounded_lt (α := L)).has_min _ hne
    refine ⟨k, fun b => ⟨fun hb => ?_, fun hb => ?_⟩⟩
    · by_contra hcon
      exact hmin b hcon hb
    · by_contra hcon
      rcases (not_lt.1 hcon).eq_or_lt with h | h
      · exact hk (h ▸ hb)
      · exact hk (h2 _ hb ⟨_, h⟩)
  obtain ⟨k, hk⟩ := hk.choice
  refine ⟨{
    S := Set (L ⊕ Set L)
    D := D
    k := k
    E := fun x => {Y | Sum.inr Y ∈ x}
    complete := hC
    lt_k := fun b => ?_
    mem_E := fun Y => hF (Sum.inr Y)
    normal_lt := fun P hP => ?_
    normal_mem := fun P hP => ?_ }⟩
  · filter_upwards [hk, hF (Sum.inl b)] with x hx hb using (hx b).2 hb
  · have := hN (Sum.elim (fun b => {x | P b x}) fun _ => univ) (by
      rintro (a | Y)
      exacts [hP a, univ_mem])
    filter_upwards [hk, this] with x hx h b hb using h _ ((hx b).1 hb)
  · have := hN (Sum.elim (fun _ => univ) fun Y => {x | P Y x}) (by
      rintro (a | Y)
      exacts [univ_mem, hP Y])
    filter_upwards [this] with x h Y hY using h _ hY

namespace MSys
variable {L : Type u} [LinearOrder L] (M : MSys L)

/-! ### The transfer principle -/

/-- The set of all `δ` that belong to almost all `Z x`. -/
def lim (Z : M.S → Set L) : Set L := {δ | ∀ᶠ x in (M.D : Filter M.S), δ ∈ Z x}

theorem eventually_lim (Z : M.S → Set L) :
    ∀ᶠ x in (M.D : Filter M.S), ∀ δ < M.k x, (δ ∈ Z x ↔ δ ∈ M.lim Z) :=
  M.normal_lt _ fun δ => eventually_iff_eventually M.D fun x => δ ∈ Z x

/-- The trace of `W₀` on `k x`. -/
def tr (W₀ : Ultrafilter L) (x : M.S) : Set (Set L) :=
  {Z | ∃ Y ∈ M.E x, Y ∈ W₀ ∧ ∀ δ < M.k x, (δ ∈ Z ↔ δ ∈ Y)}

theorem eventually_tr (W₀ : Ultrafilter L) (Z : M.S → Set L) :
    ∀ᶠ x in (M.D : Filter M.S), (Z x ∈ M.tr W₀ x ↔ M.lim Z ∈ W₀) := by
  have h1 : ∀ᶠ x in (M.D : Filter M.S), ∀ Y ∈ M.E x,
      (∀ δ < M.k x, (δ ∈ M.lim Z ↔ δ ∈ Y)) → M.lim Z = Y := by
    refine M.normal_mem _ fun Y => ?_
    by_cases hY : M.lim Z = Y
    · exact Eventually.of_forall fun x _ => hY
    · obtain ⟨δ, hδ⟩ : ∃ δ, ¬ (δ ∈ M.lim Z ↔ δ ∈ Y) := by
        by_contra hcon
        exact hY (Set.ext fun δ => not_not.1 fun h => hcon ⟨δ, h⟩)
      exact (M.lt_k δ).mono fun x hx h => absurd (h δ hx) hδ
  filter_upwards [h1, M.eventually_lim Z, M.mem_E (M.lim Z)] with x h1 h2 h3
  constructor
  · rintro ⟨Y, hY, hYW, hZ⟩
    rwa [h1 Y hY fun δ hδ => (h2 δ hδ).symm.trans (hZ δ hδ)]
  · exact fun h => ⟨_, h3, h, h2⟩

/-- The transfer principle: every ultrafilter `W₀` on `L` is represented in the ultrapower by a family of
ultrafilters `W x`. -/
theorem exists_reflect (W₀ : Ultrafilter L) : ∃ W : M.S → Ultrafilter L, ∀ Z : M.S → Set L,
    ∀ᶠ x in (M.D : Filter M.S), (Z x ∈ W x ↔ M.lim Z ∈ W₀) := by
  have h0 : ∀ᶠ x in (M.D : Filter M.S), (Set.univ : Set L) ∈ M.tr W₀ x := by
    filter_upwards [M.eventually_tr W₀ fun _ => univ] with x hx
    exact hx.2 (mem_of_superset univ_mem fun δ _ => Eventually.of_forall fun _ => mem_univ _)
  have h1 : ∀ᶠ x in (M.D : Filter M.S), ∀ Z Z' : Set L, Z ∈ M.tr W₀ x → Z ⊆ Z' → Z' ∈ M.tr W₀ x := by
    refine eventually_forall_of_sections fun Z => eventually_forall_of_sections fun Z' => ?_
    rcases M.D.em (fun x => Z x ⊆ Z' x) with h | h
    · have hsub : M.lim Z ⊆ M.lim Z' := fun δ hδ => by
        filter_upwards [h, hδ] with x h hx using h hx
      filter_upwards [M.eventually_tr W₀ Z, M.eventually_tr W₀ Z'] with x h1 h2 h3 _
      exact h2.2 (mem_of_superset (h1.1 h3) hsub)
    · exact h.mono fun x hx _ h' => absurd h' hx
  have h2 : ∀ᶠ x in (M.D : Filter M.S), ∀ Z Z' : Set L, Z ∈ M.tr W₀ x → Z' ∈ M.tr W₀ x →
      Z ∩ Z' ∈ M.tr W₀ x := by
    refine eventually_forall_of_sections fun Z => eventually_forall_of_sections fun Z' => ?_
    filter_upwards [M.eventually_tr W₀ Z, M.eventually_tr W₀ Z', M.eventually_tr W₀ fun x => Z x ∩ Z' x]
      with x h1 h2 h3 h4 h5
    exact h3.2 (mem_of_superset (inter_mem (h1.1 h4) (h2.1 h5)) fun δ hδ => Eventually.and hδ.1 hδ.2)
  have h3 : ∀ᶠ x in (M.D : Filter M.S), ∀ Z : Set L, (Zᶜ ∉ M.tr W₀ x ↔ Z ∈ M.tr W₀ x) := by
    refine eventually_forall_of_sections fun Z => ?_
    have hc : M.lim (fun x => (Z x)ᶜ) = (M.lim Z)ᶜ := Set.ext fun δ => Ultrafilter.eventually_not
    filter_upwards [M.eventually_tr W₀ Z, M.eventually_tr W₀ fun x => (Z x)ᶜ] with x h1 h2
    rw [h1, h2, hc]
    exact Ultrafilter.compl_notMem_iff
  have h : ∀ᶠ x in (M.D : Filter M.S), ∃ W : Ultrafilter L, ∀ Z, (Z ∈ W ↔ Z ∈ M.tr W₀ x) := by
    filter_upwards [h0, h1, h2, h3] with x h0 h1 h2 h3
    let F : Filter L := ⟨M.tr W₀ x, h0, fun {Z Z'} => h1 Z Z', fun {Z Z'} => h2 Z Z'⟩
    exact ⟨Ultrafilter.ofComplNotMemIff F h3, fun Z => Iff.rfl⟩
  obtain ⟨W, hW⟩ := h.choice
  refine ⟨W, fun Z => ?_⟩
  filter_upwards [hW, M.eventually_tr W₀ Z] with x h1 h2 using (h1 _).trans h2

/-! ### Normal measures: limits, the projection, and reflection -/

/-- Every fixed cardinal below `lam` is smaller than `k x` for almost all `x`. -/
theorem eventually_lt_cardBelow [WellFoundedLT L] (hLs : ∀ c < #L, 2 ^ c < #L) {c : Cardinal.{u}}
    (hc : c < #L) : ∀ᶠ x in (M.D : Filter M.S), c < cardBelow (M.k x : WithTop L) := by
  obtain ⟨d, hd⟩ := exists_card_Iio (hLs c hc)
  filter_upwards [M.lt_k d] with x hx
  rw [cardBelow_coe]
  calc c < 2 ^ c := cantor c
    _ = #(Iio d) := hd.symm
    _ ≤ _ := mk_le_mk_of_subset (Iio_subset_Iio hx.le)

/-- `k x` is a strong limit for almost all `x`. -/
theorem eventually_strong [WellFoundedLT L] (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L) :
    ∀ᶠ x in (M.D : Filter M.S), ∀ c < cardBelow (M.k x : WithTop L),
      2 ^ c < cardBelow (M.k x : WithTop L) := by
  filter_upwards [M.normal_lt _ fun b => M.eventually_lt_cardBelow hLs (hLs _ (hLi b))] with x hx c hc
  obtain ⟨b, hb, rfl⟩ := exists_card_Iio_lt _ hc
  exact hx b (WithTop.coe_lt_coe.1 hb)

/-- The limit of the ultrafilters `W x`. -/
def limU (W : M.S → Ultrafilter L) : Ultrafilter L := M.D.bind W

variable {I : Type u}

/-- The limit of normal measures at `k x` is a normal measure at `lam`. -/
theorem nm_limU (hLs : ∀ c < #L, 2 ^ c < #L) (hI : 2 ^ #I < #L) {W : M.S → Ultrafilter L}
    (h : ∀ᶠ x in (M.D : Filter M.S), NM I (M.k x : WithTop L) (W x)) : NM I (⊤ : WithTop L) (M.limU W) where
  below := mem_of_superset univ_mem fun γ _ => WithTop.coe_lt_top γ
  tail b _ := by
    have : ∀ᶠ x in (M.D : Filter M.S), {γ : L | b < γ} ∈ W x := by
      filter_upwards [h, M.lt_k b] with x hx hb using hx.tail b (WithTop.coe_lt_coe.2 hb)
    exact this
  normal B hB := by
    have : ∀ᶠ x in (M.D : Filter M.S), {γ : L | ∀ b < γ, γ ∈ B b} ∈ W x := by
      filter_upwards [h, M.normal_lt (fun b x => B b ∈ W x) fun b => hB b (WithTop.coe_lt_top b)]
        with x hx hB'
      exact hx.normal B fun b hb => hB' b (WithTop.coe_lt_coe.1 hb)
    exact this
  strong := by rw [cardBelow_top]; exact hLs
  large := by rw [cardBelow_top]; exact hI

/-- The projection of `D` under `k` is a normal measure at `lam`. -/
theorem nm_map (hLs : ∀ c < #L, 2 ^ c < #L) (hI : 2 ^ #I < #L) : NM I (⊤ : WithTop L) (M.D.map M.k) where
  below := mem_of_superset univ_mem fun γ _ => WithTop.coe_lt_top γ
  tail b _ := M.lt_k b
  normal B hB := M.normal_lt (fun b x => M.k x ∈ B b) fun b => hB b (WithTop.coe_lt_top b)
  strong := by rw [cardBelow_top]; exact hLs
  large := by rw [cardBelow_top]; exact hI

/-- Normal measures reflect: if the family `W` represents a normal measure `W₀` at `lam`, then almost every `W x` is a normal measure at `k x`. -/
theorem nm_reflect [WellFoundedLT L] (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L)
    (hI : 2 ^ #I < #L) {W₀ : Ultrafilter L} (h₀ : NM I (⊤ : WithTop L) W₀) {W : M.S → Ultrafilter L}
    (hW : ∀ Z : M.S → Set L, ∀ᶠ x in (M.D : Filter M.S), (Z x ∈ W x ↔ M.lim Z ∈ W₀)) :
    ∀ᶠ x in (M.D : Filter M.S), NM I (M.k x : WithTop L) (W x) := by
  have h1 : ∀ᶠ x in (M.D : Filter M.S), {γ : L | (γ : WithTop L) < M.k x} ∈ W x := by
    filter_upwards [hW fun x => {γ : L | (γ : WithTop L) < M.k x}] with x hx
    refine hx.2 (mem_of_superset univ_mem fun γ _ => ?_)
    exact (M.lt_k γ).mono fun x hx => WithTop.coe_lt_coe.2 hx
  have h2 : ∀ᶠ x in (M.D : Filter M.S), ∀ b < M.k x, {γ : L | b < γ} ∈ W x := by
    refine M.normal_lt _ fun b => ?_
    filter_upwards [hW fun _ => {γ : L | b < γ}] with x hx
    refine hx.2 (mem_of_superset (h₀.tail b (WithTop.coe_lt_top b)) fun γ hγ => ?_)
    exact Eventually.of_forall fun _ => hγ
  have h3 : ∀ᶠ x in (M.D : Filter M.S), ∀ B : L → Set L, (∀ b : L, (b : WithTop L) < M.k x → B b ∈ W x) →
      {γ : L | ∀ b < γ, γ ∈ B b} ∈ W x := by
    refine eventually_forall_of_sections fun B => ?_
    by_cases hB : ∀ b, M.lim (fun x => B x b) ∈ W₀
    · filter_upwards [hW fun x => {γ : L | ∀ b < γ, γ ∈ B x b}] with x hx _
      refine hx.2 (mem_of_superset (h₀.normal (fun b => M.lim fun x => B x b) fun b _ => hB b) fun γ hγ => ?_)
      have h4 := M.normal_lt (fun b x => b < γ → γ ∈ B x b) fun b => by
        by_cases hb : b < γ
        · exact Eventually.mono (hγ b hb) fun x hx _ => hx
        · exact Eventually.of_forall fun x h => absurd h hb
      have h5 : ∀ᶠ x in (M.D : Filter M.S), ∀ b < γ, γ ∈ B x b := by
        filter_upwards [h4, M.lt_k γ] with x h1 h2 b hb using h1 b (hb.trans h2) hb
      exact h5
    · obtain ⟨b, hb⟩ := not_forall.1 hB
      filter_upwards [hW fun x => B x b, M.lt_k b] with x h1 h2 h3
      exact absurd (h1.1 (h3 b (WithTop.coe_lt_coe.2 h2))) hb
  filter_upwards [h1, h2, h3, M.eventually_strong hLi hLs, M.eventually_lt_cardBelow hLs hI]
    with x h1 h2 h3 h4 h5
  exact ⟨h1, fun b hb => h2 b (WithTop.coe_lt_coe.1 hb), h3, h4, h5⟩

/-! ### Levels: limits and reflection -/

variable [LinearOrder I] {o : L → I} {U : L → I → Ultrafilter L}

/-- The relation `Lev` is preserved by limits. -/
theorem lev_limU {i : I} {V : M.S → I → Ultrafilter L} {W : M.S → Ultrafilter L}
    (h : ∀ᶠ x in (M.D : Filter M.S), Lev o U i (V x) (W x)) :
    Lev o U i (fun j => M.limU fun x => V x j) (M.limU W) :=
  ⟨h.mono fun _ hx => hx.1, fun j hj X => eventually_congr (h.mono fun _ hx => hx.2 j hj X)⟩

/-- The level `i₀` of the projection of `D` reflects. -/
theorem lev_reflect (hU : ∀ γ, Good o U γ (o γ) (U γ)) {i₀ : I}
    (hi₀ : ∀ᶠ x in (M.D : Filter M.S), o (M.k x) = i₀) (hI : #I < #L) {W : M.S → Ultrafilter L}
    (hW : ∀ Z : M.S → Set L, ∀ᶠ x in (M.D : Filter M.S), (Z x ∈ W x ↔ M.lim Z ∈ M.D.map M.k)) :
    ∀ᶠ x in (M.D : Filter M.S), Lev o U i₀ (U (M.k x)) (W x) := by
  have h1 : ∀ᶠ x in (M.D : Filter M.S), {γ | o γ = i₀} ∈ W x := by
    filter_upwards [hW fun _ => {γ | o γ = i₀}] with x hx
    refine hx.2 (mem_of_superset (show {γ | o γ = i₀} ∈ M.D.map M.k from hi₀) fun γ hγ => ?_)
    exact Eventually.of_forall fun _ => hγ
  have h2 : ∀ᶠ x in (M.D : Filter M.S), ∀ j : I, j < i₀ → ∀ Z : Set L,
      (Z ∈ U (M.k x) j ↔ {γ | Z ∈ U γ j} ∈ W x) := by
    have := M.complete
    refine (eventually_cardinal_forall hI).2 fun j => ?_
    by_cases hj : j < i₀
    swap
    · exact Eventually.of_forall fun x h => absurd h hj
    suffices ∀ᶠ x in (M.D : Filter M.S), ∀ Z : Set L, (Z ∈ U (M.k x) j ↔ {γ | Z ∈ U γ j} ∈ W x) from
      this.mono fun x hx _ => hx
    refine eventually_forall_of_sections fun Z => ?_
    -- at the points `γ` of order `i₀` the measure `U γ j` does not distinguish `Z x` from the limit of `Z`
    have h3 : ∀ γ, o γ = i₀ → ((∀ᶠ x in (M.D : Filter M.S), Z x ∈ U γ j) ↔ M.lim Z ∈ U γ j) := by
      intro γ hγ
      have h4 : ∀ᶠ x in (M.D : Filter M.S), (Z x ∈ U γ j ↔ M.lim Z ∈ U γ j) := by
        filter_upwards [M.eventually_lim Z, M.lt_k γ] with x h4 h5
        exact mem_iff_of_agree (hU γ j (hγ ▸ hj)).1.below fun δ hδ => h4 δ (hδ.trans h5)
      rw [eventually_congr h4, eventually_const]
    have h4 : (M.lim fun x => {γ | Z x ∈ U γ j}) ∈ M.D.map M.k ↔
        ∀ᶠ x in (M.D : Filter M.S), M.lim Z ∈ U (M.k x) j :=
      eventually_congr (hi₀.mono fun x hx => h3 _ hx)
    filter_upwards [hW fun x => {γ | Z x ∈ U γ j}, M.eventually_lim Z, hi₀,
      eventually_iff_eventually M.D fun x => M.lim Z ∈ U (M.k x) j] with x h5 h6 h7 h8
    rw [h5, h4, ← h8]
    exact mem_iff_of_agree (hU _ j (h7 ▸ hj)).1.below h6
  filter_upwards [h1, h2] with x h1 h2 using ⟨h1, h2⟩

end MSys

end SCAux

set_option linter.unusedVariables false in
open SCAux in
/-- If `lam = #L` is supercompact up to `2 ^ lam`, then it carries a coherent sequence of normal ultrafilters of length `I`,
for every nonempty well-order `I` with `2 ^ #I < lam`. The hypothesis `hL` is not used in the proof. -/
theorem SupercompactUpTo.exists_coherentSeq {ρ : Cardinal.{u}} {L I : Type u} [LinearOrder L] [WellFoundedLT L] [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hsc : SupercompactUpTo ρ L) (hρ : 2 ^ #L ≤ ρ) (hL : (#L).IsRegular) (hω : ℵ₀ < #L) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L)
    (hI : 2 ^ #I < #L) : Nonempty (CoherentSeq L I) := by
  obtain ⟨M⟩ := exists_mSys hsc hρ hω hLi
  obtain ⟨o, U, hoU⟩ := exists_levels (L := L) (I := I)
  rcases M.D.em (fun x => ∃ i V, MaxGood o U (M.k x) i V) with hA | hB
  · -- Case A: the projection of `D` reflects to a measure that contradicts maximality
    exfalso
    have hI' : #I < #L := (cantor _).trans hI
    have := M.complete
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ᶠ x in (M.D : Filter M.S), o (M.k x) = i₀ := by
      by_contra hcon
      have h1 := (eventually_cardinal_forall (l := (M.D : Filter M.S)) hI').2 fun i =>
        Ultrafilter.eventually_not.2 (not_exists.1 hcon i)
      obtain ⟨x, hx⟩ := h1.exists
      exact hx _ rfl
    obtain ⟨W, hW⟩ := M.exists_reflect (M.D.map M.k)
    obtain ⟨x, h1, h2, h3, h4⟩ := (hA.and (hi₀.and ((M.nm_reflect hLi hLs hI (M.nm_map hLs hI) hW).and
      (M.lev_reflect (fun γ => (hoU γ).1) hi₀ hI' hW)))).exists
    have h5 := (hoU _).2 h1
    rw [h2] at h5
    exact h5.2 ⟨W x, h3, h4⟩
  · -- Case B: there are measures of all levels at `k x`, and their limits are the measures at `lam`
    have h1 : ∀ᶠ x in (M.D : Filter M.S), ∃ V : I → Ultrafilter L,
        ∀ i, NM I (M.k x : WithTop L) (V i) ∧ Lev o U i V (V i) := hB.mono fun x hx => exists_family hx
    obtain ⟨V, hV⟩ := h1.choice
    exact coherentSeq_of (V := fun i => M.limU fun x => V x i) (fun γ => (hoU γ).1) fun i =>
      ⟨M.nm_limU hLs hI (hV.mono fun x hx => (hx i).1), M.lev_limU (hV.mono fun x hx => (hx i).2)⟩

end Erdos1167
