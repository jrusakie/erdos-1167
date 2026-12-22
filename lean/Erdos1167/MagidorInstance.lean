import Erdos1167.MagidorPure
import Erdos1167.MagidorIndex
import Erdos1167.Positive

/-!
# T4: Magidor's forcing has the properties used in the proof

`CoherentSeq.system`: the forcing `C.Cnd ⊤` of a coherent sequence `C` with `o(lam) = chi` satisfies all axioms of `MagidorSystem`.
So the positive relation holds for Magidor's forcing (`positive_relation_magidor`).
-/

open Cardinal Set Ordinal
universe u
namespace Erdos1167
open PName

namespace CoherentSeq
variable {L I : Type u} [LinearOrder L] [WellFoundedLT L] [LinearOrder I] [WellFoundedLT I] (C : CoherentSeq L I)

/-- The sets that have measure one for all measures on `lam`. -/
def F : Filter L := ⨆ i, (C.U ⊤ i : Filter L)

variable {C}

omit [WellFoundedLT L] [WellFoundedLT I] in
theorem mem_F {A : Set L} : A ∈ C.F ↔ C.Big ⊤ A := by
  rw [F, Filter.mem_iSup]
  exact ⟨fun h i _ => h i, fun h i => h i (WithTop.coe_lt_top i)⟩

omit [WellFoundedLT L] [LinearOrder I] [WellFoundedLT I] in
theorem cardBelow_top : cardBelow (⊤ : WithTop L) = #L :=
  Cardinal.mk_congr (Equiv.subtypeUnivEquiv fun x => WithTop.coe_lt_top x)

variable (C) in
omit [WellFoundedLT L] [WellFoundedLT I] in
theorem F_complete : CardinalInterFilter C.F #L := by
  refine ⟨fun S hS h => ?_⟩
  rw [mem_F]
  intro i hi
  have := C.complete hi
  rw [cardBelow_top] at this
  exact this.cardinal_sInter_mem S hS fun s hs => mem_F.1 (h s hs) i hi

variable (C) in
omit [WellFoundedLT L] [WellFoundedLT I] in
theorem F_normal : NormalFilter C.F := fun _ hB => mem_F.2 (big_diag fun b _ => mem_F.1 (hB b))

/-! ### The index as an element of `I` -/

open Classical in
variable (C) in
/-- The index of `a` in the generic club, as computed by the lower part `q`. -/
noncomputable def idx [Nonempty I] (a : L) (q : C.Cnd (a : WithTop L)) : I :=
  if h : ∃ i : I, 1 + typein (α := I) (· < ·) i = C.ix q.s a then h.choose else Classical.arbitrary I

section
variable [Nonempty I] (hI : ℵ₀ < #I) (hIi : ∀ i : I, #(Iio i) < #I)
include hI hIi

theorem idx_spec (a : L) (q : C.Cnd (a : WithTop L)) : 1 + typein (α := I) (· < ·) (C.idx a q) = C.ix q.s a := by
  have h : ∃ i : I, 1 + typein (α := I) (· < ·) i = C.ix q.s a := by
    have h1 : 1 ≤ C.ix q.s a := Order.one_le_iff_pos.2 (ix_pos _ _)
    have h2 := Ordinal.add_sub_cancel_of_le h1
    obtain ⟨i, hi⟩ := typein_surj (α := I) (· < ·) ((Ordinal.sub_le_self _ 1).trans_lt (ix_lt_type (C := C) hI hIi q.s a))
    exact ⟨i, by rw [hi, h2]⟩
  rw [idx, dite_eq_left h]
  exact h.choose_spec

theorem idx_lt_iff {a a' : L} {q : C.Cnd (a : WithTop L)} {q' : C.Cnd (a' : WithTop L)} :
    C.idx a q < C.idx a' q' ↔ C.ix q.s a < C.ix q'.s a' := by
  rw [← idx_spec hI hIi, ← idx_spec hI hIi, add_lt_add_iff_left, typein_lt_typein]

theorem idx_eq_iff {a a' : L} {q : C.Cnd (a : WithTop L)} {q' : C.Cnd (a' : WithTop L)} :
    C.idx a q = C.idx a' q' ↔ C.ix q.s a = C.ix q'.s a' := by
  constructor
  · intro h; rw [← idx_spec hI hIi, ← idx_spec hI hIi, h]
  · intro h
    rcases lt_trichotomy (C.idx a q) (C.idx a' q') with h1 | h1 | h1
    · exact absurd h ((idx_lt_iff hI hIi).1 h1).ne
    · exact h1
    · exact absurd h ((idx_lt_iff hI hIi).1 h1).ne'

theorem idx_eq_of_ix {a : L} {q : C.Cnd (a : WithTop L)} {i : I} (h : C.ix q.s a = 1 + typein (α := I) (· < ·) i) :
    C.idx a q = i := by
  rw [← idx_spec hI hIi, add_right_inj] at h
  exact typein_injective _ h

theorem exists_level_aux (p : C.Cnd ⊤) (i : I) :
    ∃ p' ≤ p, ∃ (a : L) (ha : a ∈ p'.s), C.idx a (p'.low a ha) = i := by
  have h0 : (0 : Ordinal.{u}) < 1 + typein (α := I) (· < ·) i := zero_lt_one.trans_le le_self_add
  have h1 : 1 + typein (α := I) (· < ·) i < Ordinal.type (α := I) (· < ·) := by
    have h2 := typein_lt_type (α := I) (· < ·) i
    rw [type_eq_ord hIi] at h2 ⊢
    refine isPrincipal_add_ord hI.le ?_ h2
    rw [Cardinal.lt_ord, Ordinal.card_one]
    exact one_lt_aleph0.trans hI
  obtain ⟨p', hp', a, ha, h⟩ := exists_index p h0 h1
  exact ⟨p', hp', a, ha, idx_eq_of_ix hI hIi (by rw [ix_low, h])⟩

end

omit [WellFoundedLT I] in
/-- In a condition, the index of a point is computed by every lower part that it extends. -/
theorem ix_of_le_stem [WellFoundedLT I] {a : L} {q : C.Cnd (a : WithTop L)} {A : Set L} {hA : C.Big ⊤ A} {p : C.Cnd ⊤}
    (h : p ≤ stem (WithTop.coe_lt_top a) q hA) : ∃ _ : a ∈ p.s, C.ix p.s a = C.ix q.s a := by
  obtain ⟨⟨ha, h1⟩, -⟩ := le_stem_iff.1 h
  exact ⟨ha, by rw [← ix_low p ha]; exact ix_eq_of_le a h1⟩

omit [WellFoundedLT L] [WellFoundedLT I] in
theorem le_stem_univ {p : C.Cnd ⊤} {a : L} (ha : a ∈ p.s) {hA : C.Big ⊤ univ} :
    p ≤ stem (WithTop.coe_lt_top a) (p.low a ha) hA :=
  le_stem_iff.2 ⟨⟨ha, le_rfl⟩, fun _ _ _ => ⟨mem_univ _, WithTop.coe_lt_top _⟩⟩

omit [WellFoundedLT L] [WellFoundedLT I] in
theorem exists_top_aux [Nonempty I] (p : C.Cnd ⊤) (b : L) :
    ∃ p' ≤ p, ∃ a ∈ p'.s, b < a ∧ ∀ c ∈ p'.s, c ≤ a := by
  classical
  let T := insert b p.s
  have hT : T.Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
  obtain ⟨γ, hγ, h1, -, -, h2⟩ := p.adm.big.exists_point (ξ := Classical.arbitrary I) (WithTop.coe_lt_top _) (WithTop.coe_lt_top (T.max' hT))
  refine ⟨p.add γ hγ h2, Cnd.add_le, γ, Cnd.mem_add, (T.le_max' b (Finset.mem_insert_self _ _)).trans_lt h1, fun c hc => ?_⟩
  rcases Finset.mem_insert.1 (show c ∈ insert γ p.s from hc) with rfl | hc
  · exact le_rfl
  · exact ((T.le_max' c (Finset.mem_insert_of_mem hc)).trans_lt h1).le

/-! ### The instance -/

variable (C) in
/-- **Magidor's forcing has all the properties that are used in the proof of the positive relation.** -/
noncomputable def system [Nonempty I] (hL : ℵ₀ ≤ #L) (hLi : ∀ a : L, #(Iio a) < #L) (hLs : ∀ c < #L, 2 ^ c < #L)
    (hI : ℵ₀ < #I) (hIi : ∀ i : I, #(Iio i) < #I) : MagidorSystem L I C.F where
  M := C.Cnd ⊤
  Q a := C.Cnd (a : WithTop L)
  card_Q a := (mk_cnd_le a).trans_lt (hLs _ (Cardinal.add_lt_of_lt hL (hLi a) (hLi a)))
  cond a q A := open Classical in
    if h : A ∈ C.F then stem (WithTop.coe_lt_top a) q (mem_F.1 h) else stem (WithTop.coe_lt_top a) q (mem_F.1 Filter.univ_mem)
  idx a q := C.idx a q
  idx_eq h := (idx_eq_iff hI hIi).2 (ix_eq_of_le _ h)
  cond_le_cond := by
    intro a q q' A A' hA hA' hq h
    rw [dite_eq_left hA, dite_eq_left hA']
    exact stem_mono hq fun γ hγ haγ => h ⟨hγ, haγ⟩
  exists_cond_le := by
    intro p
    obtain ⟨p', hp', a, ha, -, hmax⟩ := exists_top_aux p (Classical.choice (mk_ne_zero_iff.1 (aleph0_pos.trans_le hL).ne'))
    refine ⟨a, p'.low a ha, p'.A, mem_F.2 p'.adm.big, ?_⟩
    rw [dite_eq_left (mem_F.2 p'.adm.big)]
    exact (stem_low_le ha hmax).trans hp'
  exists_level := by
    intro p i
    obtain ⟨p', hp', a, ha, h⟩ := exists_level_aux hI hIi p i
    refine ⟨p', hp', a, p'.low a ha, h, ?_⟩
    rw [dite_eq_left Filter.univ_mem]
    exact le_stem_univ ha
  exists_top := by
    intro p b
    obtain ⟨p', hp', a, ha, hba, -⟩ := exists_top_aux p b
    refine ⟨p', hp', a, hba, p'.low a ha, ?_⟩
    rw [dite_eq_left Filter.univ_mem]
    exact le_stem_univ ha
  exists_ext := by
    intro a q A hA i hi
    rw [dite_eq_left hA]
    obtain ⟨p', hp', a', ha', h⟩ := exists_level_aux hI hIi (stem (WithTop.coe_lt_top a) q (mem_F.1 hA)) i
    refine ⟨a', p'.low a' ha', h, ?_⟩
    rw [dite_eq_left hA]
    obtain ⟨⟨ha, h1⟩, h2⟩ := le_stem_iff.1 hp'
    obtain ⟨_, h3⟩ := ix_of_le_stem hp'
    have haa : a < a' := by
      rw [← h, idx_lt_iff hI hIi, ← h3, ix_low, ix_lt_iff ha ha'] at hi
      exact hi
    refine le_stem_iff.2 ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, haa⟩))
    · intro b hb
      have hb' := h1.1 hb
      obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hb'
      exact Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h4, h5.trans haa⟩)), h5⟩
    · rintro γ ⟨rfl | hγ | hγ, hγa⟩
      · exact absurd hγa haa.asymm
      · exact h1.2 ⟨hγ.1, hγa⟩
      · exact absurd (haa.trans hγ.2.1) hγa.asymm
    · rintro γ (rfl | hγ | hγ) haγ
      · exact h2 γ (p'.adm.sub ha') haγ
      · exact h2 γ hγ.1 haγ
      · exact ⟨hγ.1, hγ.2.2.2⟩
  top_unique := by
    intro p a a' q q' A A' hA hA' h h' heq
    rw [dite_eq_left hA] at h
    rw [dite_eq_left hA'] at h'
    obtain ⟨ha, h1⟩ := ix_of_le_stem h
    obtain ⟨ha', h1'⟩ := ix_of_le_stem h'
    rw [idx_eq_iff hI hIi, ← h1, ← h1'] at heq
    rcases lt_trichotomy a a' with hlt | heq' | hlt
    · exact absurd heq (ix_lt ha hlt).ne
    · exact heq'
    · exact absurd heq (ix_lt ha' hlt).ne'
  top_lt := by
    intro p a a' q q' A A' hA hA' h h' hlt
    rw [dite_eq_left hA] at h
    rw [dite_eq_left hA'] at h'
    obtain ⟨ha, h1⟩ := ix_of_le_stem h
    obtain ⟨ha', h1'⟩ := ix_of_le_stem h'
    rw [idx_lt_iff hI hIi, ← h1, ← h1', ix_lt_iff ha ha'] at hlt
    exact ⟨hlt, ((le_stem_iff.1 h).2 a' (p.adm.sub ha') hlt).1⟩
  inter_same := by
    intro p a q q' A A' hA hA' h h'
    rw [dite_eq_left hA] at h
    rw [dite_eq_left hA'] at h'
    obtain ⟨⟨ha, h1⟩, h2⟩ := le_stem_iff.1 h
    obtain ⟨⟨_, h1'⟩, h2'⟩ := le_stem_iff.1 h'
    refine ⟨p.low a ha, h1, h1', ?_⟩
    rw [dite_eq_left (Filter.inter_mem hA hA')]
    exact le_stem_iff.2 ⟨⟨ha, le_rfl⟩, fun γ hγ haγ => ⟨⟨(h2 γ hγ haγ).1, (h2' γ hγ haγ).1⟩, (h2 γ hγ haγ).2⟩⟩
  inter_lt := by
    intro p a a' q q' A A' hA hA' haa h h'
    rw [dite_eq_left hA] at h
    rw [dite_eq_left hA'] at h'
    obtain ⟨-, h2⟩ := le_stem_iff.1 h
    obtain ⟨h1', h2'⟩ := le_stem_iff.1 h'
    rw [dite_eq_left (Filter.inter_mem hA hA')]
    exact le_stem_iff.2 ⟨h1', fun γ hγ haγ => ⟨⟨(h2 γ hγ (haa.trans haγ)).1, (h2' γ hγ haγ).1⟩, (h2' γ hγ haγ).2⟩⟩
  generic := by
    intro p a q A hA h D hD
    rw [dite_eq_left hA] at h
    obtain ⟨⟨ha, h1⟩, h2⟩ := le_stem_iff.1 h
    obtain ⟨r, hr, hrD⟩ := hD _ h1
    refine ⟨r, hr.trans h1, hrD, join (WithTop.coe_lt_top a) r (p.up a (WithTop.coe_lt_top a)) up_gt,
      join_low_up_le p ha hr le_rfl, ?_⟩
    rw [dite_eq_left hA]
    exact join_mono le_rfl (le_top_iff.2 fun γ hγ => ⟨(h2 γ hγ.1 hγ.2).1, hγ.2, (h2 γ hγ.1 hγ.2).2⟩)
  pure_decision := by
    intro S hS τ a
    have hm : ∃ i : I, (i : WithTop I) < C.O ⊤ := ⟨Classical.arbitrary I, WithTop.coe_lt_top _⟩
    obtain ⟨B, hB, h⟩ := exists_pure hm (by rw [cardBelow_top]; exact hS) τ
    refine ⟨{ forces := fun q s => τ.Val (stem (WithTop.coe_lt_top a) q hB) s
              mono := fun hq hs => hs.mono (stem_mono hq fun γ hγ _ => hγ)
              func := fun h h' => h.unique h'
              dense := h a (WithTop.coe_lt_top a) }, B, mem_F.2 hB, fun q s hs => ?_⟩
    rw [dite_eq_left (mem_F.2 hB)]
    exact hs
  no_new := by
    intro S hS τ p
    obtain ⟨p', hp', h⟩ := dense_decide hS ⊤ τ p
    choose f hf using h
    exact ⟨p', hp', f, hf⟩

end CoherentSeq
end Erdos1167
