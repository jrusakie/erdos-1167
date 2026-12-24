import Certificado.Interfaz
import Certificado.Logica
import FirstOrder.Textbook

/-!
Extending upper square sequences and feeding the exact square consumer.
The extension at the boundary κ is deliberately disjoint from the final
segments used above κ. This avoids imposing two values at a limit point.
-/
open Set Cardinal OAI.PartitionConsistency
namespace Erdos1167.Certificate.Squares
open Textbook
universe u

def BoundedSquare (κ : Cardinal.{u}) : Prop :=
  ∃ C : Ordinal.{u} → Set Ordinal.{u}, ∀ α < (Order.succ κ).ord, Order.IsSuccLimit α →
    (C α ⊆ Iio α ∧ (∀ β < α, ∃ γ ∈ C α, β < γ) ∧ ∀ β < α, LimOf β (C α) → β ∈ C α) ∧
    Ordinal.type (α := C α) (· < ·) ≤ Ordinal.lift.{u + 1} κ.ord ∧
    ∀ β < α, LimOf β (C α) → C β = C α ∩ Iio β

theorem extend {κ : Cardinal.{u}} (h : Cardinal.HasSquare κ) : BoundedSquare κ := by
  obtain ⟨C,hC⟩ := h
  let D := fun α => if κ.ord < α then C α ∩ Ioi κ.ord else Iio α
  refine ⟨D,fun α hα hl => ?_⟩
  by_cases hu : κ.ord < α
  · have eq : D α = C α ∩ Ioi κ.ord := ite_eq_left hu
    obtain ⟨sub,ub,cl,len,coh⟩ := hC α hu hα hl
    have pt : ∀ {β}, LimOf β (D α) → κ.ord < β ∧ Ordinal.IsLimitPoint (C α) β := by
      intro β ht
      rw [eq] at ht
      obtain ⟨x,hx,_,hxβ⟩ := ht.2 0 (pos_iff_ne_zero.mpr ht.1)
      refine ⟨lt_trans hx.2 hxβ,pos_iff_ne_zero.mpr ht.1,fun ξ hξ => ?_⟩
      obtain ⟨η,hη,hξη,hηβ⟩ := ht.2 ξ hξ
      exact ⟨η,hη.1,hξη,hηβ⟩
    refine ⟨⟨by rw [eq]; exact inter_subset_left.trans sub,?_,?_⟩,?_,?_⟩
    · intro β hβ
      obtain ⟨γ,hγ,hle⟩ := ub _ (hl.add_one_lt (max_lt hβ hu))
      have hlt : max β κ.ord < γ := (lt_add_one _).trans_le hle
      exact ⟨γ,eq.symm ▸ (show γ ∈ C α ∩ Ioi κ.ord from
        ⟨hγ,(le_max_right _ _).trans_lt hlt⟩), (le_max_left _ _).trans_lt hlt⟩
    · intro β hβ hpt
      obtain ⟨h1,h2⟩ := pt hpt
      rw [eq]
      exact ⟨cl β hβ h2,h1⟩
    · have hsub : D α ⊆ C α := by rw [eq]; exact inter_subset_left
      refine le_trans ?_ len
      exact Ordinal.type_le_iff'.mpr
        ⟨RelEmbedding.ofMonotone (fun x => ⟨x.1,hsub x.2⟩) (fun _ _ hxy => hxy)⟩
    · intro β hβ ht
      obtain ⟨hb,hp⟩ := pt ht
      have eb : D β = C β ∩ Ioi κ.ord := ite_eq_left hb
      rw [eq,eb,coh β hβ hp,inter_right_comm]
  · have eq : D α = Iio α := ite_eq_right hu
    simp only [eq]
    refine ⟨⟨Subset.rfl,fun β hβ => ⟨β + 1,hl.add_one_lt hβ,lt_add_one _⟩,
      fun _ h _ => h⟩,?_,?_⟩
    · refine le_trans ?_ (le_trans (Ordinal.type_lt_Iio α).le
        (Ordinal.lift_le.mpr (le_of_not_gt hu)))
      exact Ordinal.type_le_iff'.mpr
        ⟨RelEmbedding.ofMonotone (fun x => ⟨x.1,eq ▸ x.2⟩) (fun _ _ hxy => hxy)⟩
    · intro β hβ _
      have eb : D β = Iio β := ite_eq_right (not_lt.mpr (hβ.le.trans (le_of_not_gt hu)))
      exact eb.trans (inter_eq_self_of_subset_right (Iio_subset_Iio hβ.le)).symm

/-- Adapted from the ToType argument in Erdos1167.Textbook.square_of_jensen
(erdos-1167, 092f3818, Apache 2.0). The input already bounds the order type
so this transfer also works for regular cardinals. -/
theorem toSquare {κ : Cardinal.{u}} (h : BoundedSquare κ) : Square κ := by
  obtain ⟨C, hC⟩ := h
  let X := (Order.succ κ).ord.ToType
  let o : X ≃o Iio (Order.succ κ).ord := Ordinal.ToType.mk.symm
  have olt : ∀ {s t : X}, (o s).1 < (o t).1 ↔ s < t := fun {s t} => o.lt_iff_lt
  have osurj : ∀ {t : X} {β : Ordinal.{u}}, β < (o t).1 → ∃ s : X, (o s).1 = β := fun {t β} hβ =>
    ⟨o.symm ⟨β, hβ.trans (o t).2⟩, by rw [OrderIso.apply_symm_apply]⟩
  have hlim : ∀ {t : X}, IsLimPt t univ → Order.IsSuccLimit (o t).1 := by
    rintro t ⟨⟨x, hx⟩, h2⟩
    refine Ordinal.isSuccLimit_iff.2 ⟨fun h0 => ?_, fun β hβ => ?_⟩
    · have h1 := olt.2 hx
      rw [h0] at h1
      exact not_lt_bot h1
    · obtain ⟨s, rfl⟩ := osurj hβ.lt
      obtain ⟨y, -, h3, h4⟩ := h2 s (olt.1 hβ.lt)
      exact hβ.2 (olt.2 h3) (olt.2 h4)
  have hpt : ∀ {s t : X}, s < t → C (o t).1 ⊆ Iio (o t).1 → (IsLimPt s {x | (o x).1 ∈ C (o t).1} ↔ LimOf (o s).1 (C (o t).1)) := by
    intro s t hst hsub
    constructor
    · rintro ⟨⟨x, hx⟩, h2⟩
      refine ⟨fun h0 => ?_, fun β hβ => ?_⟩
      · have h1 := olt.2 hx
        rw [h0] at h1
        exact not_lt_bot h1
      · obtain ⟨b, rfl⟩ := osurj hβ
        obtain ⟨y, h3, h4, h5⟩ := h2 b (olt.1 hβ)
        exact ⟨_, h3, olt.2 h4, olt.2 h5⟩
    · rintro ⟨h0, h2⟩
      refine ⟨?_, fun x hx => ?_⟩
      · obtain ⟨b, hb⟩ := osurj (pos_iff_ne_zero.2 h0)
        exact ⟨b, olt.1 (by rw [hb]; exact pos_iff_ne_zero.2 h0)⟩
      · obtain ⟨γ, h3, h4, h5⟩ := h2 _ (olt.2 hx)
        obtain ⟨y, rfl⟩ := osurj h5
        exact ⟨y, h3, olt.1 h4, olt.1 h5⟩
  refine ⟨fun t => {x | (o x).1 ∈ C (o t).1}, fun t ht => ?_⟩
  have hl := hlim ht
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hC _ (o t).2 hl
  refine ⟨fun x hx => olt.1 (h1 hx), ⟨ht.1, fun x hx => ?_⟩, ?_, fun s hs hsl => ?_⟩
  · obtain ⟨γ, h6, h7⟩ := h2 _ (olt.2 hx)
    obtain ⟨y, rfl⟩ := osurj (h1 h6)
    exact ⟨y, h6, olt.1 h7, olt.1 (h1 h6)⟩
  · have h6 := h4
    rw [← Ordinal.lift_le.{u + 1}]
    refine le_trans ?_ h6
    rw [← Ordinal.type_ulift]
    refine Ordinal.type_le_iff'.2 ⟨RelEmbedding.ofMonotone (fun x => ⟨(o x.down.1).1, x.down.2⟩) fun a b hab => ?_⟩
    exact olt.2 hab
  · have h6 := (hpt hs h1).1 hsl
    refine ⟨h3 _ (olt.2 hs) h6, ?_⟩
    ext x
    have h7 := h5 _ (olt.2 hs) h6
    change (o x).1 ∈ C (o s).1 ↔ (o x).1 ∈ C (o t).1 ∧ x < s
    rw [h7]
    exact and_congr_right fun _ => olt

theorem from_upper {κ : Cardinal.{u}} (h : Cardinal.HasSquare κ) : Square κ :=
  toSquare (extend h)

theorem statement (g : GCH.{u}) (h : ∀ κ : Cardinal.{u}, Singular κ → Cardinal.HasSquare κ) :
    Statement.{u} := statement_of_gch_of_square g fun κ hs => from_upper (h κ hs)

theorem consistent (g : GCH.{u}) (h : ∀ κ : Cardinal.{u}, Singular κ → Cardinal.HasSquare κ) :
    Consistent (SetLanguage.ZF ∪ {SetLanguage.AC} ∪ {FO.Q}) :=
  (consistent_add_iff Set.subset_union_left FO.Q).mpr
    (FO.not_refutable g fun κ hs => from_upper (h κ hs))

end Erdos1167.Certificate.Squares
