import Certificado.Rangos

/-!
For singular κ, thin a coherent system with order types ≤ κ to one with
order types < κ. A fixed club D of indices has size cf κ or less up to
closure. Keep all marked positions and everything past the last marks.
A tail is needed because D need not be cofinal in a smaller order type.
-/
open Set Cardinal
namespace Erdos1167.Certificate.Squares
open Textbook
universe u

variable {C : Set Ordinal.{u}} {D : Set Ordinal.{u+1}} {α β : Ordinal.{u}}

def thin (D : Set Ordinal.{u+1}) (C : Set Ordinal.{u}) : Set Ordinal.{u} :=
  {x | x ∈ C ∧ (rank C x ∈ D ∨ ∀ y ∈ C, rank C y ∈ D → y ≤ x)}

theorem thin_sub : thin D C ⊆ C := fun _ h => h.1

theorem limit_mono {A B : Set Ordinal.{u}} (hab : A ⊆ B)
    (h : LimOf β A) : LimOf β B := by
  refine ⟨h.1,fun i hi => ?_⟩
  obtain ⟨j,hj,hij,hjb⟩ := h.2 i hi
  exact ⟨j,hab hj,hij,hjb⟩

theorem thin_unbounded (h : ∀ i < α, ∃ j ∈ C, i < j) :
    ∀ i < α, ∃ j ∈ thin D C, i < j := by
  intro i hi
  obtain ⟨x,hx,hix⟩ := h i hi
  by_cases ht : ∀ y ∈ C, rank C y ∈ D → y ≤ x
  · exact ⟨x,⟨hx,.inr ht⟩,hix⟩
  push Not at ht
  obtain ⟨y,hy,hd,hxy⟩ := ht
  exact ⟨y,⟨hy,.inl hd⟩,hix.trans hxy⟩

theorem thin_closed {θ : Ordinal.{u+1}} (hD : ∀ i < θ, LimOf i D → i ∈ D)
    (hlen : len C ≤ θ) (hb : β ∈ C) (ht : LimOf β (thin D C)) : β ∈ thin D C := by
  refine ⟨hb,or_iff_not_imp_right.mpr fun hn => ?_⟩
  push Not at hn
  obtain ⟨z,hz,hDaz,hbz⟩ := hn
  have mark : ∀ x ∈ thin D C, x < β → rank C x ∈ D := by
    rintro x ⟨_,hx⟩ hxb
    exact hx.elim id fun h => ((hxb.trans hbz).not_ge (h _ hz hDaz)).elim
  have hlt : rank C β < θ := (rank_lt hb).trans_le hlen
  refine hD _ hlt ⟨?_,fun i hi => ?_⟩
  · obtain ⟨x,hx,_,hxb⟩ := ht.2 0 (pos_iff_ne_zero.mpr ht.1)
    exact (pos_iff_ne_zero.mp (bot_le.trans_lt ((rank_lt_iff hx.1 hb).mpr hxb)))
  · obtain ⟨x,hx,rfl⟩ := rank_surj (hi.trans (rank_lt hb))
    obtain ⟨y,hy,hxy,hyb⟩ := ht.2 _ ((rank_lt_iff hx hb).mp hi)
    exact ⟨_,mark _ hy hyb,(rank_lt_iff hx hy.1).mpr hxy,(rank_lt_iff hy.1 hb).mpr hyb⟩

/-- At a limit of retained points the tests for membership cannot see
past the cut. In the delicate direction use a retained point in between. -/
theorem thin_initial (ht : LimOf β (thin D C)) :
    thin D (C ∩ Iio β) = thin D C ∩ Iio β := by
  ext x
  constructor
  · rintro ⟨⟨hx,hxb⟩,hx'⟩
    rw [rank_initial hxb] at hx'
    refine ⟨⟨hx,hx'.imp_right fun tail => ?_⟩,hxb⟩
    have low : ∀ y ∈ C, y < β → rank C y ∈ D → y ≤ x := by
      intro y hy hyb hd
      exact tail y ⟨hy,hyb⟩ (by rw [rank_initial hyb]; exact hd)
    obtain ⟨z,⟨hz,hz'⟩,hxz,hzb⟩ := ht.2 x hxb
    have last : ∀ y ∈ C, rank C y ∈ D → y ≤ z :=
      hz'.resolve_left fun hd => hxz.not_ge (low _ hz hzb hd)
    exact fun y hy hd => low y hy ((last y hy hd).trans_lt hzb) hd
  · rintro ⟨⟨hx,hx'⟩,hxb⟩
    refine ⟨⟨hx,hxb⟩,?_⟩
    rw [rank_initial hxb]
    exact hx'.imp_right fun tail y hy hd =>
      tail y hy.1 (by rwa [rank_initial hy.2] at hd)

/-- If the original order type reaches the bound, the final unmarked
segment is empty. The surviving points inject into the short club. -/
theorem thin_bound {k : Cardinal.{u+1}} (hs : #D < Cardinal.lift.{u+2} k)
    (hD : ∀ i < k.ord, ∃ j ∈ D, i < j ∧ j < k.ord) (h : len C ≤ k.ord) :
    len (thin D C) < k.ord := by
  rcases h.lt_or_eq with h|h
  · exact (len_mono thin_sub).trans_lt h
  have mark : ∀ x ∈ thin D C, rank C x ∈ D := by
    rintro x ⟨hx,hx'⟩
    refine hx'.resolve_right fun tail => ?_
    obtain ⟨j,hj,hxj,hjk⟩ := hD _ ((rank_lt hx).trans_eq h)
    obtain ⟨y,hy,rfl⟩ := rank_surj (h.symm ▸ hjk : j < len C)
    exact ((rank_lt_iff hx hy).mp hxj).not_ge (tail y hy hj)
  rw [lt_ord, len, Ordinal.card_type]
  suffices hh : Cardinal.lift.{u+2} #(thin D C) ≤ #D from Cardinal.lift_lt.mp (hh.trans_lt hs)
  rw [← mk_uLift]
  let f : ULift.{u+2} (thin D C) → D :=
    fun x => ⟨rank C x.down.1,mark _ x.down.2⟩
  apply mk_le_of_injective (f := f)
  intro x y he
  have eq : rank C x.down.1 = rank C y.down.1 := congrArg Subtype.val he
  rw [rank_eq x.down.2.1,rank_eq y.down.2.1,Ordinal.typein_inj] at eq
  exact ULift.ext _ _ (Subtype.ext (congrArg (fun t : C => t.1) eq))

theorem sharpen {κ : Cardinal.{u}} (hκ : Singular κ) (h : BoundedSquare κ) :
    JensenSquare κ := by
  let k := Cardinal.lift.{u+1} κ
  have hk : Singular k := by
    unfold k Singular
    rw [← Cardinal.lift_ord, ← Ordinal.lift_cof, Cardinal.lift_lt]
    exact ⟨by simpa using hκ.1,hκ.2⟩
  obtain ⟨D,hs,hu,hd⟩ := short_club hk
  obtain ⟨C,hC⟩ := h
  refine ⟨fun α => thin D (C α),fun α hα hl => ?_⟩
  obtain ⟨⟨sub,ub,cl⟩,hlen,coh⟩ := hC _ hα hl
  rw [Cardinal.lift_ord] at hlen ⊢
  refine ⟨⟨thin_sub.trans sub,thin_unbounded ub,fun β hβ ht =>
    thin_closed hd hlen (cl _ hβ (limit_mono thin_sub ht)) ht⟩,
    fun _ => thin_bound hs hu hlen,fun β hβ ht => ?_⟩
  change thin D (C β) = thin D (C α) ∩ Iio β
  rw [coh β hβ (limit_mono thin_sub ht)]
  exact thin_initial ht

/-- Exact strict comparison at every singular cardinal, including singular
cofinality configurations with arbitrarily large regular cofinality. -/
theorem jensen_of_hasSquare {κ : Cardinal.{u}} (hκ : Singular κ) (h : Cardinal.HasSquare κ) :
    Textbook.JensenSquare κ := sharpen hκ (extend h)

end Erdos1167.Certificate.Squares
