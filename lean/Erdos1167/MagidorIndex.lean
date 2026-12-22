import Erdos1167.Magidor

/-!
# T4: the index of a point in the generic club

If `s` is the set of points of a condition, then the position of `t ∈ s` in the generic club is computed from the orders of the points of `s`:
`ix s t = (the largest value ix s b, b ∈ s, b < t) + ω ^ o(t)`. This is `1 +` the index of `t` in the increasing enumeration.
The value does not change when the condition is extended (`ix_eq_of_le`), and every index is reached (`exists_index`).
-/

open Cardinal Set Ordinal
universe u
namespace Erdos1167

/-! ### Two facts on ordinals -/

theorem add_pow_lt {x g ξ η : Ordinal.{u}} (hx : x < g + ω ^ ξ) (hη : η < ξ) : x + ω ^ η < g + ω ^ ξ := by
  have h1 : (ω : Ordinal.{u}) ^ η < ω ^ ξ := (Ordinal.opow_lt_opow_iff_right one_lt_omega0).2 hη
  rcases lt_or_ge x g with h | h
  · exact (add_le_add_left h.le _).trans_lt ((add_lt_add_iff_left g).2 h1)
  · have h2 : x - g < ω ^ ξ := by
      rw [← Ordinal.add_sub_cancel_of_le h] at hx
      exact (add_lt_add_iff_left g).1 hx
    rw [← Ordinal.add_sub_cancel_of_le h, add_assoc]
    exact (add_lt_add_iff_left g).2 (isPrincipal_add_omega0_opow ξ h2 h1)

theorem add_pow_eq {x g ξ : Ordinal.{u}} (hg : g ≤ x) (hx : x < g + ω ^ ξ) : x + ω ^ ξ = g + ω ^ ξ := by
  have h2 : x - g < ω ^ ξ := by
    rw [← Ordinal.add_sub_cancel_of_le hg] at hx
    exact (add_lt_add_iff_left g).1 hx
  rw [← Ordinal.add_sub_cancel_of_le hg, add_assoc, add_omega0_opow h2]

/-- Subtracting the leading term makes an ordinal smaller. -/
theorem sub_log_lt {δ : Ordinal.{u}} (h : δ ≠ 0) : δ - ω ^ Ordinal.log ω δ < δ := by
  have h1 : ω ^ Ordinal.log ω δ ≤ δ := Ordinal.opow_log_le_self ω h
  have h2 := Ordinal.add_sub_cancel_of_le h1
  refine lt_of_le_of_ne (Ordinal.sub_le_self _ _) fun heq => ?_
  rw [heq, Ordinal.add_eq_right_iff_mul_omega0_le, ← Ordinal.opow_add_one] at h2
  exact absurd (Ordinal.lt_opow_succ_log_self one_lt_omega0 δ) (not_lt.2 h2)

namespace CoherentSeq
variable {L I : Type u} [LinearOrder L] [WellFoundedLT L] [LinearOrder I] [WellFoundedLT I] {C : CoherentSeq L I}

variable (C) in
/-- `1 +` the index of `t` in the generic club, computed from the set `s` of the points of a condition. -/
noncomputable def ix (s : Finset L) : L → Ordinal.{u} :=
  WellFoundedLT.fix fun t rec =>
    (s.filter (· < t)).attach.sup (fun b => rec b.1 (Finset.mem_filter.1 b.2).2) + ω ^ typein (α := I) (· < ·) (C.o t)

theorem ix_eq (s : Finset L) (t : L) :
    C.ix s t = (s.filter (· < t)).sup (C.ix s) + ω ^ typein (α := I) (· < ·) (C.o t) := by
  conv_lhs => rw [ix, WellFoundedLT.fix_eq]
  congr 1
  exact Finset.sup_attach _ _

theorem ix_pos (s : Finset L) (t : L) : 0 < C.ix s t := by
  rw [ix_eq]
  exact (Ordinal.opow_pos _ omega0_pos).trans_le (le_add_self)

theorem ix_le_sup {s : Finset L} {b t : L} (hb : b ∈ s) (hbt : b < t) : C.ix s b ≤ (s.filter (· < t)).sup (C.ix s) :=
  Finset.le_sup (f := C.ix s) (Finset.mem_filter.2 ⟨hb, hbt⟩)

theorem sup_lt_ix (s : Finset L) (t : L) : (s.filter (· < t)).sup (C.ix s) < C.ix s t := by
  conv_rhs => rw [ix_eq]
  exact lt_add_of_pos_right _ (Ordinal.opow_pos _ omega0_pos)

theorem ix_lt {s : Finset L} {b t : L} (hb : b ∈ s) (hbt : b < t) : C.ix s b < C.ix s t :=
  (ix_le_sup hb hbt).trans_lt (sup_lt_ix s t)

theorem ix_lt_iff {s : Finset L} {b t : L} (hb : b ∈ s) (ht : t ∈ s) : C.ix s b < C.ix s t ↔ b < t := by
  refine ⟨fun h => ?_, ix_lt hb⟩
  by_contra hcon
  rcases (not_lt.1 hcon).eq_or_lt with rfl | hlt
  · exact lt_irrefl _ h
  · exact lt_asymm h (ix_lt ht hlt)

/-- `ix s t` depends only on the part of `s` below `t`. -/
theorem ix_congr {s s' : Finset L} (t : L) (h : ∀ b < t, (b ∈ s ↔ b ∈ s')) : C.ix s t = C.ix s' t := by
  induction t using WellFoundedLT.induction with
  | ind t IH =>
    rw [ix_eq, ix_eq]
    have h1 : s.filter (· < t) = s'.filter (· < t) := by
      ext b; simp only [Finset.mem_filter]
      exact ⟨fun h2 => ⟨(h b h2.2).1 h2.1, h2.2⟩, fun h2 => ⟨(h b h2.2).2 h2.1, h2.2⟩⟩
    rw [h1]
    congr 1
    refine Finset.sup_congr rfl fun b hb => ?_
    have hbt := (Finset.mem_filter.1 hb).2
    exact IH b hbt fun b' hb' => h b' (hb'.trans hbt)

theorem ix_low {α : WithTop L} (p : C.Cnd α) {a : L} (ha : a ∈ p.s) : C.ix (p.low a ha).s a = C.ix p.s a :=
  ix_congr a fun _ hb => ⟨fun h => (Finset.mem_filter.1 h).1, fun h => Finset.mem_filter.2 ⟨h, hb⟩⟩

/-- The index of `a` does not change if the lower part below `a` is extended. -/
theorem ix_eq_of_le (a : L) : ∀ {q q' : C.Cnd (a : WithTop L)}, q' ≤ q → C.ix q'.s a = C.ix q.s a := by
  induction a using WellFoundedLT.induction with
  | ind a IH =>
    intro q q' hqq
    have hlt : ∀ (r : C.Cnd (a : WithTop L)), ∀ γ ∈ r.s, γ < a := fun r γ hγ => WithTop.coe_lt_coe.1 (Cnd.lt_of_mem hγ)
    -- old points keep their index
    have h1 : ∀ t ∈ q.s, C.ix q'.s t = C.ix q.s t := fun t ht => by
      rw [← ix_low q' (hqq.1 ht), ← ix_low q ht]
      exact IH t (hlt q t ht) (low_mono hqq ht)
    -- the index of a new point is small
    have h2 : ∀ t ∈ q'.s, C.ix q'.s t < (q.s.filter (· < a)).sup (C.ix q.s) + ω ^ typein (α := I) (· < ·) (C.o a) := by
      intro t
      induction t using WellFoundedLT.induction with
      | ind t IH' =>
        intro ht
        have hZ : ∀ t ∈ q.s, C.ix q.s t < (q.s.filter (· < a)).sup (C.ix q.s) + ω ^ typein (α := I) (· < ·) (C.o a) :=
          fun t ht => (ix_le_sup ht (hlt q t ht)).trans_lt (lt_add_of_pos_right _ (Ordinal.opow_pos _ omega0_pos))
        by_cases hts : t ∈ q.s
        · rw [h1 t hts]; exact hZ t hts
        obtain ⟨β, ⟨h3, h4, h5⟩, h6⟩ := q.adm.ord t (hqq.2 (q'.adm.sub ht)) hts
        rcases h3 with rfl | ⟨b, hb, rfl⟩
        · have h7 : C.o t < C.o a := by simpa [CoherentSeq.O] using h6
          rw [ix_eq]
          refine add_pow_lt ?_ ((typein_lt_typein _).2 h7)
          refine (Finset.sup_lt_iff ((Ordinal.opow_pos _ omega0_pos).trans_le le_add_self)).2 fun b hb => ?_
          obtain ⟨h8, h9⟩ := Finset.mem_filter.1 hb
          exact IH' b h9 h8
        · have h7 := ix_lt (C := C) ht (WithTop.coe_lt_coe.1 h4)
          rw [h1 b hb] at h7
          exact h7.trans (hZ b hb)
    rw [ix_eq, ix_eq]
    refine add_pow_eq (Finset.sup_le fun t ht => ?_) ?_
    · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 ht
      rw [← h1 t h3]
      exact ix_le_sup (hqq.1 h3) h4
    · refine (Finset.sup_lt_iff ((Ordinal.opow_pos _ omega0_pos).trans_le le_add_self)).2 fun b hb => ?_
      exact h2 b (Finset.mem_filter.1 hb).1

/-! ### Bounds -/

omit [WellFoundedLT L] in
theorem type_eq_ord (hIi : ∀ i : I, #(Iio i) < #I) : Ordinal.type (α := I) (· < ·) = (#I).ord := by
  refine le_antisymm ?_ (Cardinal.ord_le_type _)
  refine le_of_forall_lt fun o ho => ?_
  obtain ⟨i, rfl⟩ := typein_surj (α := I) (· < ·) ho
  rw [Cardinal.lt_ord, Ordinal.card_typein]
  exact hIi i

theorem ix_lt_type (hI : ℵ₀ < #I) (hIi : ∀ i : I, #(Iio i) < #I) (s : Finset L) (t : L) :
    C.ix s t < Ordinal.type (α := I) (· < ·) := by
  have h0 : (0 : Ordinal.{u}) < (#I).ord := by
    rw [Cardinal.lt_ord, Ordinal.card_zero]; exact aleph0_pos.trans hI
  rw [type_eq_ord hIi]
  induction t using WellFoundedLT.induction with
  | ind t IH =>
    rw [ix_eq]
    refine isPrincipal_add_ord hI.le ((Finset.sup_lt_iff h0).2 fun b hb => IH b (Finset.mem_filter.1 hb).2) ?_
    rw [Cardinal.lt_ord]
    refine (Ordinal.card_opow_le _ _).trans_lt (max_lt hI (max_lt ?_ ?_))
    · rw [Ordinal.card_omega0]; exact hI
    · rw [Ordinal.card_typein]; exact hIi _

/-! ### Every index is reached -/

omit [WellFoundedLT L] [WellFoundedLT I] in
/-- There is a point of order `ξ` in `A`, below `t` and above all points of `p` below `t`, at which `A` reflects. -/
theorem exists_between {α : WithTop L} (p : C.Cnd α) {t : WithTop L} (ht : t = α ∨ ∃ b ∈ p.s, t = (b : WithTop L))
    {ξ : I} (hξ : (ξ : WithTop I) < C.O t) :
    ∃ γ ∈ p.A, (∀ b ∈ p.s, (b : WithTop L) < t → b < γ) ∧ (γ : WithTop L) < t ∧ C.o γ = ξ ∧
      C.Big (γ : WithTop L) p.A := by
  have hA := p.adm.big'' ht
  have h1 : ∀ᶠ γ : L in (C.U t ξ : Filter L), ∀ b ∈ p.s, (b : WithTop L) < t → b < γ := by
    rw [Filter.eventually_all_finset]
    intro b _
    by_cases hb : (b : WithTop L) < t
    · filter_upwards [C.tail hξ b hb] with γ hγ _ using hγ
    · exact Filter.Eventually.of_forall fun γ h => absurd h hb
  have h2 : ∀ᶠ γ : L in (C.U t ξ : Filter L), γ ∈ p.A ∧ (∀ b ∈ p.s, (b : WithTop L) < t → b < γ) ∧
      (γ : WithTop L) < t ∧ C.o γ = ξ ∧ C.Big (γ : WithTop L) p.A := by
    filter_upwards [hA ξ hξ, h1, C.below hξ, C.order hξ, hA.reflect ξ hξ] with γ h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨γ, h3⟩ := h2.exists
  exact ⟨γ, h3⟩

theorem reach {α : WithTop L} (f : Ordinal.{u}) : ∀ (δ : Ordinal.{u}) (p : C.Cnd α) (t : WithTop L),
    (t = α ∨ ∃ b ∈ p.s, t = (b : WithTop L)) →
    (p.s.filter (fun b : L => (b : WithTop L) < t)).sup (C.ix p.s) + δ = f → δ ≠ 0 →
    (∀ ξ : Ordinal.{u}, ω ^ ξ ≤ δ → ∃ i : I, typein (α := I) (· < ·) i = ξ ∧ (i : WithTop I) < C.O t) →
    ∃ p' ≤ p, ∃ a ∈ p'.s, C.ix p'.s a = f := by
  intro δ
  induction δ using WellFoundedLT.induction with
  | ind δ IH =>
    intro p t ht hf hδ hξ
    have h1 : ω ^ Ordinal.log ω δ ≤ δ := Ordinal.opow_log_le_self ω hδ
    obtain ⟨i, hi, hit⟩ := hξ _ h1
    obtain ⟨γ, hγA, hγs, hγt, hγo, hγb⟩ := exists_between p ht hit
    have hfil : (insert γ p.s).filter (· < γ) = p.s.filter (fun b : L => (b : WithTop L) < t) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · exact absurd h' (lt_irrefl _)
        · exact ⟨h, (WithTop.coe_lt_coe.2 h').trans hγt⟩
      · exact fun h => ⟨Or.inr h.1, hγs b h.1 h.2⟩
    have hix : ∀ b ∈ p.s.filter (fun b : L => (b : WithTop L) < t), C.ix (insert γ p.s) b = C.ix p.s b := by
      intro b hb
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hb
      refine ix_congr b fun b' hb' => ?_
      rw [Finset.mem_insert]
      exact ⟨fun h => h.resolve_left fun h => lt_asymm (hγs b h2 h3) (h ▸ hb'), Or.inr⟩
    have hγix : C.ix (insert γ p.s) γ =
        (p.s.filter (fun b : L => (b : WithTop L) < t)).sup (C.ix p.s) + ω ^ Ordinal.log ω δ := by
      rw [ix_eq, hfil, Finset.sup_congr rfl hix, hγo, hi]
    have h2 := Ordinal.add_sub_cancel_of_le h1
    by_cases h0 : δ - ω ^ Ordinal.log ω δ = 0
    · refine ⟨p.add γ hγA hγb, Cnd.add_le, γ, Cnd.mem_add, ?_⟩
      rw [h0, add_zero] at h2
      change C.ix (insert γ p.s) γ = f
      rw [hγix, h2, hf]
    · have hbase : ((insert γ p.s).filter (fun b : L => (b : WithTop L) < t)).sup (C.ix (insert γ p.s)) =
          C.ix (insert γ p.s) γ := by
        refine le_antisymm (Finset.sup_le fun b hb => ?_) ?_
        · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hb
          rcases Finset.mem_insert.1 h3 with rfl | h3
          · exact le_rfl
          · exact (ix_lt (Finset.mem_insert_of_mem h3) (hγs b h3 h4)).le
        · exact Finset.le_sup (f := C.ix (insert γ p.s)) (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hγt⟩)
      obtain ⟨p', hp', a, ha, h3⟩ := IH _ (sub_log_lt hδ) (p.add γ hγA hγb) t
        (ht.imp id fun ⟨b, hb, h⟩ => ⟨b, Finset.mem_insert_of_mem hb, h⟩)
        (by
          change ((insert γ p.s).filter (fun b : L => (b : WithTop L) < t)).sup (C.ix (insert γ p.s)) + _ = f
          rw [hbase, hγix, add_assoc, h2, hf])
        h0 (fun ξ h => hξ ξ (h.trans (Ordinal.sub_le_self _ _)))
      exact ⟨p', hp'.trans Cnd.add_le, a, ha, h3⟩

/-- Every condition can be extended to one with a point of a given index. -/
theorem exists_index (p : C.Cnd ⊤) {f : Ordinal.{u}} (h0 : 0 < f) (hf : f < Ordinal.type (α := I) (· < ·)) :
    ∃ p' ≤ p, ∃ a ∈ p'.s, C.ix p'.s a = f := by
  by_cases h : ∃ b ∈ p.s, f ≤ C.ix p.s b
  · let T := p.s.filter fun b => f ≤ C.ix p.s b
    have hT : T.Nonempty := by
      obtain ⟨b, hb, h⟩ := h
      exact ⟨b, Finset.mem_filter.2 ⟨hb, h⟩⟩
    obtain ⟨hbs, hbf⟩ := Finset.mem_filter.1 (T.min'_mem hT)
    rcases hbf.eq_or_lt with h1 | h1
    · exact ⟨p, le_rfl, _, hbs, h1.symm⟩
    have h2 : (p.s.filter (fun b : L => (b : WithTop L) < ((T.min' hT : L) : WithTop L))).sup (C.ix p.s) < f := by
      refine (Finset.sup_lt_iff h0).2 fun b hb => ?_
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hb
      by_contra hcon
      exact absurd (T.min'_le b (Finset.mem_filter.2 ⟨h3, not_lt.1 hcon⟩)) (not_le.2 (WithTop.coe_lt_coe.1 h4))
    have h3 := Ordinal.add_sub_cancel_of_le h2.le
    refine reach f _ p _ (Or.inr ⟨_, hbs, rfl⟩) h3 (fun h => ?_) fun ξ hξ => ?_
    · rw [h, add_zero] at h3; exact absurd h3 h2.ne
    · have h4 : C.ix p.s (T.min' hT) =
          (p.s.filter (fun b : L => (b : WithTop L) < ((T.min' hT : L) : WithTop L))).sup (C.ix p.s) +
            ω ^ typein (α := I) (· < ·) (C.o (T.min' hT)) := by
        rw [ix_eq]; simp only [WithTop.coe_lt_coe]
      rw [h4, ← h3, add_lt_add_iff_left] at h1
      have h5 : ξ < typein (α := I) (· < ·) (C.o (T.min' hT)) :=
        (Ordinal.opow_lt_opow_iff_right one_lt_omega0).1 (hξ.trans_lt h1)
      obtain ⟨i, rfl⟩ := typein_surj (α := I) (· < ·) (h5.trans (typein_lt_type _ _))
      exact ⟨i, rfl, WithTop.coe_lt_coe.2 ((typein_lt_typein _).1 h5)⟩
  · push Not at h
    have h2 : (p.s.filter (fun b : L => (b : WithTop L) < ⊤)).sup (C.ix p.s) < f :=
      (Finset.sup_lt_iff h0).2 fun b hb => h b (Finset.mem_filter.1 hb).1
    have h3 := Ordinal.add_sub_cancel_of_le h2.le
    refine reach f _ p _ (Or.inl rfl) h3 (fun h => ?_) fun ξ hξ => ?_
    · rw [h, add_zero] at h3; exact absurd h3 h2.ne
    · have h4 : ξ < Ordinal.type (α := I) (· < ·) :=
        ((Ordinal.right_le_opow ξ one_lt_omega0).trans (hξ.trans (Ordinal.sub_le_self _ _))).trans_lt hf
      obtain ⟨i, rfl⟩ := typein_surj (α := I) (· < ·) h4
      exact ⟨i, rfl, WithTop.coe_lt_top i⟩

end CoherentSeq
end Erdos1167
