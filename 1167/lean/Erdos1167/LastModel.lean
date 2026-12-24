import Erdos1167.MagidorInstance
import Erdos1167.Frames

/-!
# Theorems about Magidor's forcing `P = C.Cnd ⊤` that give the cardinal arithmetic of `W = V[G]`

They are applied in `V`. Each of them says that certain conditions are dense in `P`; by genericity there are such conditions in `G`.

* `exists_club`: the points of the conditions in `G` form an unbounded subset of `lam` of order type `chi`.
* `limit_cardinal`: for every `b < lam` there is `d < lam` with `|b| < |d|` such that `W` has no function from `b` onto `d`. Hence `lam` is a limit cardinal in `W`.
* `dense_decide` (in `MagidorPure.lean`): every function in `W` from `chi` to a set `S ∈ V` with `|S| ≤ 2 ^ chi` in `V` belongs to `V`. Hence `mu`, `chi = mu⁺ = 2 ^ mu`
  and the cofinality of `mu` are the same in `V` and in `W`.
-/

open Cardinal Set
universe u
namespace Erdos1167
open PName
namespace CoherentSeq
variable {L I : Type u} [LinearOrder L] [LinearOrder I] {C : CoherentSeq L I}

/-- Magidor's forcing is not empty: `(∅, lam)` is a condition. -/
theorem nonempty_cnd (C : CoherentSeq L I) : Nonempty (C.Cnd ⊤) :=
  ⟨⟨∅, univ, ⟨by simp, fun γ _ => WithTop.coe_lt_top γ, fun _ _ => Filter.univ_mem, by simp,
    fun γ _ _ => ⟨⊤, ⟨Or.inl rfl, WithTop.coe_lt_top γ, by simp⟩, WithTop.coe_lt_top _⟩⟩⟩⟩

/-- Magidor's forcing has at most `2 ^ lam` conditions. -/
theorem mk_cnd_top_le (C : CoherentSeq L I) (h : ℵ₀ ≤ #L) : #(C.Cnd ⊤) ≤ 2 ^ #L := by
  have hinj : Function.Injective fun p : C.Cnd ⊤ => ((p.s : Set L), p.A) := by
    rintro ⟨s, A, h⟩ ⟨s', A', h'⟩ e
    simp only [Prod.mk.injEq, Finset.coe_inj] at e
    obtain ⟨rfl, rfl⟩ := e
    rfl
  calc _ ≤ #(Set L × Set L) := mk_le_of_injective hinj
    _ = _ := by simp [mk_prod, mk_set, ← power_add, add_eq_self h]

/-- The points of the conditions in a generic filter are unbounded in `lam`. -/
theorem unbounded [Nonempty I] (p : C.Cnd ⊤) (b : L) : ∃ q ≤ p, ∃ x ∈ q.s, b < x := by
  obtain ⟨γ, hγ, hbγ, -, -, hb⟩ := p.adm.big.exists_point (ξ := Classical.arbitrary I) (WithTop.coe_lt_top _) (c := b) (WithTop.coe_lt_top _)
  exact ⟨p.add γ hγ hb, Cnd.add_le, γ, Cnd.mem_add, hbγ⟩

variable {S : Type u}

/-- One step: there is a part `u` above the largest point `a` of `p` such that the names `τ j` are decided by lower parts together with `u`. -/
theorem exists_top_part [WellFoundedLT L] {J : Type u} {α : WithTop L}
    (hJ : (∃ i : I, (i : WithTop I) < C.O α) → #J < cardBelow α) (hS : (∃ i : I, (i : WithTop I) < C.O α) → #S < cardBelow α)
    (τ : J → PName (C.Cnd α) S) (p : C.Cnd α) {a : L} (ha : a ∈ p.s) (hmax : ∀ b ∈ p.s, b ≤ a) :
    ∃ (u : C.Cnd α) (hu : ∀ γ ∈ u.A, a < γ), u ≤ p.up a (Cnd.lt_of_mem ha) ∧
      ∀ j (q : C.Cnd (a : WithTop L)), ∃ q' ≤ q, ∃ s, (τ j).Val (join (Cnd.lt_of_mem ha) q' u hu) s := by
  classical
  have hlt := Cnd.lt_of_mem ha
  by_cases hm : ∃ i : I, (i : WithTop I) < C.O α
  · choose B hB hBd using fun j => exists_pure hm (hS hm) (τ j)
    have hB' : C.Big α ((⋂ j, B j) ∩ p.A) := (big_iInter (fun _ => hJ hm) hB).inter p.adm.big
    refine ⟨C.top a hlt _ hB', top_gt, ⟨?_, fun γ hγ => ⟨hγ.1.2, hγ.2.1⟩⟩, fun j q => ?_⟩
    · intro b hb
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
      exact absurd h2 (not_lt.2 (hmax b h1))
    · obtain ⟨q', hq', s, hs⟩ := hBd j a hlt q
      exact ⟨q', hq', s, hs.mono (stem_mono le_rfl fun γ hγ _ => mem_iInter.1 hγ.1 j)⟩
  · have hempty : ∀ γ ∈ (p.up a hlt).A, False := fun γ hγ => by
      refine hm ⟨_, p.adm.o_lt hγ.1 fun b hb => (hmax b hb).trans_lt hγ.2⟩
    refine ⟨p.up a hlt, up_gt, le_rfl, fun j q => ?_⟩
    obtain ⟨r, hr, s, hs'⟩ := (τ j).exists_val (join hlt q (p.up _ hlt) up_gt)
    obtain ⟨har, h1, h2⟩ := le_join_iff.1 hr
    refine ⟨r.low _ har, h1, s, hs'.mono (join_low_up_le r har le_rfl ⟨fun b hb => ?_, fun γ hγ => ?_⟩)⟩
    · exact (hempty b (h2.2 ((r.up _ hlt).adm.sub hb))).elim
    · exact (hempty γ hγ).elim

/-- A name that is decided by lower parts together with a fixed upper part `u` is a name for the forcing below `a`. -/
theorem exists_low_name {α : WithTop L} {a : L} {ha : (a : WithTop L) < α} {u : C.Cnd α} {hu : ∀ γ ∈ u.A, a < γ}
    (τ : PName (C.Cnd α) S) (hd : ∀ q, ∃ q' ≤ q, ∃ s, τ.Val (join ha q' u hu) s) :
    ∃ T : PName (C.Cnd (a : WithTop L)) S, ∀ q s, T.Val q s → τ.Val (join ha q u hu) s := by
  refine ⟨{ forces := fun q s => τ.Val (join ha q u hu) s
            mono := fun h hs => hs.mono (join_mono h le_rfl)
            func := fun h h' => h.unique h'
            dense := hd }, fun q s hs => val_of_dense_val fun v hv => ?_⟩
  obtain ⟨hav, h1, h2⟩ := le_join_iff.1 hv
  obtain ⟨q'', hq'', s', hs'⟩ := hd (v.low a hav)
  have hss : s' = s := hs q'' (hq''.trans h1) s' hs'
  refine ⟨join ha q'' (v.up a ha) up_gt, join_low_up_le v hav hq'' le_rfl, ?_⟩
  rw [← hss]
  exact hs'.mono (join_mono le_rfl h2)

/-- Below a point `a` of `p`: there is a part `u` above `a` such that the names `τ j` are decided by lower parts together with `u`. -/
theorem decide_upper [WellFoundedLT L] {J : Type u} (a : L)
    (hJ : ∀ β : WithTop L, (a : WithTop L) < β → (∃ i : I, (i : WithTop I) < C.O β) → #J < cardBelow β)
    (hS : ∀ β : WithTop L, (a : WithTop L) < β → (∃ i : I, (i : WithTop I) < C.O β) → #S < cardBelow β) (α : WithTop L) :
    ∀ (τ : J → PName (C.Cnd α) S) (p : C.Cnd α) (ha : a ∈ p.s),
    ∃ (u : C.Cnd α) (hu : ∀ γ ∈ u.A, a < γ), u ≤ p.up a (Cnd.lt_of_mem ha) ∧
      ∀ j (q : C.Cnd (a : WithTop L)), ∃ q' ≤ q, ∃ s, (τ j).Val (join (Cnd.lt_of_mem ha) q' u hu) s := by
  induction α using WellFoundedLT.induction with
  | ind α IH =>
    intro τ p ha
    have hα := Cnd.lt_of_mem ha
    obtain ⟨b, hb, hmax⟩ : ∃ b ∈ p.s, ∀ c ∈ p.s, c ≤ b := ⟨_, p.s.max'_mem ⟨a, ha⟩, fun c hc => p.s.le_max' c hc⟩
    obtain ⟨u₀, hu₀, hle, hd⟩ := exists_top_part (hJ α hα) (hS α hα) τ p hb hmax
    rcases (hmax a ha).eq_or_lt with rfl | h
    · exact ⟨u₀, hu₀, hle, hd⟩
    · choose T hT using fun j => exists_low_name (τ j) (hd j)
      have hblt := Cnd.lt_of_mem hb
      obtain ⟨u₁, hu₁, hle₁, hd₁⟩ := IH b hblt T (p.low b hb) (Finset.mem_filter.2 ⟨ha, h⟩)
      have hu : ∀ γ ∈ (join hblt u₁ u₀ hu₀).A, a < γ := by
        rintro γ (rfl | hγ | hγ)
        exacts [h, hu₁ γ hγ, h.trans (hu₀ γ hγ)]
      refine ⟨join hblt u₁ u₀ hu₀, hu, ⟨fun x hx => ?_, ?_⟩, fun j q => ?_⟩
      · obtain ⟨hx, hax⟩ := Finset.mem_filter.1 hx
        rcases (hmax x hx).eq_or_lt with rfl | hxb
        · exact mem_join
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hle₁.1 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hx, hxb⟩, hax⟩)))
      · rintro γ (rfl | hγ | hγ)
        · exact ⟨p.adm.sub hb, h⟩
        · exact ⟨(hle₁.2 hγ).1.1, (hle₁.2 hγ).2⟩
        · exact ⟨(hle.2 hγ).1, h.trans (hle.2 hγ).2⟩
      · obtain ⟨q', hq', s, hs⟩ := hd₁ j q
        refine ⟨q', hq', s, (hT j _ s hs).mono ⟨fun x hx => ?_, ?_⟩⟩
        · simp only [join, Finset.mem_insert, Finset.mem_union] at hx ⊢
          tauto
        · intro x hx
          simp only [join, mem_insert_iff, mem_union] at hx ⊢
          tauto

/-- If `a` is a point of `p` and `S` is larger than the forcing below `a`, then there is no function from `J` onto `S` in the extension. -/
theorem no_surjection [WellFoundedLT L] {J : Type u} (a : L)
    (hJ : ∀ β : WithTop L, (a : WithTop L) < β → (∃ i : I, (i : WithTop I) < C.O β) → #J < cardBelow β)
    (hS : ∀ β : WithTop L, (a : WithTop L) < β → (∃ i : I, (i : WithTop I) < C.O β) → #S < cardBelow β)
    (hcard : #J * #(C.Cnd (a : WithTop L)) < #S) (p : C.Cnd ⊤) (ha : a ∈ p.s) (τ : J → PName (C.Cnd ⊤) S) :
    ∃ r ≤ p, ∃ s : S, ∀ j, ∀ r' ≤ r, ¬ (τ j).forces r' s := by
  obtain ⟨u, hu, hle, hd⟩ := decide_upper a hJ hS ⊤ τ p ha
  choose q hq v hv using hd
  have h1 : ∃ s : S, ∀ z : J × C.Cnd (a : WithTop L), v z.1 z.2 ≠ s := by
    by_contra hcon
    push Not at hcon
    have h := mk_le_of_surjective (f := fun z : J × C.Cnd (a : WithTop L) => v z.1 z.2) hcon
    rw [mk_prod, lift_id, lift_id] at h
    exact absurd h (not_le.2 hcard)
  obtain ⟨s, hs⟩ := h1
  refine ⟨join _ (p.low a ha) u hu, join_low_up_le p ha le_rfl hle, s, fun j r' hr' hf => ?_⟩
  obtain ⟨har, -, h2⟩ := le_join_iff.1 hr'
  have h3 := (hv j (r'.low a har)).mono (join_mono le_rfl h2 : join _ _ (r'.up a _) up_gt ≤ _)
  have h4 := (val_of_forces hf).mono (join_low_up_le r' har (hq j (r'.low a har)) le_rfl : join _ _ (r'.up a _) up_gt ≤ _)
  exact hs (j, r'.low a har) (h3.unique h4)

omit [LinearOrder L] [LinearOrder I] in
/-- Every cardinal below the size of a well-order is bounded by the size of an initial segment. -/
theorem exists_Iio_ge [LinearOrder L] [WellFoundedLT L] {c : Cardinal.{u}} (hc : c < #L) : ∃ b : L, c ≤ #(Iio b) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, -⟩ := Frames.exists_emb (Ω := L) (W := c.ord.ToType) (H := univ) fun a => by simpa using hcon a
  exact absurd (mk_le_of_injective φ.injective) (by simpa using hc)

/-- There is an initial segment of any size below `#L`. -/
theorem exists_Iio_eq [WellFoundedLT L] {c : Cardinal.{u}} (hc : c < #L) : ∃ d : L, #(Iio d) = c := by
  have h1 : c.ord < Ordinal.type (α := L) (· < ·) := (ord_lt_ord.2 hc).trans_le (ord_le_type _)
  obtain ⟨d, hd⟩ := Ordinal.typein_surj (α := L) (· < ·) h1
  refine ⟨d, ?_⟩
  have h2 := congrArg Ordinal.card hd
  rwa [Ordinal.card_typein, card_ord] at h2

/-- **`lam` is a limit cardinal in the extension.** For every `b < lam` there are densely many conditions `p'` with some `d < lam`
such that `|b| < |d|` and `p'` forces: there is no function from `b` onto `d`. (The clause `|b| < |d|` is needed: without it `d = 0` would do.) -/
theorem limit_cardinal [WellFoundedLT L] [Nonempty I] (hω : ℵ₀ < #L) (b : L) (p : C.Cnd ⊤) :
    ∃ p' ≤ p, ∃ d : L, #(Iio b) < #(Iio d) ∧
      ∀ τ : Iio b → PName (C.Cnd ⊤) (Iio d), ∀ q ≤ p', ∃ r ≤ q, ∃ s : Iio d, ∀ j, ∀ r' ≤ r, ¬ (τ j).forces r' s := by
  obtain ⟨b', hb'⟩ := exists_Iio_ge hω
  obtain ⟨p', hp', a, ha, hba⟩ := unbounded p (max b b')
  have hcω : ℵ₀ ≤ #(Iio a) := hb'.trans (mk_le_mk_of_subset (Iio_subset_Iio ((le_max_right _ _).trans hba.le)))
  have hJc : #(Iio b) ≤ #(Iio a) := mk_le_mk_of_subset (Iio_subset_Iio ((le_max_left _ _).trans hba.le))
  have hcc : #(Iio a) + #(Iio a) = #(Iio a) := add_eq_self hcω
  have hlarge : ∀ β : WithTop L, (a : WithTop L) < β → (∃ i : I, (i : WithTop I) < C.O β) →
      #(Iio a) < cardBelow β ∧ Order.succ (2 ^ #(Iio a)) < cardBelow β := by
    intro β hβ hm
    have h1 := card_lt hm hβ
    obtain ⟨i, hi⟩ := hm
    have h2 := C.strong hi _ (C.strong hi _ h1)
    exact ⟨h1, (Order.succ_le_of_lt (cantor _)).trans_lt h2⟩
  have htop : cardBelow (⊤ : WithTop L) = #L := mk_congr (Equiv.subtypeUnivEquiv fun γ => WithTop.coe_lt_top γ)
  obtain ⟨d, hd⟩ : ∃ d : L, #(Iio d) = Order.succ (2 ^ #(Iio a)) :=
    exists_Iio_eq (htop ▸ (hlarge ⊤ (WithTop.coe_lt_top a) ⟨Classical.arbitrary I, WithTop.coe_lt_top _⟩).2)
  refine ⟨p', hp', d, by rw [hd, Order.lt_succ_iff]; exact hJc.trans (cantor _).le, fun τ q hq => ?_⟩
  refine no_surjection a (fun β hβ hm => hJc.trans_lt (hlarge β hβ hm).1) (fun β hβ hm => ?_) ?_ q (hq.1 ha) τ
  · rw [hd]; exact (hlarge β hβ hm).2
  · rw [hd, Order.lt_succ_iff]
    have h1 := mk_cnd_le (C := C) a
    rw [hcc] at h1
    have h2 : ℵ₀ ≤ (2 : Cardinal.{u}) ^ #(Iio a) := hcω.trans (cantor _).le
    exact mul_le_of_le h2 (hJc.trans (cantor _).le) h1

/-- **The generic club.** `pt p a i` means that `p` forces: `a` is the `i`-th point of the generic club. -/
theorem exists_club [WellFoundedLT L] [WellFoundedLT I] [Nonempty I] (hI : ℵ₀ < #I) (hIi : ∀ i : I, #(Iio i) < #I) :
    ∃ pt : C.Cnd ⊤ → L → I → Prop, (∀ p p' a i, p' ≤ p → pt p a i → pt p' a i) ∧
      (∀ p a a' i i', pt p a i → pt p a' i' → (a < a' ↔ i < i')) ∧
      (∀ p i, ∃ p' ≤ p, ∃ a, pt p' a i) ∧ (∀ p b, ∃ p' ≤ p, ∃ a i, pt p' a i ∧ b < a) := by
  refine ⟨fun p a i => ∃ ha : a ∈ p.s, C.idx a (p.low a ha) = i, ?_, ?_, fun p i => exists_level_aux hI hIi p i, fun p b => ?_⟩
  · rintro p p' a i h ⟨ha, rfl⟩
    exact ⟨h.1 ha, (idx_eq_iff hI hIi).2 (ix_eq_of_le _ (low_mono h ha))⟩
  · rintro p a a' i i' ⟨ha, rfl⟩ ⟨ha', rfl⟩
    rw [idx_lt_iff hI hIi, ix_low, ix_low, ix_lt_iff ha ha']
  · obtain ⟨p', hp', a, ha, hb, -⟩ := exists_top_aux p b
    exact ⟨p', hp', a, _, ⟨ha, rfl⟩, hb⟩

end CoherentSeq
end Erdos1167
